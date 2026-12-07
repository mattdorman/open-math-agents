"""Pack or unpack consecutive LRAT additions with positive RUP hints.

Each part starts with ASCII RUP1, one byte (0 for continuation, 1 for the
final part), and the previous clause ID. The first previous ID is the number
of input clauses. An addition contains its literal count, its signed literals,
its nonzero hint count, and the signed differences of its positive hint IDs.
The first hint is relative to the new clause ID, successive hints to their
predecessor. All numbers after the one-byte flag are canonical unsigned
base-128 varints below 2**63. A signed integer n uses 2*n if nonnegative
and -2*n-1 otherwise. Clause IDs increase by one. An empty clause must
end the final part. Parts use the base filename, then suffixes .1, .2, ...
"""

from argparse import ArgumentParser
from itertools import chain
import json
import os
from pathlib import Path
from tempfile import TemporaryDirectory

MAGIC = b'RUP1'
DEFAULT_CHUNK_BYTES = 64 * 1024 * 1024
MAX_CODE = 1 << 63


def write_nat(buf, value):
    if not 0 <= value < MAX_CODE:
        raise ValueError('varint outside the RUP1 range')
    while value >= 128:
        buf.append((value & 127) | 128)
        value >>= 7
    buf.append(value)


def zigzag(value):
    return 2*value if value >= 0 else -2*value-1


def unzigzag(value):
    return -(value//2)-1 if value & 1 else value//2


def read_nat(data, pos):
    value = 0
    for shift in range(0, 63, 7):
        if pos >= len(data):
            raise ValueError('truncated varint')
        b = data[pos]
        pos += 1
        value |= (b & 127) << shift
        if b < 128:
            if shift and b == 0:
                raise ValueError('noncanonical varint')
            return value, pos
    raise ValueError('oversized varint')


def part_path(base, part):
    return base if part == 0 else base.with_name(f'{base.name}.{part}')


def existing_parts(target):
    """Find only the previously linked parts when replacing a packed proof."""
    paths = []
    while True:
        path = part_path(target,len(paths))
        if not path.is_file():
            return paths
        with path.open('rb') as stream:
            start = stream.read(5)
        if start not in (MAGIC+b'\x00', MAGIC+b'\x01'):
            return paths
        paths.append(path)
        if start[-1] == 1:
            return paths


def record(line, previous):
    fields = list(map(int, line.split()))
    if not fields or fields[0] != previous + 1 or fields[0] >= MAX_CODE:
        raise ValueError(f'expected consecutive clause ID {previous+1}')
    split = fields.index(0, 1)
    if fields[-1] != 0 or split+2 >= len(fields):
        raise ValueError(f'missing terminator or hints at clause {fields[0]}')
    buf = bytearray()
    write_nat(buf, split-1)
    for lit in fields[1:split]:
        write_nat(buf, zigzag(lit))
    write_nat(buf, len(fields)-split-2)
    cursor = fields[0]
    for hint in fields[split+1:-1]:
        if not 0 < hint <= previous:
            raise ValueError(f'invalid positive RUP reference {hint} in clause {fields[0]}')
        write_nat(buf, zigzag(hint-cursor))
        cursor = hint
    return buf, split == 1


def header(previous):
    buf = bytearray(MAGIC + b'\x00')
    write_nat(buf, previous)
    return buf


def pack(lines, target, base_clauses=None, chunk_bytes=DEFAULT_CHUNK_BYTES):
    """Write a packed proof and return its exact paths, byte count, and step count."""
    target = Path(target)
    live = (line for line in lines if line.strip())
    first = next(live, None)
    if first is None:
        raise ValueError('empty LRAT input')
    first_id = int(first.split(maxsplit=1)[0])
    previous = first_id-1 if base_clauses is None else base_clauses
    if previous <= 0 or chunk_bytes <= 0:
        raise ValueError('expected a positive input-clause count and chunk size')
    steps = size = 0
    empty = False
    paths = []
    with TemporaryDirectory(dir=target.parent) as directory:
        folder = Path(directory)

        def open_part():
            path = part_path(target, len(paths))
            paths.append(path)
            stream = (folder / path.name).open('wb')
            stream.write(header(previous))
            return stream

        stream = open_part()
        in_part = 0
        try:
            for line in chain((first,), live):
                if empty:
                    raise ValueError('data follows the empty clause')
                row, empty = record(line, previous)
                if stream.tell()+len(row) > chunk_bytes and in_part:
                    size += stream.tell()
                    stream.close()
                    stream = open_part()
                    in_part = 0
                if stream.tell()+len(row) > chunk_bytes:
                    raise ValueError(f'clause {previous+1} exceeds the chunk size')
                stream.write(row)
                previous += 1
                in_part += 1
                steps += 1
            if not empty:
                raise ValueError('missing final empty clause')
            size += stream.tell()
            stream.seek(len(MAGIC))
            stream.write(b'\x01')
        finally:
            stream.close()
        old_parts = existing_parts(target)
        for path in reversed(paths):
            os.replace(folder/path.name, path)
        for path in old_parts[len(paths):]:
            path.unlink()
    return paths, size, steps


def additions(source):
    """Yield clause ID, literal list, and hint list after checking the binary encoding."""
    source = Path(source)
    previous = None
    part = 0
    while True:
        data = part_path(source,part).read_bytes()
        if len(data) < 5 or not data.startswith(MAGIC) or data[4] not in (0,1):
            raise ValueError(f'invalid RUP1 part header at part {part}')
        final = data[4] == 1
        first, pos = read_nat(data, 5)
        if first == 0 or (previous is not None and first != previous) or pos == len(data):
            raise ValueError(f'empty or out-of-order part {part}')
        previous = first
        while pos < len(data):
            idx = previous+1
            if idx >= MAX_CODE:
                raise ValueError('oversized clause ID')
            count,pos = read_nat(data,pos)
            if count > len(data)-pos:
                raise ValueError('invalid literal count')
            lits = []
            for _ in range(count):
                v,pos = read_nat(data,pos)
                if v == 0:
                    raise ValueError('zero literal')
                lits.append(unzigzag(v))
            nh,pos = read_nat(data,pos)
            if not 0 < nh <= len(data)-pos:
                raise ValueError('invalid hint count')
            hints = []
            cursor = idx
            for _ in range(nh):
                v,pos = read_nat(data,pos)
                cursor += unzigzag(v)
                if not 0 < cursor < idx:
                    raise ValueError('invalid hint ID')
                hints.append(cursor)
            if not lits and (not final or pos != len(data)):
                raise ValueError('empty clause before the end of the final part')
            yield idx,lits,hints
            if not lits:
                return
            previous = idx
        if final:
            raise ValueError('missing final empty clause')
        part += 1


def text_lines(value):
    start = 0
    while start < len(value):
        end = value.find('\n', start)
        if end < 0:
            yield value[start:]
            return
        yield value[start:end]
        start = end+1


def pack_file(source, target, chunk_bytes=DEFAULT_CHUNK_BYTES, base_clauses=None):
    source = Path(source)
    if source.resolve() == Path(target).resolve():
        raise ValueError('input and packed output must differ')
    if source.suffix == '.json':
        capsule = json.loads(source.read_bytes())
        head = capsule['cnf'].split('\n',1)[0].split()
        if len(head) != 4 or head[:2] != ['p','cnf']:
            raise ValueError('invalid input CNF header')
        base = int(head[3])
        if base_clauses is not None and base_clauses != base:
            raise ValueError('base-clause count disagrees with CNF')
        return pack(text_lines(capsule['lrat']), target, base, chunk_bytes)
    with source.open() as lines:
        return pack(lines, target, base_clauses, chunk_bytes)


def unpack_file(source, target):
    target = Path(target)
    if Path(source).resolve() == target.resolve():
        raise ValueError('packed input and text output must differ')
    with TemporaryDirectory(dir=target.parent) as directory:
        temp = Path(directory)/'proof.lrat'
        with temp.open('w',newline='\n') as out:
            for idx,lits,hints in additions(source):
                out.write(' '.join(map(str,chain((idx,),lits,(0,),hints,(0,))))+'\n')
        os.replace(temp,target)


def main():
    parser = ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest='action',required=True)
    put = commands.add_parser('pack',help='convert text LRAT or an LRAT-bearing certificate JSON')
    put.add_argument('source',type=Path)
    put.add_argument('target',type=Path)
    put.add_argument('--chunk-bytes',type=int,default=DEFAULT_CHUNK_BYTES)
    put.add_argument('--base-clauses',type=int)
    get = commands.add_parser('unpack',help='write canonical text LRAT from packed parts')
    get.add_argument('source',type=Path)
    get.add_argument('target',type=Path)
    args = parser.parse_args()
    if args.action == 'pack':
        parts,size,steps = pack_file(args.source,args.target,args.chunk_bytes,args.base_clauses)
        print(f'{steps} additions, {size} bytes, {len(parts)} part(s)')
    else:
        unpack_file(args.source,args.target)


if __name__ == '__main__':
    main()
