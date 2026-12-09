"""Generate packed binary left inverses for the mixed-cap rank witnesses."""
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parent
SOURCE = ROOT / "MixedCapData.lean"


def load_rows():
    tables = {}
    for key, sequence in re.findall(
        r"private def ([A-Za-z]+)Page[0-9]+ : Array ℕ := #\[([^\]]*)\]", SOURCE.read_text()
    ):
        tables.setdefault(key, []).extend(int(word, 0) for word in sequence.split(","))
    samples = tables["sampleExpanded"]
    extra = tables["extraExpanded"]
    right_factors = tables["eta"]
    local = []
    for t, tag in enumerate(samples[:148] + extra):
        rows = [right & (sample ^ tag) for sample, right in zip(samples, right_factors)]
        pos = 2*t if t < 148 else 296+10*(t-148)
        dim = 2 if t < 148 else 10
        if t < 148:
            rows.extend(right_factors[t] & group for group in tables["groups"])
        rows.extend(1 << j for j in tables["freePos"][pos:pos+dim])
        rows.extend([0] * (241-len(rows)))
        assert len(rows) == 241
        local.append(rows)
    global_rows = []
    for weight in tables["weights"]:
        for coord in tables["commonFree"]:
            row = tables["column"][coord%240] & weight
            global_rows.append(row & tables["charMask"][coord%9] if coord < 240 else row)
    return local, global_rows


def inverse_selectors(rows, n):
    """Each returned column masks the identity rows using that input equation."""
    pivots = {}
    # Keep the original row combination at each leading bit.
    for k, word in enumerate(rows):
        w, path = word, 1 << k
        while w:
            p = w.bit_length()-1
            if p not in pivots:
                pivots[p] = (w, path)
                break
            other, op = pivots[p]
            w ^= other
            path ^= op
    assert len(pivots) == n
    out = [0]*len(rows)
    for i in range(n):
        # Back-substitute to a single coordinate, then transpose its selector.
        low, mask = pivots[i]
        low ^= 1<<i
        while low:
            j = low.bit_length()-1
            w, q = pivots[j]
            low ^= w
            mask ^= q
        check = 0
        while mask:
            k = (mask & -mask).bit_length()-1
            mask ^= 1 << k
            out[k] |= 1 << i
            check ^= rows[k]
        assert check == 1<<i
    return out


def with_pages(name, vals, size=16):
    parts = [vals[i:i+size] for i in range(0,len(vals),size)]
    lines = [f"private def {name}Part{i} : Array ℕ := #["+",".join(map(hex,part))+"]" for i,part in enumerate(parts)]
    lines += [f"private def {name}Parts : Array (Array ℕ) := #["+",".join(f"{name}Part{i}" for i in range(len(parts)))+"]",
        f"def {name} (i : ℕ) : ℕ := (({name}Parts[i/{size}]?).getD #[])[i%{size}]?.getD 0"]
    return "\n".join(lines)


def block_sizes(lanes):
    """Separate neighboring selector bits using successively smaller groups."""
    size = 1 << ((lanes - 1).bit_length() - 1)
    while size:
        yield size
        size //= 2


def ranks_release():
    local, big = load_rows()
    base = ['import FriedlandPackedDefs', 'import MixedCapData', '',
            '/-! Packed left inverses for the mixed-cap binary test. -/',
            '', 'namespace FriedlandMixedRankData', 'open FriedlandPackedRows',
            'set_option maxRecDepth 500000', 'set_option maxHeartbeats 0',
            'set_option exponentiation.threshold 2000000', '']
    for stride, lanes in [(240,240), (746,746)]:
        name=f"spread{stride}_{lanes}"
        base.extend([f"def {name} (mask : ℕ) : ℕ :=", "  let w := mask"])
        for h in block_sizes(lanes):
            # Generate masks from their periodic form to avoid huge literals.
            groups=(lanes+h-1)//h
            base.append(f"  let w := (w ||| (w <<< {(stride-1)*h})) &&& (geom {stride*h} {groups} * (2^{h}-1))")
        base.extend([f"  w &&& geom {stride} {lanes}", "",
            f"theorem mask{stride} (x : ℕ) : ({name} x &&& geom {stride} {lanes}) = {name} x := by",
            "  unfold "+name, "  rw [Nat.and_assoc, Nat.and_self]", ""])
    base.extend(["def Certificate (s n m : ℕ) (rows : ℕ → ℕ) : Prop :=",
             "  (∀ k : Fin m, rows k.val < 2^s) ∧ ∃ f : ℕ → ℕ,",
             "    (∀ k : Fin m, f k.val &&& geom s n = f k.val) ∧",
             "    acc rows f m = geom (s+1) n", "",
             "end FriedlandMixedRankData"])
    (ROOT/"FriedlandMixedRankData.lean").write_text("\n".join(base)+"\n")
    chunk_size=16
    modules=[]
    for first in range(0,len(local),chunk_size):
        subset=local[first:first+chunk_size]
        name = f"FriedlandMixedRank{first//chunk_size:02d}"
        modules.append(name)
        text=["import FriedlandMixedRankData", "",
              f"/-! Binary left inverses for charts {first} through {first+len(subset)-1}. -/", "",
              "namespace FriedlandMixedRankData", "open FriedlandPackedRows FriedlandMixedData",
              "set_option maxRecDepth 500000", "set_option maxHeartbeats 0",
              "set_option exponentiation.threshold 2000000",""]
        for j,rows in enumerate(subset, first):
            name_sel=f"sel{j}"
            text.extend([with_pages(name_sel,inverse_selectors(rows,240)), "",
                f"theorem chart{j} : Certificate 240 240 241 (localRow {j}) := by",
                f"  refine ⟨?_, fun i => spread240_240 ({name_sel} i), fun _ => mask240 _, ?_⟩",
                "  · decide +kernel", "  · decide +kernel", ""])
        text.append("end FriedlandMixedRankData")
        (ROOT/(name+".lean")).write_text("\n".join(text)+"\n")
    glob=["import FriedlandMixedRankData", "", "/-! Binary left inverse for the three coupled relation blocks. -/", "",
          "namespace FriedlandMixedRankData","open FriedlandPackedRows FriedlandMixedData",
          "set_option maxRecDepth 500000","set_option maxHeartbeats 0",
          "set_option exponentiation.threshold 2000000","",
          with_pages("globalSel",inverse_selectors(big,746)),"",
          "theorem globalCertificate : Certificate 746 746 750 globalRow := by",
          "  refine ⟨?_, fun i => spread746_746 (globalSel i), fun _ => mask746 _, ?_⟩",
          "  · decide +kernel","  · decide +kernel","", "end FriedlandMixedRankData"]
    (ROOT/"FriedlandMixedGlobalRank.lean").write_text("\n".join(glob)+"\n")
    return modules


def conclusion(modules):
    lines = [*(f"import {name}" for name in modules), "import FriedlandMixedGlobalRank", "import FriedlandPackedDiagonal",
             "", "/-! Kernel certification of the 193 individual charts and their three coupled relations. -/", "",
             "namespace FriedlandMixedRanks", "open FriedlandMixedRankData FriedlandMixedData FriedlandPackedRows FriedlandBinaryRows",
             "set_option maxRecDepth 500000", "set_option maxHeartbeats 0",
             "set_option exponentiation.threshold 2000000","",
             "private theorem witness (t : Fin 193) : Certificate 240 240 241 (localRow t.val) := by",
             "  fin_cases t", *(f"  · exact chart{i}" for i in range(193)), "",
             "theorem localKernel (t : Fin 193) (v : Fin 240 → ZMod 2)",
             "    (van : ∀ i : Fin 241, (∑ j : Fin 240, bit (localRow t.val i.val) j.val * v j) = 0) : v = 0 := by",
             "  obtain ⟨bound, f, mask, equality⟩ := witness t",
             "  exact kernel_of_diagonal (localRow t.val) f (by decide) bound mask equality v van", "",
             "theorem globalKernel (v : Fin 746 → ZMod 2)",
             "    (van : ∀ i : Fin 750, (∑ j : Fin 746, bit (globalRow i.val) j.val * v j) = 0) : v = 0 := by",
             "  obtain ⟨bound, f, mask, equality⟩ := globalCertificate",
             "  exact kernel_of_diagonal globalRow f (by decide) bound mask equality v van", "",
             "end FriedlandMixedRanks", "", "#print axioms FriedlandMixedRanks.localKernel",
             "#print axioms FriedlandMixedRanks.globalKernel"]
    (ROOT/"FriedlandMixedRanks.lean").write_text("\n".join(lines)+"\n")

if __name__ == "__main__":
    conclusion(ranks_release())
