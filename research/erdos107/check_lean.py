"""Compile the research modules and import their reported theorems in a fresh Lean process."""

from pathlib import Path
from tempfile import TemporaryDirectory
import os
import re
import subprocess


MODULES = (
    'PairExtensions',
    'CornerObstruction',
    'CommonBase',
    'SharpForAllSizes',
    'ExtensionGeometry',
    'RepairDegrees',
    'RepairIntersections',
    'ReplacementEdge',
    'HullChord',
    'EarDiagonal',
    'EdgeBase',
    'OneSideRepair',
    'AcrossEdge',
    'HullExtensions',
    'HullSupportCap',
    'HullIncidence',
    'HiddenHeptagon',
    'NestedLines',
    'MutationWall',
    'WallEdge',
    'OppositeWallEdge',
    'OldWallHexagon',
    'RationalWall',
    'RealWallEdge',
    'NestedHexagon',
    'EdgeChainChart',
    'WallEdgeChart',
    'ObliqueWall',
    'PocketRepairs',
    'DoubleReplacements',
    'EdgeChainSplice',
    'EdgeRepairFamily',
    'ThreeEdgeRepairs',
    'OppositeViews',
    'SixHexagons',
    'InteriorHeptagons',
    'DifferentHiddenExample',
    'RootedRepairClosure',
    'RootedPacket',
    'InteriorRepairPattern',
    'RootedReplacement',
    'WitnessCore',
    'WitnessMinimum',
    'NoOppositeH2',
    'ChainForcing',
    'SkewWallBlocks',
    'SkewWallFan',
    'SixCapOldSide',
    'PentagonCut',
    'PentagonCutExample',
    'OpposingCupExample',
    'RealCupCut',
    'ShortSwapObstruction',
    'HullEndpointSignWitness',
    'HullBracketObstruction',
    'NineBracketCut',
    'SignedSplitCapacity',
    'SignedSplitBudget',
    'MarkedCut',
    'InteriorPattern',
    'MarkedPresence',
    'MarkedSplitAudit',
    'SplitInteriorSurvivor',
    'SkewWallObstructions',
    'SkewWallThreshold',
    'CriticalWallBlocks',
    'ObliqueReplacement',
    'AngularSeventeen',
    'SeventeenWallBridge',
    'CrossWallChains',
    'CrossWallExample',
    'MissedWallFlank',
    'FlankedWallChain',
    'NestedWallCompletion',
    'ReversedRealWall',
    'ReversedDeletion',
    'FourteenChainForcing',
    'ChainRanks',
    'UniversalCriteria',
    'MutationCertificate',
    'MutationGeometry',
    'RegisteredInsertion',
    'StationaryChainSemantics',
    'FixedSwapGate',
    'FixedSwapStationary',
    'FixedSwapRegistered',
    'SparseSwapCompletion',
    'SplitRegistered',
    'SixPointSplit',
    'LocalSwapSurvivor',
)
AXIOM_REPORT = re.compile(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]+)\]|does not depend on any axioms)")
PERMITTED_AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}


def check(arguments, directory, environment, source=None):
    result = subprocess.run(
        ['lean', '-j2', *arguments],
        cwd=directory,
        env=environment,
        input=source,
        capture_output=True,
        text=True,
    )
    output = result.stdout + result.stderr
    if result.returncode or any(marker in output for marker in ('error:', 'warning:', 'sorryAx')):
        raise RuntimeError(output)
    declarations = dict(AXIOM_REPORT.findall(output))
    if not declarations or any(names and set(names.split(', ')) - PERMITTED_AXIOMS
                               for names in declarations.values()):
        raise RuntimeError('Unexpected axiom report\n' + output)
    return declarations


def main():
    directory = Path(__file__).resolve().parent
    libraries = [str(Path(p).resolve()) for p in os.environ.get('LEAN_PATH', '').split(os.pathsep) if p]
    print(subprocess.check_output(['lean', '--version'], text=True).strip(), flush=True)
    with TemporaryDirectory() as temp:
        environment = {**os.environ, 'LEAN_PATH': os.pathsep.join([temp, *libraries])}
        expected = {}
        for module in MODULES:
            target = Path(temp) / (module + '.olean')
            declarations = check(['-o', str(target), module + '.lean'], directory, environment)
            expected.update(declarations)
            print(f'{module}: {len(declarations)} declarations', flush=True)
        imports = ''.join(f'import {module}\n' for module in MODULES)
        body = '/-! Independent readback of the declared research results. -/\n'
        body += ''.join(f'#print axioms {name}\n' for name in sorted(expected))
        if check(['--stdin'], temp, environment, imports + body) != expected:
            raise RuntimeError('Fresh import disagreed with the compilation reports.')
        print(f'Fresh import verified {len(expected)} declarations.')


if __name__ == '__main__':
    main()
