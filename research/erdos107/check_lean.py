"""Compile the research modules and import their reported theorems in a fresh Lean process."""

from pathlib import Path
from shutil import copytree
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
    'MonotoneLift',
    'MonotonePath',
    'MonotonePolygon',
    'PositiveBoundary',
    'PositiveSinks',
    'BlockLift',
    'BlockBoundary',
    'HingeNormalForm',
    'RankFan',
    'RankWall',
    'RankFanGeometry',
    'HalvingGeometry',
    'HalvingCounterexample',
    'IndexedHinge',
    'AbstractHinge',
    'OppositePairLines',
    'RealOppositePairLines',
    'WindowCriterion',
    'FailedWindowRectangle',
    'FailedWindowSupport',
    'ExposedWindowFlanks',
    'OldFlankTriangles',
    'OldRaySeparator',
    'ThreePositiveIntervals',
    'OppositeFourCoverage',
    'RealIntervalCoverage',
    'ThirteenIntervalCoverage',
    'CommonSixCap',
    'CommonSixCertificate',
    'CommonSixObservers',
    'ArbitraryOldCoverage',
    'TotalOldCrossings',
    'CrossingPacking',
    'ChordTwin',
    'FourOppositeWitnesses',
    'QuartetNecessity',
    'TwinSharpControl',
    'TwinSharpGeometry',
    'TwinSourceRealization',
    'RealWallGeometry',
    'ThinObserverCut',
    'OpposedTriples',
    'ThinObserverExample',
    'OldChainCriterion',
    'ThinObserverSix',
    'ThinObserverExact',
    'WedgeSevenSearch',
    'WedgeTenData',
    'WedgeTenChains',
    'WedgeTenExhaustion',
    'WedgeTenWall',
    'NineteenSeedCut',
    'RealSeedCut',
    'WedgeCapArc',
    'WedgeFiveObservers',
    'WedgeInsertionCertificate',
    'WedgeInsertionGeometry',
    'WallSideInterpolation',
    'WedgeWallPattern',
    'WedgeWallLift',
    'WedgeTenGeometry',
    'WedgeFlankWitness',
    'WedgeFlankProduct',
    'WedgeFlankThreshold',
    'SeedCutCapacity',
    'FiveWedgeFlanks',
    'WedgeChainCriterion',
    'FiniteQuartetExclusion',
    'WedgeFlankData',
    'WedgeFlankExample',
    'UnorderedFiveWedge',
    'FiveObserverFrames',
    'FiveWedgeExample',
    'FourWedgeAvoidance',
    'FourEndpointViews',
    'VariableObserverCuts',
    'MandatoryCapEdges',
    'JointInsertionRules',
    'JointWedgeCertificate',
    'JointWedgePost',
    'JointWedgeWallPattern',
    'JointWedgeWallLift',
    'ManyWedgeCertificate',
    'ManyWedgeWall',
    'ManyWedgeRayOrder',
    'SixWedgeRefutation',
    'SixWedgeCertificate',
    'SixWedgeSurvival',
    'WedgeObserverProfile',
    'TwinObserverFrames',
    'SevenFrameSecant',
    'TwinFrameSeparator',
    'ZeroCrossingSegments',
    'ZeroCrossingGeometry',
    'ZeroCrossingTwins',
    'ZeroCrossingWall',
    'GeometricInsertionAssignment',
    'NormalizedInsertionCertificate',
    'FastNormalizedRows',
    'NormalizedInsertionSource',
    'ZeroAnchorSubstitution',
    'ZeroCrossingRefutation',
    'ZeroCrossingData',
    'ZeroCrossingSourceRows',
    'ZeroCrossingSources',
    'ZeroCrossingStationary',
    'ZeroCrossingExample',
    'ZeroCrossingSurvival',
    'AffineCircuitRows',
    'SingleCrossingCounter',
    'SingleCrossingInsertion',
    'SingleCrossingGlue',
    'EndpointCrossingCriterion',
    'SingleCrossingExamples',
    'TwoCrossingCones',
    'TwoCrossingFourObservers',
    'ThreeCrossingSharp',
    'InsertionRuleSupport',
    'PointedAnchorSubstitution',
    'UnqueriedMixedTriple',
    'OneOmittedComparison',
    'OneCrossingNormalization',
    'OneCrossingPointed',
    'OneCrossingProfiles',
    'OneCrossingWall',
    'OneCrossingSeedAudit',
    'OneCrossingAuditReader',
    'OneOldColumn',
    'OneOldColumnExample',
    'OneCrossingExample',
    'OneCrossingExtreme',
    'AffineCircuitRealization',
    'OneCrossingInput',
    'OneCrossingPrefixData',
    'OneCrossingOrdinaryRows',
    'OneCrossingAffineRows',
    'OneCrossingPhysicalPrefix',
    'SingleCrossingRefutation',
    'SingleCrossingLayoutFacts',
    'SingleCrossingRowMatch',
    'SingleCrossingResult',
    'OneCrossingStationary',
    'OneCrossingSurvival',
    'SingleCrossingGoal',
    'FiniteSecantExtension',
    'StationaryLabels',
    'SupportedConvexSeven',
    'StationaryWitnessTransport',
    'StationaryWallWitness',
    'StationaryOneCrossingPrefixData',
    'StationaryOneCrossingOrdinary',
    'StationaryOneCrossingSupport',
    'StationarySingleCrossingRefutation',
    'StationarySingleCrossingLayout',
    'StationaryOneCrossingResult',
    'StationaryOneCrossingExample',
    'InsertionFormulaMatch',
    'SingleObserverCounter',
    'MarkedColumnData',
    'MarkedColumnOrdinaryRows',
    'MarkedColumnSources',
    'SingleObserverRefutation',
    'SingleObserverLayout',
    'SingleObserverResult',
    'OneColumnSorted',
    'MarkedColumnStationary',
    'MarkedColumnSurvival',
    'FlankAgreement',
    'FlankFourData',
    'FlankFourSources',
    'FlankFourConditions',
    'FlankFourRefutation',
    'FlankFourPost',
    'FlankFourStationary',
    'FlankFourSurvival',
    'FlankFourCapacity',
    'FlankFourExample',
    'FlankFourExampleWall',
    'TwoCrossingPattern',
    'TwoCrossingWall',
    'TwoCrossingCounter',
    'TwoCrossingInsertion',
    'StationaryCrossingCount',
    'StationaryCountTransport',
    'MatchedCrossingQuadrilateral',
    'TwoCrossingEndpointOrder',
    'TwoCrossingSourceData',
    'TwoCrossingOrdinarySources',
    'TwoCrossingSourceAudit',
    'TwoCrossingPhysicalPrefix',
    'TwoCrossingRefutation',
    'TwoCrossingSourceMatch',
    'TwoCrossingKernelResult',
    'StationaryCountWall',
    'TwoCrossingStationaryResult',
    'FourColumnGate',
    'FourColumnExample',
    'RowColumnBracket',
    'UnqueriedCrossingPairs',
    'StationaryCrossingExceptions',
    'ThreeCrossingCounter',
    'ThreeCrossingInsertion',
    'StationaryAngularCount',
    'RankedCrossingCapacity',
    'CrossingCapacityExamples',
    'CrossingCapacityWalls',
    'SharpRankedCrossingCapacity',
    'StationaryInsertionSource',
    'ThreeCrossingSourceData',
    'ThreeCrossingOrdinarySources',
    'ThreeCrossingSourceAudit',
    'ThreeCrossingRefutation',
    'ThreeCrossingSourceMatch',
    'ThreeCrossingKernelResult',
    'ThreeCrossingStationaryResult',
    'GroupedObserverCounter',
    'GroupedObserverInsertion',
    'GroupedObserverWall',
    'BalancedBracketRows',
    'ElevenBracketObstruction',
    'TenObserverGateData',
    'TenObserverGateRefutation',
    'TenObserverInsertion',
    'TenObserverCrossingMinimum',
    'SeedTurnClosure',
    'TwoCrossingSeedRigidity',
    'ThreeCrossingSeedRigidity',
    'FullObserverColumns',
    'FullObserverColumnWalls',
    'PackedRup',
    'ExteriorSecantExtension',
    'DeletedFlankSupport',
    'DeletedFlankLabels',
    'DeletedFlankCrossings',
    'DeletedFlankTransport',
    'DeletedFlankMask',
    'DeletedFlankExample',
    'DeletedFlankAddBack',
    'MaskedTwoCrossing',
    'DeletedRankedData',
    'DeletedRankedRefutation',
    'DeletedRankedRows',
    'DeletedRankedAudit',
    'DeletedRankedMatch',
    'DeletedRankedKernel',
    'DeletedRankedResult',
    'SeedFamilyMasks',
    'SeedFamilyTransfer',
    'SeedFamilyCoordinates',
    'SeedFamilyCube',
    'SeedFamilyWalls',
    'SeedFamilyClassification',
    'SeedFamilyMixedExample',
    'SeedFamilyPureExclusion',
    'SeedFamilySourceData',
    'SeedFamilyOrdinarySources',
    'SeedFamilySourceAudit',
    'SeedFamilyRefutation',
    'SeedFamilySourceMatch',
    'SeedFamilyKernelResult',
    'SeedFamilyExact',
    'SeedFamilyStationaryResult',
    'NineParityGadget',
    'NineParityPhysical',
    'NineParityExample',
    'SeedSecantWedges',
    'HeptagonFan',
    'HeptagonFanExchange',
    'HeptagonFanMinimum',
    'HeptagonFanCatalogue',
    'PolygonFan',
    'SplitInheritance',
    'SeedSplitMinor',
    'SplitPermutationAudit',
    'SeedMutationLocus',
    'SeedSplitRepair',
    'RetainedSplitMinor',
    'DistinctSeedExchange',
    'DistinctSeedStationary',
    'SeedGuardRepair',
    'SeedGuardReadback',
    'SeedGuardCandidates',
    'SeedGuardCompatibility',
    'SeedGuardReduction',
    'GuardedSeedProjection',
    'GuardedStationaryPrefix',
    'GuardedSeedPhysical',
    'GuardedSeedInput',
    'GuardedSeedCoordinates',
    'GuardedSeedAvoidance',
    'GuardedSeedExtensions',
    'ChordRepairHexagons',
    'ChordRepairWall',
    'GuardedChordBlockers',
    'GuardedChordCensus',
    'GuardedChordClassification',
    'ChordWallFrontier',
    'ConvexRayNeighbors',
    'OppositePentagonPair',
    'ResidualPentagonChains',
    'ResidualPentagonFrontier',
    'ResidualPentagonPairs',
    'PentagonRectangle',
    'ResidualPentagonRectangles',
    'PentagonCoreCapacity',
    'PentagonCrossingWindows',
    'NestedAnchorObstruction',
    'NestedPentagonExample',
    'NestedPentagonWall',
    'WindowIncidenceBound',
    'CrossingWindowGeometry',
    'CrossingWindowMasks',
    'LostCorePentagons',
    'WindowWallThreshold',
    'LostCoreFronts',
    'TwoPointPolygon',
    'PolygonWindowFrontier',
    'PolygonExtensionSearch',
    'OrdinarySourceQuarters',
    'GuardedSeedSourceData',
    'GuardedSeedQuarterOne',
    'GuardedSeedQuarterTwo',
    'GuardedSeedQuarterThree',
    'GuardedSeedQuarterFour',
    'GuardedSeedSourceAudit',
    'GuardedSeedOrdinarySources',
    'GuardedSeedRefutation',
    'GuardedSeedRowMatch',
    'GuardedSeedResult',
    'SeedGuardFourteenTransfer',
    'SeedGuardNineTransfer',
    'SeedGuardFourteenResult',
    'OpenObserverCells',
    'GroupedObserverData',
    'GroupedObserverQuarterOne',
    'GroupedObserverQuarterTwo',
    'GroupedObserverQuarterThree',
    'GroupedObserverQuarterFour',
    'GroupedObserverRows',
    'GroupedObserverStationary',
    'GroupedObserverRefutation',
    'GroupedObserverResult',
    'GroupedObserverSurvival',
    'ThreeObserverSurvival',
)
AXIOM_REPORT = re.compile(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]+)\]|does not depend on any axioms)")
PERMITTED_AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}


def fresh_imports(modules, build):
    """Load large numerical objects first during the joint native readback."""
    ordered = sorted(modules, key=lambda name: (build / (name + '.olean')).stat().st_size, reverse=True)
    return ''.join('import '+name+'\n' for name in ordered)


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


def check_fresh(directory, build, environment, reports):
    """Reimport every reported declaration, keeping dependent results together."""
    batches = [list(reports)]
    verified = {}
    completed = 0
    while batches:
        batch = batches.pop()
        expected = {name: axioms for module in batch for name, axioms in reports[module].items()}
        source = fresh_imports(batch, build) + '/-! Read back the checked research declarations. -/\n'
        source += ''.join(f'#print axioms {name}\n' for name in sorted(expected))
        try:
            actual = check(['--stdin'], build, environment, source)
        except RuntimeError as error:
            # The native loader may fail to map two multi-gigabyte certificate
            # objects in one process. All declarations still need a fresh import.
            failure = re.fullmatch(r"<stdin>:\d+:\d+: error: failed to read file '([^'\n]+\.olean)'\s*", str(error))
            if len(batch) == 1 or failure is None:
                raise
            obj = Path(failure.group(1))
            if obj.parent != build or obj.stem not in reports or obj.stat().st_size < 2**31:
                raise
            dependent = {obj.stem}
            for module in reports:
                imports = re.findall(r'^import ([\w.]+)$', (directory / (module + '.lean')).read_text(), re.M)
                if dependent.intersection(imports):
                    dependent.add(module)
            separate = [module for module in batch if module in dependent]
            other = [module for module in batch if module not in dependent]
            if not separate or not other:
                middle = len(batch) // 2
                separate, other = batch[:middle], batch[middle:]
            batches.extend([other, separate])
            continue
        if actual != expected:
            raise RuntimeError('Fresh import disagreed with the compilation reports.')
        verified.update(actual)
        completed += 1
    return verified, completed


def check_original(path, module, theorem, build, environment):
    """Audit an unmodified submission and reimport its entry point by name."""
    source = build.joinpath(*module.split('.')).with_suffix('.lean')
    source.parent.mkdir(parents=True, exist_ok=True)
    directive = f'#print axioms {theorem}\n'
    source.write_bytes(path.read_bytes() + b'\n' + directive.encode())
    # The registered geometry uses a simpa that the current style linter shortens.
    compiled = check(['-Dlinter.unnecessarySimpa=false', '-o', str(source.with_suffix('.olean')),
                      str(source.relative_to(build))], build, environment)
    imported = check(['--stdin'], build, environment, f'import {module}\n/-! Fresh import of the original entry point. -/\n{directive}')
    if set(compiled) != {theorem} or compiled != imported:
        raise RuntimeError(f'{path.name}: fresh import disagreed with the source.')
    print(f'{path.name}: verified {theorem}', flush=True)


def check_reductions(directory, build, environment):
    """Build the registered geometry and check the alternate cut family in isolation."""
    registered = directory.parents[1] / 'reductions'
    for step in ('R1', 'R1.H1.R1'):
        identifier = 'Erdos107.erdos_107.' + step
        name = 'R_' + identifier.replace('.', '_')
        check_original(registered / (identifier + '.lean'), 'OMAReductions.' + name,
                       'OMA.' + name + '.main', build, environment)

    # The historical number also names a different registered reduction. Only
    # this temporary search path exposes the alternate parent to its three children.
    sources = directory / 'cut-capacity'
    with TemporaryDirectory() as isolated:
        # Lean resolves a module prefix under a single search root. Carry the
        # two registered dependencies into the alternate parent's module tree.
        copytree(build / 'OMAReductions', Path(isolated) / 'OMAReductions')
        search = {**environment, 'LEAN_PATH': isolated + os.pathsep + environment['LEAN_PATH']}
        parent = 'R_Erdos107_erdos_107_R1_H1_R1_H3_R1'
        check_original(sources / 'CutReduction.lean', 'OMAReductions.' + parent,
                       'OMA.' + parent + '.main', Path(isolated), search)
        for module in ('BinomialWeight', 'SeparatedJoin', 'ClassicalRange'):
            check_original(sources / (module + '.lean'), module, 'OMA.solution', Path(isolated), search)


def main():
    directory = Path(__file__).resolve().parent
    libraries = [str(Path(p).resolve()) for p in os.environ.get('LEAN_PATH', '').split(os.pathsep) if p]
    print(subprocess.check_output(['lean', '--version'], text=True).strip(), flush=True)
    with TemporaryDirectory() as temp:
        environment = {**os.environ, 'LEAN_PATH': os.pathsep.join([temp, *libraries])}
        check_reductions(directory, Path(temp), environment)
        reports = {}
        for module in MODULES:
            target = Path(temp) / (module + '.olean')
            declarations = check(['-o', str(target), module + '.lean'], directory, environment)
            reports[module] = declarations
            print(f'{module}: {len(declarations)} declarations', flush=True)
        verified, batches = check_fresh(directory, Path(temp), environment, reports)
        print(f'Fresh import verified {len(verified)} declarations in {batches} batches.')


if __name__ == '__main__':
    main()
