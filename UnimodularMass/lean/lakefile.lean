import Lake
open Lake DSL

-- The optional local profile links prebuilt dependencies under .lake/offline.
-- A fresh checkout uses the pinned Git dependency.
def usePrebuilt : Bool := run_io
  let root := __dir__ / ".lake" / "offline" / "lib" / "lean"
  return (← (root / "Mathlib" / "Analysis" / "Matrix" / "PosDef.olean").pathExists) &&
         (← (root / "Aesop.olean").pathExists)

package unimodularMass where
  buildDir := if usePrebuilt then ".lake/offline" else ".lake/build"

meta if !usePrebuilt then
  require mathlib from git "https://github.com/leanprover-community/mathlib4.git" @
    "520045ab14e26149ee970e2e617ca04b09bde5d6"

@[default_target]
lean_lib Mass

@[default_target]
lean_lib Transfer

@[default_target]
lean_lib Approx
@[default_target]
lean_lib IntegralBox
@[default_target]
lean_lib Weighted
@[default_target]
lean_lib Binet
@[default_target]
lean_lib Scalar

@[default_target]
lean_lib Comparison

@[default_target]
lean_lib OneDim

@[default_target]
lean_lib Projection

@[default_target]
lean_lib Parity

@[default_target]
lean_lib Characters

@[default_target]
lean_lib Moments

@[default_target]
lean_lib Capacity

@[default_target]
lean_lib Start

@[default_target]
lean_lib Gaussian

@[default_target]
lean_lib DoubleLaw

@[default_target]
lean_lib Halves

@[default_target]
lean_lib Tagged

@[default_target]
lean_lib Energy

@[default_target]
lean_lib Split

@[default_target]
lean_lib Lower

@[default_target]
lean_lib Probe

@[default_target]
lean_lib Witness

@[default_target]
lean_lib Tight

@[default_target]
lean_lib AllLaws

@[default_target]
lean_lib Theorem

@[default_target]
lean_lib Signing

@[default_target]
lean_lib Triples

@[default_target]
lean_lib CountTriples

@[default_target]
lean_lib Growth

@[default_target]
lean_lib EntropyTarget

@[default_target]
lean_lib FourCopies

@[default_target]
lean_lib Exchange

@[default_target]
lean_lib FourBound

@[default_target]
lean_lib ScaledSplit

@[default_target]
lean_lib SharpCost

@[default_target]
lean_lib ConvexOrder

@[default_target]
lean_lib OrderedLimit

@[default_target]
lean_lib CenteredAtom

@[default_target]
lean_lib Flatten

@[default_target]
lean_lib GridCap

@[default_target]
lean_lib Peeling

@[default_target]
lean_lib BasisCap

@[default_target]
lean_lib PeakBound

@[default_target]
lean_lib SharpUpper

@[default_target]
lean_lib MeanBox

@[default_target]
lean_lib TiltSites

@[default_target]
lean_lib CenterCount

@[default_target]
lean_lib ActiveBox

@[default_target]
lean_lib Jensen

@[default_target]
lean_lib Duality

@[default_target]
lean_lib EntropyDual

@[default_target]
lean_lib Conditional

@[default_target]
lean_lib RankEntropy

@[default_target]
lean_lib RankJensen

@[default_target]
lean_lib CorrectMass

@[default_target]
lean_lib CountableMean

@[default_target]
lean_lib IntervalFibers

@[default_target]
lean_lib SeriesJensen

@[default_target]
lean_lib Prescribed

@[default_target]
lean_lib FlatFiber

@[default_target]
lean_lib SignedSeries

@[default_target]
lean_lib WeightedSeries

@[default_target]
lean_lib BoxRound

@[default_target]
lean_lib FitMean

@[default_target]
lean_lib ProductMax

@[default_target]
lean_lib OptimalCount

@[default_target]
lean_lib FiberProjection

@[default_target]
lean_lib OrderedRound

@[default_target]
lean_lib UniqueProduct

@[default_target]
lean_lib WeightedDickson

@[default_target]
lean_lib SparseEdit

@[default_target]
lean_lib OpenTargets

@[default_target]
lean_lib InfoBasic

@[default_target]
lean_lib InfoGain

@[default_target]
lean_lib BinEntropy

@[default_target]
lean_lib FiniteCuts

@[default_target]
lean_lib Offset

@[default_target]
lean_lib OffsetEntropy

@[default_target]
lean_lib ScalarRound

@[default_target]
lean_lib Disintegrate

@[default_target]
lean_lib QuantileBranch

@[default_target]
lean_lib BranchEntropy

@[default_target]
lean_lib RoundMix

@[default_target]
lean_lib Dimension

@[default_target]
lean_lib SiteExtension

@[default_target]
lean_lib Partition

@[default_target]
lean_lib CountsDual

@[default_target]
lean_lib DimensionCounts

@[default_target]
lean_lib IntervalDimension

@[default_target]
lean_lib IntervalCounts

@[default_target]
lean_lib CountableLaw

@[default_target]
lean_lib EntropySeries

@[default_target]
lean_lib CorrectSequence

@[default_target]
lean_lib InputSequence

@[default_target]
lean_lib FirstTight

@[default_target]
lean_lib SignedConvex

@[default_target]
lean_lib UpperEntropy

@[default_target]
lean_lib Integrable

@[default_target]
lean_lib InteriorDimension

@[default_target]
lean_lib BinaryTriples

@[default_target]
lean_lib TripleGeometry

@[default_target]
lean_lib WorstLoss

@[default_target]
lean_lib TripleLoss

@[default_target]
lean_lib WorstGrowth

@[default_target]
lean_lib Geometric

@[default_target]
lean_lib RayMass

@[default_target]
lean_lib RayLaw

@[default_target]
lean_lib MixedSites

@[default_target]
lean_lib InfiniteProduct

@[default_target]
lean_lib EndpointControl

@[default_target]
lean_lib InfiniteMaximum

@[default_target]
lean_lib RayPrescribed

@[default_target]
lean_lib LawTail

@[default_target]
lean_lib MeanConvergence

@[default_target]
lean_lib LimitMeans

@[default_target]
lean_lib BoundedMeans

@[default_target]
lean_lib Exhaust

@[default_target]
lean_lib PeakLimit

@[default_target]
lean_lib PeakMaximum

@[default_target]
lean_lib UniquePeak

@[default_target]
lean_lib RayFormula

@[default_target]
lean_lib BinomialMinimum

@[default_target]
lean_lib CentralBinomial

@[default_target]
lean_lib BitPolynomials

@[default_target]
lean_lib BitMinimizer

@[default_target]
lean_lib MeanAtom

@[default_target]
lean_lib TiltRange

@[default_target]
lean_lib ScalarCapacity

@[default_target]
lean_lib StableForms

@[default_target]
lean_lib RootProducts

@[default_target]
lean_lib PositiveSlice

@[default_target]
lean_lib UpperDerivative

@[default_target]
lean_lib Regularized

@[default_target]
lean_lib LineBound

@[default_target]
lean_lib StableExtraction

@[default_target]
lean_lib LevelCapacity

@[default_target]
lean_lib MarginalDual

@[default_target]
lean_lib SlotMarginals

@[default_target]
lean_lib AssignmentProduct

@[default_target]
lean_lib AssignmentCapacity

@[default_target]
lean_lib AssignmentEntropy

@[default_target]
lean_lib ChoiceStability

@[default_target]
lean_lib BlockCuts

@[default_target]
lean_lib BlockGain

@[default_target]
lean_lib BlockFrame

@[default_target]
lean_lib ColumnLaws

@[default_target]
lean_lib BlockStep

@[default_target]
lean_lib BlockEntropy

@[default_target]
lean_lib BipartiteTU

@[default_target]
lean_lib MarginMatrix

@[default_target]
lean_lib MarginRank

@[default_target]
lean_lib TablePrefixes

@[default_target]
lean_lib TableEdits

@[default_target]
lean_lib LawMaps

@[default_target]
lean_lib TableLaw

@[default_target]
lean_lib TableFrame

@[default_target]
lean_lib TableTransport

@[default_target]
lean_lib ColumnLabels

@[default_target]
lean_lib LabelCounts

@[default_target]
lean_lib LabelCoupling

@[default_target]
lean_lib ThreeRows

@[default_target]
lean_lib ThreeCounts

@[default_target]
lean_lib Scenarios

@[default_target]
lean_lib VariableTables

@[default_target]
lean_lib Subadditive

@[default_target]
lean_lib DummySlots

@[default_target]
lean_lib DummyCounts

@[default_target]
lean_lib DiscardSlots

@[default_target]
lean_lib RepairDirection

@[default_target]
lean_lib RepairPath

@[default_target]
lean_lib RepairMove

@[default_target]
lean_lib RepairAbs

@[default_target]
lean_lib RepairPair

@[default_target]
lean_lib RepairPatch

@[default_target]
lean_lib RepairCompact

@[default_target]
lean_lib RepairTheorem

@[default_target]
lean_lib RepairSupport

@[default_target]
lean_lib StochasticRepair

@[default_target]
lean_lib MaskError

@[default_target]
lean_lib CorrectedMasks

@[default_target]
lean_lib TableFraction

@[default_target]
lean_lib EditExpectation

@[default_target]
lean_lib JoinLaw

@[default_target]
lean_lib HeightProcedure

@[default_target]
lean_lib HeightLoss

@[default_target]
lean_lib HeightCounts

@[default_target]
lean_lib VaryingEntropy

@[default_target]
lean_lib TableLegacy

@[default_target]
lean_lib FourColumns

@[default_target]
lean_lib BinaryLayers

@[default_target]
lean_lib TwoTermConvolution

@[default_target]
lean_lib LayerSequence

@[default_target]
lean_lib BinaryGrids

@[default_target]
lean_lib BinaryCapacity

@[default_target]
lean_lib BinaryTables

@[default_target]
lean_lib LogVolume

@[default_target]
lean_lib InverseForms

@[default_target]
lean_lib StepCovariance

@[default_target]
lean_lib StepCosts

@[default_target]
lean_lib LinearBias

@[default_target]
lean_lib BiasedForms

@[default_target]
lean_lib BackwardStep

@[default_target]
lean_lib TerminalBall

@[default_target]
lean_lib SmallBall

@[default_target]
lean_lib SlotTilt

@[default_target]
lean_lib QuadraticTilt

@[default_target]
lean_lib PenalizedPartition

@[default_target]
lean_lib PenaltyDual

@[default_target]
lean_lib BalancedSlots

@[default_target]
lean_lib BridgeMasks

@[default_target]
lean_lib BridgeFactor

@[default_target]
lean_lib BridgeCounts

@[default_target]
lean_lib SignedLocal

@[default_target]
lean_lib LogTangents

@[default_target]
lean_lib CrossLaw

@[default_target]
lean_lib ProjectedEnergy

@[default_target]
lean_lib ProjectedEntropy

@[default_target]
lean_lib IntrinsicCost

@[default_target]
lean_lib DimensionLocal

@[default_target]
lean_lib CompleteMinors

@[default_target]
lean_lib RowChange

@[default_target]
lean_lib BasisTransfer

@[default_target]
lean_lib CardinalityJensen

@[default_target]
lean_lib BasisFormula

@[default_target]
lean_lib BinaryFaces

@[default_target]
lean_lib GraphBox

@[default_target]
lean_lib SegmentBox

@[default_target]
lean_lib ThreePointLaw

@[default_target]
lean_lib SegmentFamily

@[default_target]
lean_lib UniformCube

@[default_target]
lean_lib Conditioning

@[default_target]
lean_lib PairFibers

@[default_target]
lean_lib PairMaximum

@[default_target]
lean_lib PairFormula

@[default_target]
lean_lib TailEstimate

@[default_target]
lean_lib ContinuousCharacters

@[default_target]
lean_lib ContinuousMoment

@[default_target]
lean_lib ReplicaLaw

@[default_target]
lean_lib ReplicaPush

@[default_target]
lean_lib ReplicaSymmetry

@[default_target]
lean_lib ReplicaFlat

@[default_target]
lean_lib ReplicaOrder

@[default_target]
lean_lib ReplicaFeasible

@[default_target]
lean_lib ReplicaMinimum

@[default_target]
lean_lib ReplicaStart

@[default_target]
lean_lib ExchangeMoment

@[default_target]
lean_lib ReplicaContrast

@[default_target]
lean_lib ReplicaHalves

@[default_target]
lean_lib HalfTilt

@[default_target]
lean_lib SplitCondition

@[default_target]
lean_lib SplitSurprise

@[default_target]
lean_lib ConditionalGaussian

@[default_target]
lean_lib ScaledCovariance

@[default_target]
lean_lib FullBisection

@[default_target]
lean_lib StepEntropy

@[default_target]
lean_lib StepSystem

@[default_target]
lean_lib StepCharge

@[default_target]
lean_lib StepRecursion

@[default_target]
lean_lib ForkTree

@[default_target]
lean_lib ForkMasks

@[default_target]
lean_lib ForkMerge

@[default_target]
lean_lib ForkPolynomial

@[default_target]
lean_lib ForkStability

@[default_target]
lean_lib ForkObservations

@[default_target]
lean_lib ForkEntropy

@[default_target]
lean_lib ForkCapacity

@[default_target]
lean_lib ForkQuotas

@[default_target]
lean_lib ForkTilts

@[default_target]
lean_lib LabelCapacity

@[default_target]
lean_lib DegreeFactor

@[default_target]
lean_lib SharpScalar

@[default_target]
lean_lib SharpCoefficient

@[default_target]
lean_lib ForkDual

@[default_target]
lean_lib ForkMeans

@[default_target]
lean_lib ForkPairs

@[default_target]
lean_lib ForkMarginals

@[default_target]
lean_lib ForkOutput

@[default_target]
lean_lib ForkSystem

@[default_target]
lean_lib HierarchyTransfer

@[default_target]
lean_lib HierarchyOrder

@[default_target]
lean_lib HierarchyLaw

@[default_target]
lean_lib GroupTree

@[default_target]
lean_lib SelectedRows

@[default_target]
lean_lib SelectedMargins

@[default_target]
lean_lib SelectedBoxes

@[default_target]
lean_lib SelectedTransport

@[default_target]
lean_lib TreeTables

@[default_target]
lean_lib TreeCounts

@[default_target]
lean_lib TreeScenarios

@[default_target]
lean_lib LaminarCuts

@[default_target]
lean_lib LaminarModel

@[default_target]
lean_lib LaminarMeans

@[default_target]
lean_lib LaminarEdges

@[default_target]
lean_lib LaminarEntropy

@[default_target]
lean_lib NetworkPaths

@[default_target]
lean_lib NetworkCuts

@[default_target]
lean_lib NetworkWords

@[default_target]
lean_lib NetworkTotals

@[default_target]
lean_lib NetworkModel

@[default_target]
lean_lib NetworkFlows

@[default_target]
lean_lib MovingBlocks

@[default_target]
lean_lib MovingMatrix

@[default_target]
lean_lib MovingModel

@[default_target]
lean_lib MovingFiber

@[default_target]
lean_lib MovingWeights

@[default_target]
lean_lib MovingTransfer

@[default_target]
lean_lib TablePivot

@[default_target]
lean_lib TableModel

@[default_target]
lean_lib ThinModel

@[default_target]
lean_lib MovingTableBound

@[default_target]
lean_lib MovingProjection

@[default_target]
lean_lib MovingApplications

-- Additional formulations used in the article and the proof in §5.
@[default_target]
lean_lib ExpandedLocal

@[default_target]
lean_lib LogConcaveTails

@[default_target]
lean_lib Rectangular

@[default_target]
lean_lib Question

@[default_target]
lean_lib PublicForm
