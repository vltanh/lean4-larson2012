module

public meta import Lean.Elab.Command
public meta import Lean.DocString
import all Larson2012.Basic.ChangModel.Basic
import all Larson2012.Basic.ChangModel.Comparison
import all Larson2012.Basic.ChangModel.Definability
import all Larson2012.Basic.ChangModel.Defs
import all Larson2012.Basic.ChangModel.Uniform
import all Larson2012.Basic.Forcing.BooleanAlgebras
import all Larson2012.Basic.Forcing.CollapseFilters
import all Larson2012.Basic.Forcing.Defs
import all Larson2012.Basic.Forcing.DenseEmbeddings
import all Larson2012.Basic.Forcing.Equivalence
import all Larson2012.Basic.Forcing.Existence
import all Larson2012.Basic.Forcing.Isomorphisms
import all Larson2012.Basic.Forcing.MaximalPrinciple
import all Larson2012.Basic.Forcing.UniformEvaluation
import all Larson2012.Basic.HomogeneousSets.Bridges
import all Larson2012.Basic.HomogeneousSets.Defs
import all Larson2012.Basic.HomogeneousSets.IntermediateExtensions
import all Larson2012.Basic.SetTheory.Beth
import all Larson2012.Basic.SetTheory.Bijections
import all Larson2012.Basic.SetTheory.BoundedByHF
import all Larson2012.Basic.SetTheory.BoundedDigits
import all Larson2012.Basic.SetTheory.BoundedSequences
import all Larson2012.Basic.SetTheory.CardinalArithmetic
import all Larson2012.Basic.SetTheory.CodeDerivations
import all Larson2012.Basic.SetTheory.CodeOperations
import all Larson2012.Basic.SetTheory.CollapseMaps
import all Larson2012.Basic.SetTheory.ConstructibleCollapse
import all Larson2012.Basic.SetTheory.ConstructibleFragment
import all Larson2012.Basic.SetTheory.CorrespondenceClosure
import all Larson2012.Basic.SetTheory.CountableSubmodel
import all Larson2012.Basic.SetTheory.CountablyClosed
import all Larson2012.Basic.SetTheory.Counting
import all Larson2012.Basic.SetTheory.CountingField
import all Larson2012.Basic.SetTheory.CoveredCollapse
import all Larson2012.Basic.SetTheory.DefinableCollapse
import all Larson2012.Basic.SetTheory.DefinableFunctions
import all Larson2012.Basic.SetTheory.DefinableHulls
import all Larson2012.Basic.SetTheory.DefinableIn
import all Larson2012.Basic.SetTheory.DefinableInAttr
import all Larson2012.Basic.SetTheory.DependentChoice
import all Larson2012.Basic.SetTheory.ElementaryCorrespondence
import all Larson2012.Basic.SetTheory.ElementaryLimits
import all Larson2012.Basic.SetTheory.ElementaryModels
import all Larson2012.Basic.SetTheory.ElementarySubmodelDefs
import all Larson2012.Basic.SetTheory.ElementarySubmodels
import all Larson2012.Basic.SetTheory.ExtensionalCollapse
import all Larson2012.Basic.SetTheory.FinSeqRecursion
import all Larson2012.Basic.SetTheory.FiniteSequences
import all Larson2012.Basic.SetTheory.FiniteSizes
import all Larson2012.Basic.SetTheory.InaccessibleLevels
import all Larson2012.Basic.SetTheory.InjectiveChoice
import all Larson2012.Basic.SetTheory.InternalIterations
import all Larson2012.Basic.SetTheory.Levels
import all Larson2012.Basic.SetTheory.LevyExtension
import all Larson2012.Basic.SetTheory.Measurable
import all Larson2012.Basic.SetTheory.NormalUltrapower
import all Larson2012.Basic.SetTheory.OrdinalTrees
import all Larson2012.Basic.SetTheory.PairedSequences
import all Larson2012.Basic.SetTheory.RealSegments
import all Larson2012.Basic.SetTheory.RegularityProperties
import all Larson2012.Basic.SetTheory.RestrictedEmbeddings
import all Larson2012.Basic.SetTheory.SeqClosure
import all Larson2012.Basic.SetTheory.SeqHull
import all Larson2012.Basic.SetTheory.SigmaOneReflection
import all Larson2012.Basic.SetTheory.SkolemClosure
import all Larson2012.Basic.SetTheory.SkolemFunctions
import all Larson2012.Basic.SetTheory.StationaryOrdinals
import all Larson2012.Basic.SetTheory.Structures
import all Larson2012.Basic.SetTheory.SubmodelCollapse
import all Larson2012.Basic.SetTheory.TermModels
import all Larson2012.Basic.StationarySets.ClosedSequences
import all Larson2012.Basic.StationarySets.Clubs
import all Larson2012.Basic.StationarySets.Defs
import all Larson2012.Basic.StationarySets.ElementaryTraces
import all Larson2012.Basic.StationarySets.StationarySets
import all Larson2012.Basic.StationaryTower.Conditions
import all Larson2012.Basic.StationaryTower.Defs
import all Larson2012.Basic.StationaryTower.Generics
import all Larson2012.Basic.StationaryTower.Ultrapower
import all Larson2012.ChangModel.Absoluteness
import all Larson2012.ChangModel.DirectLimit
import all Larson2012.ChangModel.ForcedComparison
import all Larson2012.ChangModel.LimitReals
import all Larson2012.ChangModel.McAloon
import all Larson2012.ChangModel.ProductForcing
import all Larson2012.ChangModel.SmallForcing
import all Larson2012.ChangModel.SymmetricReals
import all Larson2012.ChangModel.TowerChain
import all Larson2012.ChangModel.TowerExtension
import all Larson2012.CompletelyJonsson.Antichains
import all Larson2012.CompletelyJonsson.Basic
import all Larson2012.CompletelyJonsson.CollapsedSubmodels
import all Larson2012.CompletelyJonsson.ConditionSplitting
import all Larson2012.CompletelyJonsson.EmbeddingBound
import all Larson2012.CompletelyJonsson.LocalFormula
import all Larson2012.CompletelyJonsson.MeasurableHulls
import all Larson2012.CompletelyJonsson.SmallExtensions
import all Larson2012.CompletelyJonsson.SmallTraces
import all Larson2012.CompletelyJonsson.WoodinLimit
import all Larson2012.Defs
import all Larson2012.External.FengMagidorWoodin.PropertyOfBaire
import all Larson2012.External.ForemanMagidor.MutualStationarity
import all Larson2012.External.Martin.CoanalyticSets
import all Larson2012.External.Martin.HomogeneousGames
import all Larson2012.External.Martin.IteratedMeasures
import all Larson2012.External.MartinSolovay.WeaklyHomogeneous
import all Larson2012.External.MartinSteel.Complements
import all Larson2012.External.Presat.EndExtension
import all Larson2012.External.Presat.IteratedHull
import all Larson2012.External.Presat.Iteration
import all Larson2012.External.Presat.NormalMeasure
import all Larson2012.External.Solovay.Baire
import all Larson2012.External.Solovay.BinaryTrees
import all Larson2012.External.Solovay.Decision
import all Larson2012.External.Solovay.Definition
import all Larson2012.External.Solovay.DenseSets
import all Larson2012.External.Solovay.LevelMeasure
import all Larson2012.External.Solovay.Measure
import all Larson2012.External.Solovay.MeasureTrees
import all Larson2012.External.Solovay.OuterMeasure
import all Larson2012.External.Solovay.PerfectSet
import all Larson2012.External.Solovay.PerfectTree
import all Larson2012.External.Solovay.RandomForcing
import all Larson2012.External.Solovay.TreeExhaustion
import all Larson2012.External.Woodin.CountableSystem
import all Larson2012.External.Woodin.CountableTower
import all Larson2012.External.Woodin.TreeProduction
import all Larson2012.External.Woodin.WeaklyHomogeneous
import all Larson2012.Factoring.Factoring
import all Larson2012.Factoring.GeneratedSubmodels
import all Larson2012.Factoring.Restriction
import all Larson2012.Factoring.SelfGeneric
import all Larson2012.ForcingApplications.Examples
import all Larson2012.ForcingApplications.Factors
import all Larson2012.ForcingApplications.IterationExtensions
import all Larson2012.ForcingApplications.LiftedGenerics
import all Larson2012.ForcingApplications.NamedSubmodels
import all Larson2012.ForcingApplications.QuotientNames
import all Larson2012.ForcingApplications.TowerFilters
import all Larson2012.HomogeneousSets.ComplementingTrees
import all Larson2012.HomogeneousSets.ContinuousPreimages
import all Larson2012.HomogeneousSets.Determinacy
import all Larson2012.HomogeneousSets.FlipSets
import all Larson2012.HomogeneousSets.IntermediateModels
import all Larson2012.HomogeneousSets.IntermediateTruth
import all Larson2012.HomogeneousSets.TowerUltrapower
import all Larson2012.HomogeneousSets.Towers
import all Larson2012.HomogeneousSets.TreeProduction
import all Larson2012.HomogeneousSets.UniversallyBaire
import all Larson2012.MainResults
import all Larson2012.Sharps.Absoluteness
import all Larson2012.Sharps.BaseChange
import all Larson2012.Sharps.Basic
import all Larson2012.Sharps.ChainExtensions
import all Larson2012.Sharps.ChainForcing
import all Larson2012.Sharps.ChangModel
import all Larson2012.Sharps.ChangSharp
import all Larson2012.Sharps.CodedTheories
import all Larson2012.Sharps.CommonInaccessibles
import all Larson2012.Sharps.ConditionsFormula
import all Larson2012.Sharps.ConditionsOfModel
import all Larson2012.Sharps.ConditionsOfSharp
import all Larson2012.Sharps.CriticalPoint
import all Larson2012.Sharps.Definability
import all Larson2012.Sharps.Defs
import all Larson2012.Sharps.DerivedModel
import all Larson2012.Sharps.DerivedTrees
import all Larson2012.Sharps.Determinacy
import all Larson2012.Sharps.FiniteParameters
import all Larson2012.Sharps.FiniteStretching
import all Larson2012.Sharps.ForcedSharp
import all Larson2012.Sharps.Frames
import all Larson2012.Sharps.GroundSymmetric
import all Larson2012.Sharps.Height
import all Larson2012.Sharps.HomogeneousSets
import all Larson2012.Sharps.HullCollapse
import all Larson2012.Sharps.HullPairLevels
import all Larson2012.Sharps.Hulls.Absoluteness
import all Larson2012.Sharps.Hulls.CollapsedSharps
import all Larson2012.Sharps.Hulls.CorrespondingIndiscernibles
import all Larson2012.Sharps.Hulls.GenericIndiscernibles
import all Larson2012.Sharps.Hulls.GenericSharps
import all Larson2012.Sharps.Hulls.MappedSharps
import all Larson2012.Sharps.Hulls.Reflection
import all Larson2012.Sharps.Hulls.SharpsInExtensions
import all Larson2012.Sharps.Hulls.StretchedModels
import all Larson2012.Sharps.Hulls.SymmetricSharps
import all Larson2012.Sharps.InaccessibleIndiscernibles
import all Larson2012.Sharps.IncreasingSequences
import all Larson2012.Sharps.Indiscernibles
import all Larson2012.Sharps.InnerModels
import all Larson2012.Sharps.IntermediateSharps
import all Larson2012.Sharps.JonssonIndiscernibles
import all Larson2012.Sharps.LimitCollapse
import all Larson2012.Sharps.LimitComparison
import all Larson2012.Sharps.LimitLevels
import all Larson2012.Sharps.LimitModel
import all Larson2012.Sharps.LimitSharp
import all Larson2012.Sharps.MeasureIndiscernibles
import all Larson2012.Sharps.MembershipSentences
import all Larson2012.Sharps.ModelAxioms
import all Larson2012.Sharps.ModelIndiscernibles
import all Larson2012.Sharps.ModelOfConditions
import all Larson2012.Sharps.ProductChain
import all Larson2012.Sharps.RelativeDeterminacy
import all Larson2012.Sharps.RemarkableIndiscernibles
import all Larson2012.Sharps.RemarkableModels
import all Larson2012.Sharps.SetsOfReals
import all Larson2012.Sharps.SharpOfConditions
import all Larson2012.Sharps.SharpTransfer
import all Larson2012.Sharps.SmallForcingWoodin
import all Larson2012.Sharps.Stretching
import all Larson2012.Sharps.SymmetricReals
import all Larson2012.Sharps.SymmetricReflection
import all Larson2012.Sharps.SymmetricTransfer
import all Larson2012.Sharps.TermMembership
import all Larson2012.Sharps.TermModelRelations
import all Larson2012.Sharps.TermRelations
import all Larson2012.Sharps.TheoryConditions
import all Larson2012.Sharps.TheoryOfReals
import all Larson2012.Sharps.WoodinSequences
import all Larson2012.Solution
import all Larson2012.StationaryTower.CardinalConditions
import all Larson2012.StationaryTower.ConstructibleUltrapower
import all Larson2012.StationaryTower.CriticalPointLemmas
import all Larson2012.StationaryTower.CriticalPoints
import all Larson2012.StationaryTower.DominatingFunction
import all Larson2012.StationaryTower.GenericEmbedding
import all Larson2012.StationaryTower.GenericFunctions
import all Larson2012.StationaryTower.GenericUltrapower
import all Larson2012.StationaryTower.NotGeneric
import all Larson2012.StationaryTower.StationarySets
import all Larson2012.StationaryTower.WellfoundedPart
import all Larson2012.Wellfoundedness.CapturingChains
import all Larson2012.Wellfoundedness.CapturingEmbeddings
import all Larson2012.Wellfoundedness.ClosedSequences
import all Larson2012.Wellfoundedness.Closure
import all Larson2012.Wellfoundedness.CollapseClosure
import all Larson2012.Wellfoundedness.CollapseMap
import all Larson2012.Wellfoundedness.CollapsedLevels
import all Larson2012.Wellfoundedness.CollapsedUltrapower
import all Larson2012.Wellfoundedness.DecidingAntichains
import all Larson2012.Wellfoundedness.ExistsCollapse
import all Larson2012.Wellfoundedness.FullTower
import all Larson2012.Wellfoundedness.SemiProper
import all Larson2012.Wellfoundedness.SemiProperLevels
import all Larson2012.Wellfoundedness.SizeTowerCollapse
import all Larson2012.Wellfoundedness.StronglyCompactSemiProper
import all Larson2012.Wellfoundedness.SupercompactMeasures
import all Larson2012.Wellfoundedness.SupercompactSemiProper
import all Larson2012.Wellfoundedness.SupremaAntichain
import all Larson2012.Wellfoundedness.SupremaConditions
import all SetModel.Determinacy.AdmissibleNorm
import all SetModel.Determinacy.AxiomOfDeterminacy
import all SetModel.Determinacy.BranchContradiction
import all SetModel.Determinacy.BranchStages
import all SetModel.Determinacy.CodedModels
import all SetModel.Determinacy.CodingComplexity
import all SetModel.Determinacy.CodingLemma
import all SetModel.Determinacy.CodingStep
import all SetModel.Determinacy.CofinalEmbeddings
import all SetModel.Determinacy.ConeMeasure
import all SetModel.Determinacy.Cones
import all SetModel.Determinacy.Construction
import all SetModel.Determinacy.ContinuouslyIllfounded
import all SetModel.Determinacy.CopyMaps
import all SetModel.Determinacy.DefinableWitness
import all SetModel.Determinacy.DependentChoice
import all SetModel.Determinacy.Elastic
import all SetModel.Determinacy.ElementaryHulls
import all SetModel.Determinacy.ExistsPartitionCardinals
import all SetModel.Determinacy.ExtenderUltrapower
import all SetModel.Determinacy.Extenders
import all SetModel.Determinacy.FlipSets
import all SetModel.Determinacy.Games
import all SetModel.Determinacy.Heights
import all SetModel.Determinacy.HomogeneousUB
import all SetModel.Determinacy.HullsInV
import all SetModel.Determinacy.ImagesOfReals
import all SetModel.Determinacy.InductiveSets
import all SetModel.Determinacy.Interleaving
import all SetModel.Determinacy.Iterations
import all SetModel.Determinacy.KunenMeasures
import all SetModel.Determinacy.Ladders
import all SetModel.Determinacy.LevelUltrapowers
import all SetModel.Determinacy.LevelWitness
import all SetModel.Determinacy.Lipschitz
import all SetModel.Determinacy.MartinSteel
import all SetModel.Determinacy.MartinSteelInV
import all SetModel.Determinacy.MeasureChoice
import all SetModel.Determinacy.MeasureCoding
import all SetModel.Determinacy.ModelEmbeddings
import all SetModel.Determinacy.Models
import all SetModel.Determinacy.NormedTrees
import all SetModel.Determinacy.NotExists
import all SetModel.Determinacy.PartitionCardinals
import all SetModel.Determinacy.PartitionMeasures
import all SetModel.Determinacy.RealCodes
import all SetModel.Determinacy.RealFormulas
import all SetModel.Determinacy.RealizedCopies
import all SetModel.Determinacy.RepresentedOrdinals
import all SetModel.Determinacy.Rounds
import all SetModel.Determinacy.ScaleUniformization
import all SetModel.Determinacy.SeedMeasures
import all SetModel.Determinacy.SequenceRecursion
import all SetModel.Determinacy.Stretching
import all SetModel.Determinacy.SystemOperations
import all SetModel.Determinacy.Systems
import all SetModel.Determinacy.TallLevels
import all SetModel.Determinacy.Theta
import all SetModel.Determinacy.Types
import all SetModel.Determinacy.UltrapowerLos
import all SetModel.Determinacy.UltrapowerModel
import all SetModel.Determinacy.Wadge
import all SetModel.Determinacy.WadgeDeterminacy
import all SetModel.Determinacy.WadgeOrder
import all SetModel.Determinacy.WeakHomogeneity
import all SetModel.Embeddings.ClassEmbeddings
import all SetModel.Embeddings.Cofinality
import all SetModel.Embeddings.CompleteUltrapower
import all SetModel.Embeddings.ElementaryMaps
import all SetModel.Embeddings.InnerModels
import all SetModel.Embeddings.Jonsson
import all SetModel.Embeddings.KunenInconsistency
import all SetModel.Embeddings.PredicateSatisfaction
import all SetModel.Embeddings.Relativization
import all SetModel.Embeddings.SetEmbeddings
import all SetModel.Embeddings.SingularCardinals
import all SetModel.Embeddings.Splitting
import all SetModel.Embeddings.StationarySets
import all SetModel.Embeddings.StronglyCompact
import all SetModel.Embeddings.Transfer
import all SetModel.Forcing.Absorption
import all SetModel.Forcing.BethFixed
import all SetModel.Forcing.BoxExtension
import all SetModel.Forcing.Closed
import all SetModel.Forcing.Descent
import all SetModel.Forcing.Distributive
import all SetModel.Forcing.Evaluate
import all SetModel.Forcing.Extension
import all SetModel.Forcing.ExtensionAxioms
import all SetModel.Forcing.ExtensionZFC
import all SetModel.Forcing.Filter
import all SetModel.Forcing.GenericExtension
import all SetModel.Forcing.Iteration
import all SetModel.Forcing.LevyCollapse
import all SetModel.Forcing.NameRank
import all SetModel.Forcing.Names
import all SetModel.Forcing.Ordinals
import all SetModel.Forcing.Prikry
import all SetModel.Forcing.Quotient
import all SetModel.Forcing.Relation
import all SetModel.Forcing.SetExtension
import all SetModel.Forcing.SmallExtensions
import all SetModel.Forcing.SmallForcing
import all SetModel.Forcing.SymmetricChain
import all SetModel.Forcing.SymmetricCollapse
import all SetModel.Forcing.Transfer
import all SetModel.Forcing.UniformRelation
import all SetModel.HODWoodin.BoundedWoodin
import all SetModel.HODWoodin.ConeDeterminacy
import all SetModel.HODWoodin.ConeDichotomy
import all SetModel.HODWoodin.ConeExtender
import all SetModel.HODWoodin.ConeInaccessible
import all SetModel.HODWoodin.ConeWoodin
import all SetModel.HODWoodin.DegreeModels
import all SetModel.HODWoodin.DegreePrikry
import all SetModel.HODWoodin.GenericPreservation
import all SetModel.HODWoodin.LargeSets
import all SetModel.HODWoodin.LevelFacts
import all SetModel.HODWoodin.ReflectionCodes
import all SetModel.HODWoodin.ReflectionFunction
import all SetModel.HODWoodin.StrongNormality
import all SetModel.HODWoodin.StrongNormalityCore
import all SetModel.HODWoodin.SymmetricReals
import all SetModel.HODWoodin.Vopenka
import all SetModel.HODWoodin.WoodinModel
import all SetModel.OrdinalDefinability.BasisDefs
import all SetModel.OrdinalDefinability.BasisUB
import all SetModel.OrdinalDefinability.Defs
import all SetModel.OrdinalDefinability.HOD
import all SetModel.OrdinalDefinability.HODL
import all SetModel.OrdinalDefinability.Hulls
import all SetModel.OrdinalDefinability.InL
import all SetModel.OrdinalDefinability.MeasuresAboveTheta
import all SetModel.OrdinalDefinability.NoMeasure
import all SetModel.Reflection.CompareTrees
import all SetModel.Reflection.ConeBranches
import all SetModel.Reflection.ConeUltrapower
import all SetModel.Reflection.GenericBranches
import all SetModel.Reflection.HullLevel
import all SetModel.Reflection.HullStatement
import all SetModel.Reflection.LevelReduction
import all SetModel.Reflection.Main
import all SetModel.Reflection.PointedCodes
import all SetModel.Reflection.PointedReal
import all SetModel.Reflection.PrikryTrees
import all SetModel.Reflection.SectionTrees
import all SetModel.Reflection.Setting
import all SetModel.Reflection.StationaryMissedSets
import all SetModel.Reflection.SymmetricExtension
import all SetModel.Reflection.SymmetricLevel
import all SetModel.Reflection.UltrapowerTreeAbsoluteness
import all SetModel.Reflection.WoodinModelTrees
import all SetModel.SetTheory.Axioms
import all SetModel.SetTheory.BethFixed
import all SetModel.SetTheory.Bijections
import all SetModel.SetTheory.BrouwerKleene
import all SetModel.SetTheory.Cardinals
import all SetModel.SetTheory.Choice
import all SetModel.SetTheory.ClassReflection
import all SetModel.SetTheory.ClassStructure
import all SetModel.SetTheory.Closure
import all SetModel.SetTheory.Club
import all SetModel.SetTheory.Collapse
import all SetModel.SetTheory.Constructible
import all SetModel.SetTheory.ConstructibleChoice
import all SetModel.SetTheory.ConstructibleCodes
import all SetModel.SetTheory.ConstructibleModel
import all SetModel.SetTheory.Definability
import all SetModel.SetTheory.DefnAttr
import all SetModel.SetTheory.Delta0
import all SetModel.SetTheory.Delta0Embeddings
import all SetModel.SetTheory.DerivedMeasures
import all SetModel.SetTheory.Elementary
import all SetModel.SetTheory.EndEmbedding
import all SetModel.SetTheory.EndEmbeddingFactor
import all SetModel.SetTheory.FinSeqOrder
import all SetModel.SetTheory.Hessenberg
import all SetModel.SetTheory.InnerMeasures
import all SetModel.SetTheory.LargeCardinals
import all SetModel.SetTheory.LeastLevel
import all SetModel.SetTheory.Levy
import all SetModel.SetTheory.LevyAbsoluteness
import all SetModel.SetTheory.LevyLevels
import all SetModel.SetTheory.Lift
import all SetModel.SetTheory.Magidor
import all SetModel.SetTheory.Measures
import all SetModel.SetTheory.ModelsOfZFC
import all SetModel.SetTheory.ModerateMeasures
import all SetModel.SetTheory.Mostowski
import all SetModel.SetTheory.Naturals
import all SetModel.SetTheory.OrderType
import all SetModel.SetTheory.Ordinals
import all SetModel.SetTheory.RankAlgebra
import all SetModel.SetTheory.Recursion
import all SetModel.SetTheory.ReflectingExtension
import all SetModel.SetTheory.Reflection
import all SetModel.SetTheory.Satisfaction
import all SetModel.SetTheory.SetModels
import all SetModel.SetTheory.Sets
import all SetModel.SetTheory.Skolem
import all SetModel.SetTheory.SmallSets
import all SetModel.SetTheory.Stationary
import all SetModel.SetTheory.Submodel
import all SetModel.SetTheory.Supercompact
import all SetModel.SetTheory.Uniform
import all SetModel.SetTheory.UniformAttr
import all SetModel.SetTheory.UniformRecursion
import all SetModel.SetTheory.UniformTerms
import all SetModel.SetTheory.WoodinEmbeddings
import all SetModel.SetTheory.WoodinLimit
import all SetModel.StationaryTower.CaptureChain
import all SetModel.StationaryTower.Defs
import all SetModel.StationaryTower.EndExtension
import all SetModel.StationaryTower.ExistsCollapse
import all SetModel.StationaryTower.GenericUltrapower
import all SetModel.StationaryTower.HullOrdinals
import all SetModel.StationaryTower.HullPair
import all SetModel.StationaryTower.ImageOfTrees
import all SetModel.StationaryTower.InternalCollapse
import all SetModel.StationaryTower.MeasureTransfer
import all SetModel.StationaryTower.Normality
import all SetModel.StationaryTower.OmegaClosed
import all SetModel.StationaryTower.Ordinals
import all SetModel.StationaryTower.SmallTowers
import all SetModel.StationaryTower.SymmetricExtension
import all SetModel.StationaryTower.Transfer
import all SetModel.StationaryTower.WellFounded
import all SetModel.StationaryTower.WoodinCapturing
import all SetModel.Suslin.BoundingLemma
import all SetModel.Suslin.Captured
import all SetModel.Suslin.ClassRelations
import all SetModel.Suslin.CodeClasses
import all SetModel.Suslin.CodeParts
import all SetModel.Suslin.CodedRelations
import all SetModel.Suslin.CodesOfTypes
import all SetModel.Suslin.ConeGame
import all SetModel.Suslin.CriticalCodes
import all SetModel.Suslin.EvaluatedCodes
import all SetModel.Suslin.GoodClasses
import all SetModel.Suslin.GoodTree
import all SetModel.Suslin.GoodTreeDefs
import all SetModel.Suslin.InfinitaryCodes
import all SetModel.Suslin.LargerModel
import all SetModel.Suslin.LargestSuslin
import all SetModel.Suslin.LocalConditions
import all SetModel.Suslin.NoDivergence
import all SetModel.Suslin.NotCoSuslin
import all SetModel.Suslin.OrdinalDeterminacy
import all SetModel.Suslin.PointedFunctions
import all SetModel.Suslin.PointedTrees
import all SetModel.Suslin.SecondPeriodicity
import all SetModel.Suslin.SmallTrees
import all SetModel.Suslin.StrongCodes
import all SetModel.Suslin.SuslinCoreDefs
import all SetModel.Suslin.SuslinDescent
import all SetModel.Suslin.SuslinOfCodes
import all SetModel.Suslin.SuslinStructure
import all SetModel.Suslin.SuslinTopDefs
import all SetModel.Suslin.SuslinTrees
import all SetModel.Suslin.SuslinTypes
import all SetModel.Suslin.TraceList
import all SetModel.Suslin.TraceRelations
import all SetModel.Suslin.TreeScale
import all SetModel.Suslin.TreeSections
import all SetModel.Suslin.TreeTypes
import all SetModel.Suslin.TypeClassBound
import all SetModel.Suslin.TypeCodeLength
import all SetModel.Suslin.TypeSemiscale
import all SetModel.Suslin.WellorderedUnions
import all SetModel.Ultrapower.Los
import all SetModel.UniversallyBaire.Absoluteness
import all SetModel.UniversallyBaire.Agreement
import all SetModel.UniversallyBaire.BelowLimit
import all SetModel.UniversallyBaire.BranchMeasures
import all SetModel.UniversallyBaire.ClosedForcing
import all SetModel.UniversallyBaire.Closure
import all SetModel.UniversallyBaire.CollapseReduction
import all SetModel.UniversallyBaire.CountableSystem
import all SetModel.UniversallyBaire.Defs
import all SetModel.UniversallyBaire.ExistsTrees
import all SetModel.UniversallyBaire.Flip
import all SetModel.UniversallyBaire.FlipOfChoice
import all SetModel.UniversallyBaire.GenericPoints
import all SetModel.UniversallyBaire.HomogeneousRanks
import all SetModel.UniversallyBaire.HomogeneousTrees
import all SetModel.UniversallyBaire.InitialTrees
import all SetModel.UniversallyBaire.MartinSolovay
import all SetModel.UniversallyBaire.MeasureSystem
import all SetModel.UniversallyBaire.MissedNames
import all SetModel.UniversallyBaire.MissedSets
import all SetModel.UniversallyBaire.OfTrees
import all SetModel.UniversallyBaire.Pi2
import all SetModel.UniversallyBaire.Preservation
import all SetModel.UniversallyBaire.RealQuantifiers
import all SetModel.UniversallyBaire.Semiscales
import all SetModel.UniversallyBaire.SmallExtensionMeasures
import all SetModel.UniversallyBaire.SuslinSets
import all SetModel.UniversallyBaire.SystemTrees
import all SetModel.UniversallyBaire.Threads
import all SetModel.UniversallyBaire.TreeAbsoluteness
import all SetModel.UniversallyBaire.Trees

/-!
# Axiom and dependency audit

Run with `lake env lean scripts/Audit.lean` after `lake build`.

For every numbered result of the paper, this prints the axioms it depends on and the results from
prior work (`External/`) that it uses, whether proved there or, in a conditional formalization,
assumed as hypotheses of its statement. It then checks every declaration of the library and the
theorems that Palomar's comparator checks. The run fails if any of them depends on an axiom other
than Lean's standard `propext`, `Classical.choice` and `Quot.sound` (a `sorry` shows up as the
axiom `sorryAx`). Its table of results is the source of the report's dependency table.

It also writes the *route* of every numbered result to `.lake/route_deps.tsv`: the other
numbered results that its proof uses, found by following the proof through the library's helper
lemmas and stopping at numbered results, together with the TeX label that the result's docstring
names in backticks, or that `packageLabels` gives. `scripts/route_check.py` compares these routes
with the results that the paper's proofs cite.

The library's modules are imported with `import all`, which makes the proofs of their theorems
available: the module system does not export them otherwise. The traversal tests membership in a
precomputed set of the library's constants; looking up each constant's module instead
(`Environment.getModuleIdxFor?`) makes the interpreted script take minutes.

Keep one `import all` line per module of the library and of the package `SetModel`
(`scripts/gen_imports.sh --solution` prints them): a module that is missing is still imported
through the others, but without its proofs, and the audit then misses the axioms and the routes
inside them. The CI checks the list.
-/

open Lean Elab Command

namespace Audit

/-- The results from prior work that `External/` proves, with a short label. The traversal stops at
them. -/
meta def externalResults : List (String × Name) :=
  [("The property of Baire from complementing trees", ``Larson2012.exists_witBP_of_complProj),
   ("Removal of losing positions", ``Larson2012.exists_removal),
   ("Fixing one supremum", ``Larson2012.exists_commit),
   ("Mutual stationarity", ``Larson2012.exists_closedSeq_mutuallyStat),
   ("Martin's theorem on coanalytic sets", ``Larson2012.isHomSuslin_of_isCoanalytic),
   ("Martin's theorem on homogeneously Suslin sets", ``Larson2012.IsHomSuslin.isDet),
   ("Restrictions of generic functions", ``Larson2012.Gen.rst),
   ("Every selector has a generic function", ``Larson2012.exists_gen),
   ("The iterated measure is a `κ`-complete ultrafilter", ``Larson2012.isComplUF_itMeas),
   ("Threads", ``Larson2012.exists_thread_itMeas),
   ("The second tree in a small extension", ``Larson2012.IsWTree.mem_proj_sndTree),
   ("Weakly homogeneous trees and small forcing", ``Larson2012.IsWTree.isCompl),
   ("Martin and Solovay", ``Larson2012.IsWHomSuslin.isCompl),
   ("The nodes of a real in `A` contain a branch", ``Larson2012.not_decreasing_of_measures),
   ("The complement of a set with such measures is homogeneously Suslin", ``Larson2012.exists_homSys_compl_of_measures),
   ("The measures of a weakly homogeneously Suslin set", ``Larson2012.IsWHomSuslin.exists_measures),
   ("The theorem of Martin and Steel", ``Larson2012.IsWHomSuslin.isHomSuslinLt_compl),
   ("The end-extension property", ``Larson2012.IsSeed.endExt),
   ("Theorem 1.20", ``Larson2012.presat_theorem1_20),
   ("End-extensions of a prescribed size", ``Larson2012.IsExtendable.exists_endExt_size),
   ("End-extensions of a prescribed order type", ``Larson2012.IsExtendable.exists_endExt_ot),
   ("End-extensions with the supremum in a stationary set", ``Larson2012.IsExtendable.exists_endExt_dl_mem),
   ("End-extensions of a prescribed size with the supremum in a stationary set", ``Larson2012.IsExtendable.exists_endExt_dl_mem_leC),
   ("The iterated measures decide the truth at the seeds", ``Larson2012.IsExtendable.cmp_seedSeq_mem_iff),
   ("Remark 1.21", ``Larson2012.IsExtendable.isUltEmb),
   ("The collapses of the iterated hulls are the iteration", ``Larson2012.IsExtendable.isIteration),
   ("A measurable cardinal carries a normal ultrafilter", ``Larson2012.IsMeasOn.exists_isNormalOn),
   ("Diagonal intersections", ``Larson2012.IsMeasOn.ae_diag),
   ("The property of Baire", ``Larson2012.CollapseLike.hasBP),
   ("Deciding membership", ``Larson2012.CollapseLike.exists_decision),
   ("A definition of a set of the Chang model", ``Larson2012.CollapseLike.exists_definition),
   ("The axiom of choice fails in the Chang model of a collapse extension", ``Larson2012.CollapseLike.not_isZFC_chang),
   ("Lifting", ``SetModel.IsCount.lift),
   ("Finite subadditivity", ``Larson2012.union_small),
   ("A tree is nearly a clopen set", ``Larson2012.exists_clopen_of_tree),
   ("Lebesgue measurability", ``Larson2012.CollapseLike.lebMeas),
   ("Trees of nearly the greatest measure", ``Larson2012.exists_best),
   ("Small sequences of trees", ``Larson2012.exists_inter),
   ("König's lemma", ``Larson2012.exists_branch_of_levels),
   ("The measure of `2^ω` is not at most `1/2`", ``Larson2012.exists_avoid),
   ("The complement of a tree with large levels has a small outer measure", ``Larson2012.outLe_of_full),
   ("The splitting step", ``Larson2012.exists_forcesSub_split),
   ("The perfect set property", ``Larson2012.CollapseLike.hasPSP),
   ("A perfect tree from a splitting system", ``Larson2012.exists_perfTree),
   ("Random reals", ``Larson2012.exists_random_generic),
   ("Exhaustion", ``Larson2012.exists_fins_full_of_dense),
   ("Splitting along a tree", ``Larson2012.PosTr.inter_or),
   ("Exhaustion", ``Larson2012.exists_fins_full),
   ("A countable system for a set of reals whose preimages for the names of the countable tower have the property of Baire", ``Larson2012.exists_countable_system_of_witBP),
   ("The filter of a descending sequence of the ultrapower", ``Larson2012.exists_generic_of_seq_ult),
   ("Trees for the extensions by `Col(ω, <δ)`", ``Larson2012.complProj_levyCol_of_isCompl),
   ("The trees of a property that is correct for the countable tower", ``Larson2012.exists_trees_of_correct),
   ("A weakly homogeneous system from countably many measures", ``Larson2012.isWHomSuslin_of_goodMeas),
   ("The measures of a branch", ``SetModel.StrongEmb.goodMeas_of_branch),
   ("A set with a countable system is weakly homogeneously Suslin", ``Larson2012.isWHomSuslinLt_of_witBP),
   ("Theorem of Woodin", ``Larson2012.isWHomSuslinLt_of_complProj)]

/-- The results of the paper, in the order of the paper. -/
meta def paperResults : List (String × Name) :=
  [("After Definition 1.1 (rem:club-union)", ``Larson2012.club_sUnion),
   ("After Definition 1.1 (rem:stat-union)", ``Larson2012.stat_sUnion),
   ("Remark 1.2 (rem:1.2)", ``Larson2012.remark1_2),
   ("Remark 1.2 (rem:1.2)", ``Larson2012.remark1_2_mem),
   ("Lemma 1.3(1) (lem:1.3.1)", ``Larson2012.lemma1_3_1),
   ("Lemma 1.3(2) (lem:1.3.2)", ``Larson2012.lemma1_3_2),
   ("Lemma 1.3(3) (lem:1.3.3)", ``Larson2012.lemma1_3_3),
   ("Lemma 1.3(3) (lem:1.3.3)", ``Larson2012.lemma1_3_3_false_of_finite),
   ("Lemma 1.3(4) (lem:1.3.4)", ``Larson2012.lemma1_3_4),
   ("Lemma 1.4 (lem:1.4)", ``Larson2012.lemma1_4),
   ("Definition 1.5 (def:1.5)", ``Larson2012.definition1_5_order),
   ("After Definition 1.5 (rem:1.5-glb)", ``Larson2012.definition1_5_glb),
   ("Definition 1.6 (def:1.6-ult)", ``Larson2012.definition1_6_ult),
   ("Definition 1.6 (def:1.6-ult)", ``Larson2012.definition1_6_false_literal),
   ("Remark 1.7 (rem:1.7)", ``Larson2012.remark1_7_full),
   ("Remark 1.7 (rem:1.7)", ``Larson2012.remark1_7_size),
   ("Remark 1.7 (rem:1.7)", ``Larson2012.remark1_7_functions),
   ("Remark 1.7 (rem:1.7)", ``Larson2012.remark1_7_false_of_chang),
   ("Lemma 1.8 (lem:1.8)", ``Larson2012.lemma1_8),
   ("Part of (rem:1.9)", ``Larson2012.ufAt),
   ("Part of (rem:1.9)", ``Larson2012.remark1_9_ultrafilter),
   ("Part of (rem:1.9-maps)", ``Larson2012.remark1_9_maps),
   ("Remark 1.9 (rem:1.9-limit)", ``Larson2012.remark1_9_limit),
   ("Remark 1.9 (rem:1.9-generic)", ``Larson2012.remark1_9_not_generic),
   ("Remark 1.9 (rem:1.9-generic)", ``Larson2012.remark1_9_not_generic_add_omega),
   ("Remark 1.10 (rem:1.10)", ``Larson2012.remark1_10_stat),
   ("Remark 1.10 (rem:1.10-principal)", ``Larson2012.remark1_10_principal),
   ("Lemma 1.11(1) (lem:1.11.1)", ``Larson2012.lemma1_11_1),
   ("Lemma 1.11(1) (lem:1.11.1)", ``Larson2012.lemma1_11_1_im),
   ("Proof of Lemma 1.11(2) (lem:1.11.2-collapse)", ``Larson2012.lemma1_11_2_collapse),
   ("Part of (lem:1.11.2-collapse)", ``Larson2012.wf_eq),
   ("Part of (lem:1.11.2-collapse)", ``Larson2012.col_im),
   ("Part of (lem:1.11.2-collapse)", ``Larson2012.ot_im_of_isTrans),
   ("Lemma 1.11(2) (lem:1.11.2)", ``Larson2012.lemma1_11_2),
   ("Part of (lem:1.11.2)", ``Larson2012.wfEmb),
   ("Lemma 1.11(3) (lem:1.11.3)", ``Larson2012.lemma1_11_3),
   ("Proof of Lemma 1.11(4) (lem:1.11.4-restrict)", ``Larson2012.lemma1_11_4_restrict),
   ("Part of (lem:1.11.4-restrict)", ``Larson2012.exists_j_restrict),
   ("Lemma 1.11(4) (lem:1.11.4)", ``Larson2012.lemma1_11_4),
   ("Remark 1.12 (rem:1.12)", ``Larson2012.remark1_12_wf),
   ("Remark 1.12 (rem:1.12)", ``Larson2012.remark1_12_transitive),
   ("Part of (rem:1.12)", ``Larson2012.wf_ot_eq_cl),
   ("Part of (rem:1.12)", ``Larson2012.wf_eq_cl_col),
   ("Remark 1.12 (rem:1.12-form)", ``Larson2012.remark1_12_form),
   ("Exercise 1.13 (ex:1.13)", ``Larson2012.exercise1_13_full),
   ("Exercise 1.13 (ex:1.13)", ``Larson2012.exercise1_13_false_literal),
   ("Exercise 1.13 (ex:1.13)", ``Larson2012.exercise1_13_size),
   ("Part of (ex:1.13)", ``Larson2012.j_wf_iff_onLevel),
   ("Exercise 1.13 (ex:1.13-succ)", ``Larson2012.exercise1_13_succ),
   ("Exercise 1.14 (ex:1.14-stat)", ``Larson2012.exercise1_14_stat_iff),
   ("Exercise 1.14 (ex:1.14-stat)", ``Larson2012.exercise1_14_stat_false),
   ("Exercise 1.14 (ex:1.14-club)", ``Larson2012.exercise1_14_not_club),
   ("Exercise 1.14 (ex:1.14-club)", ``Larson2012.exercise1_14_club),
   ("Exercise 1.14 (ex:1.14-size)", ``Larson2012.exercise1_14_size),
   ("Remark 1.15 (rem:1.15)", ``Larson2012.remark1_15),
   ("Remark 1.15 (rem:1.15-forces)", ``Larson2012.remark1_15_forces),
   ("Lemma 1.16 (lem:1.16)", ``Larson2012.lemma1_16_full),
   ("Lemma 1.16 (lem:1.16)", ``Larson2012.lemma1_16_size),
   ("Before Lemma 1.17 (def:beth)", ``Larson2012.beth_spec),
   ("Before Lemma 1.17 (rem:beth-card)", ``Larson2012.card_Vs_omegaAdd),
   ("Before Lemma 1.17 (rem:beth-fixed)", ``Larson2012.isBethFixed_iff),
   ("Lemma 1.17 (lem:1.17)", ``Larson2012.lemma1_17),
   ("Exercise 1.18 (ex:1.18)", ``Larson2012.exercise1_18),
   ("Exercise 1.19 (ex:1.19)", ``Larson2012.exercise1_19),
   ("Exercise 1.20 (ex:1.20)", ``Larson2012.exercise1_20),
   ("Part of (ex:1.20)", ``Larson2012.gen_countable),
   ("Exercise 1.21 (ex:1.21)", ``Larson2012.exercise1_21),
   ("Remark 1.22 (rem:1.22)", ``Larson2012.remark1_22),
   ("Extra Credit 1.23 (q:1.23)", ``Larson2012.extraCredit1_23),
   ("Remark 2.2 (rem:2.2-le)", ``Larson2012.remark2_2_le),
   ("Remark 2.2 (rem:2.2-le)", ``Larson2012.remark2_2_le_omega),
   ("Remark 2.2 (rem:2.2-le)", ``Larson2012.remark2_2_le_false_of_finite),
   ("Remark 2.2 (rem:2.2-eq)", ``Larson2012.remark2_2_eq),
   ("Remark 2.2 (rem:2.2-eq)", ``Larson2012.remark2_2_eq_false_of_finite),
   ("Remark 2.2 (rem:2.2-local)", ``Larson2012.remark2_2_local),
   ("Remark 2.2 (rem:2.2-local)", ``Larson2012.rJonsson_iff),
   ("Remark 2.2 (rem:2.2-local)", ``Larson2012.exists_jonssonFormula),
   ("Exercise 2.3 (ex:2.3)", ``Larson2012.exercise2_3),
   ("Exercise 2.3 (ex:2.3-cof)", ``Larson2012.exercise2_3_cof),
   ("Theorem 2.4 (thm:2.4)", ``Larson2012.isComplJonsson_of_isMeasurable),
   ("Theorem 2.4 (thm:2.4)", ``Larson2012.IsMeasOn.ae_isComplJonsson),
   ("Theorem 2.4 (thm:2.4)", ``Larson2012.theorem2_4),
   ("Theorem 2.5 (thm:2.5)", ``Larson2012.theorem2_5),
   ("Theorem 2.5 (thm:2.5-reg)", ``Larson2012.theorem2_5_reg),
   ("Remark 2.6 (rem:2.6)", ``Larson2012.remark2_6),
   ("Exercise 2.7 (ex:2.7)", ``Larson2012.exercise2_7),
   ("Example 2.8 (ex:2.8-stat)", ``Larson2012.example2_8_stat),
   ("Example 2.8 (ex:2.8-antichain)", ``Larson2012.example2_8_antichain),
   ("Example 2.8 (ex:2.8)", ``Larson2012.example2_8),
   ("Exercise 2.9 (ex:2.9)", ``Larson2012.exercise2_9),
   ("Exercise 2.9 (ex:2.9)", ``Larson2012.exercise2_9_false_size),
   ("Exercise 2.9 (ex:2.9)", ``Larson2012.exercise2_9_false_all),
   ("Exercise 2.9 (ex:2.9)", ``Larson2012.exercise2_9_false_literal),
   ("Exercise 2.9 (ex:2.9-size)", ``Larson2012.exercise2_9_size),
   ("Exercise 2.9 (ex:2.9-size)", ``Larson2012.exercise2_9_countable),
   ("Exercise 2.10 (ex:2.10-equiv)", ``Larson2012.exercise2_10_equiv),
   ("Exercise 2.10 (ex:2.10)", ``Larson2012.exercise2_10),
   ("Exercise 2.10 (ex:2.10-size)", ``Larson2012.exercise2_10_size),
   ("After Definition 3.1 (rem:3.1-subset)", ``Larson2012.remark3_1_subset),
   ("After Definition 3.1 (rem:3.1-size)", ``Larson2012.remark3_1_size),
   ("Exercise 3.2 (ex:3.2)", ``Larson2012.exercise3_2),
   ("Exercise 3.3 (ex:3.3)", ``Larson2012.exercise3_3),
   ("Exercise 3.3 (ex:3.3-size)", ``Larson2012.exercise3_3_size),
   ("Exercise 3.4 (ex:3.4)", ``Larson2012.exercise3_4),
   ("Exercise 3.4 (ex:3.4-size)", ``Larson2012.exercise3_4_size),
   ("Proof of Lemma 3.5 (lem:3.5-proof)", ``Larson2012.lemma3_5_values),
   ("Lemma 3.5 (lem:3.5)", ``Larson2012.exists_capturesBy_sizeLt),
   ("Lemma 3.5 (lem:3.5)", ``Larson2012.lemma3_5),
   ("Exercise 3.6 (ex:3.6)", ``Larson2012.exercise3_6),
   ("Exercise 3.7 (ex:3.7-predense)", ``Larson2012.exercise3_7_predense),
   ("Exercise 3.7 (ex:3.7-false)", ``Larson2012.exercise3_7_false),
   ("Corrected form of Exercise 3.7 (ex:3.7)", ``Larson2012.exercise3_7),
   ("Corrected form of Exercise 3.7 (ex:3.7-size)", ``Larson2012.exercise3_7_size),
   ("Lemma 3.8 (lem:3.8)", ``Larson2012.closedUnderSeq_of_semiProper),
   ("Lemma 3.8 (lem:3.8)", ``Larson2012.lemma3_8),
   ("Exercise 3.9 (ex:3.9)", ``Larson2012.exercise3_9),
   ("The embedding argument of Theorem 3.10 (thm:3.10)", ``Larson2012.exists_isMeasurable_semiProper),
   ("Theorem 3.10 (thm:3.10)", ``Larson2012.theorem3_10),
   ("Corollary 3.11 (cor:3.11)", ``Larson2012.corollary3_11),
   ("Proof of Corollary 3.11 (cor:3.11-inacc)", ``Larson2012.corollary3_11_inacc),
   ("Corrected form of Exercise 3.12 (ex:3.12)", ``Larson2012.exercise3_12),
   ("Exercise 3.12 (ex:3.12-false)", ``Larson2012.exercise3_12_false),
   ("Exercise 3.13 (ex:3.13)", ``Larson2012.exercise3_13),
   ("Exercise 3.13 (ex:3.13-closed)", ``Larson2012.exercise3_13_closed),
   ("Exercise 3.13 (ex:3.13-closed)", ``Larson2012.exercise3_13_closed_false),
   ("Exercise 3.13 (ex:3.13-antichains)", ``Larson2012.exists_sizeLt_compatSet),
   ("Exercise 3.13 (ex:3.13-antichains)", ``Larson2012.exercise3_13_antichains),
   ("Definition 3.14 (def:3.14)", ``Larson2012.definition3_14_iff),
   ("Exercise 3.15 (ex:3.15)", ``Larson2012.exercise3_15),
   ("Exercise 3.15 (ex:3.15-size)", ``Larson2012.exercise3_15_size),
   ("After Exercise 3.15 (rem:3.15)", ``Larson2012.remark3_15),
   ("Remark 4.1 (rem:4.1-embedding)", ``Larson2012.remark4_1_embedding),
   ("Remark 4.1 (rem:4.1-pairs)", ``Larson2012.remark4_1_pairs),
   ("Remark 4.1 (rem:4.1-pairs)", ``Larson2012.remark4_1_pairs_dense),
   ("Remark 4.1 (rem:4.1)", ``Larson2012.remark4_1),
   ("Remark 4.1 (rem:4.1)", ``Larson2012.exists_quo_iter),
   ("Exercise 4.2 (ex:4.2)", ``Larson2012.exercise4_2),
   ("Remark 4.3 (rem:4.3-name)", ``Larson2012.remark4_3_name),
   ("Remark 4.3 (rem:4.3-name)", ``Larson2012.remark4_3_false_of_finite),
   ("Remark 4.3 (rem:4.3)", ``Larson2012.remark4_3),
   ("Remark 4.3 (rem:4.3-tower)", ``Larson2012.remark4_3_tower),
   ("Exercise 4.4 (ex:4.4)", ``Larson2012.exercise4_4),
   ("Exercise 4.4 (ex:4.4-illfounded)", ``Larson2012.exercise4_4_illfounded),
   ("Exercise 4.4 (ex:4.4-omega1)", ``Larson2012.exercise4_4_omega1),
   ("Proof of Theorem 4.5 (thm:4.5-image)", ``Larson2012.forces_modelsTh_image),
   ("Theorem 4.5 (thm:4.5)", ``Larson2012.theorem4_5),
   ("Example 4.6 (ex:4.6)", ``Larson2012.example4_6),
   ("Example 4.6 (ex:4.6-extension)", ``Larson2012.example4_6_extension),
   ("Example 4.7 (ex:4.7-iteration)", ``Larson2012.example4_7_iteration),
   ("Part of (ex:4.7-iteration)", ``Larson2012.IsExtendable.inL_clp_hullChain),
   ("Part of (ex:4.7-iteration)", ``Larson2012.IsExtendable.isIteration),
   ("Example 4.7 (ex:4.7)", ``Larson2012.example4_7),
   ("Example 4.7 (ex:4.7-extension)", ``Larson2012.example4_7_extension),
   ("Lemma 5.1 (lem:5.1-stat)", ``Larson2012.lemma5_1_stat),
   ("Lemma 5.1 (lem:5.1)", ``Larson2012.lemma5_1),
   ("Remark 5.2 (rem:5.2)", ``Larson2012.remark5_2),
   ("Remark 5.2 (rem:5.2-size)", ``Larson2012.remark5_2_size_compatible),
   ("Remark 5.2 (rem:5.2-size)", ``Larson2012.remark5_2_size),
   ("Remark 5.2 (rem:5.2-size-false)", ``Larson2012.remark5_2_size_false),
   ("Corrected form of Exercise 5.3 (ex:5.3-countable)", ``Larson2012.exercise5_3_countable),
   ("Corrected form of Exercise 5.3 (ex:5.3)", ``Larson2012.exercise5_3),
   ("Exercise 5.3 (ex:5.3-false)", ``Larson2012.exercise5_3_false),
   ("Remark 5.4 (rem:5.4)", ``Larson2012.remark5_4),
   ("Part of (rem:5.4)", ``Larson2012.liftUlt),
   ("Part of (sec6:zf)", ``Larson2012.chang_isZF),
   ("Part of (sec6:closure)", ``Larson2012.chang_least),
   ("Part of (sec6:dc)", ``Larson2012.chang_dc),
   ("Part of (sec6:choice)", ``Larson2012.chang_not_choice),
   ("Theorem 6.1 (thm:6.1)", ``Larson2012.theorem6_1),
   ("Theorem 6.2 (thm:6.2-ult)", ``Larson2012.theorem6_2_ult),
   ("Theorem 6.2 (thm:6.2-ult)", ``Larson2012.exists_sameSeq_tower),
   ("Theorem 6.2 (thm:6.2-ext)", ``Larson2012.theorem6_2_ext),
   ("Theorem 6.2 (thm:6.2)", ``Larson2012.theorem6_2),
   ("Exercise 6.3 (ex:6.3)", ``Larson2012.exercise6_3),
   ("Exercise 6.3 (ex:6.3)", ``Larson2012.exercise6_3_false_of_atoms),
   ("Exercise 6.3 (ex:6.3)", ``Larson2012.exists_isDenseEmb_colSeq),
   ("Exercise 6.3 (ex:6.3)", ``Larson2012.mcAloon),
   ("Exercise 6.3 (ex:6.3)", ``Larson2012.mcAloon_false_of_atoms),
   ("Remark 6.4 (rem:6.4-step)", ``Larson2012.remark6_4_step),
   ("Remark 6.4 (rem:6.4-absorption)", ``Larson2012.remark6_4_absorption),
   ("Remark 6.4 (rem:6.4-absorption)", ``Larson2012.prod_levyCol_forcEquiv),
   ("Remark 6.4 (rem:6.4)", ``Larson2012.remark6_4),
   ("Remark 6.4 (rem:6.4-reals)", ``Larson2012.remark6_4_reals),
   ("Exercise 6.5 (ex:6.5)", ``Larson2012.exercise6_5),
   ("Section 7 (sec7:definable)", ``Larson2012.sec7_definable),
   ("Section 7 (sec7:od)", ``Larson2012.sec7_od),
   ("Section 7 (sec7:models)", ``Larson2012.sec7_models),
   ("Section 7 (sec7:unique-model)", ``Larson2012.sec7_model_unique),
   ("Section 7 (sec7:measure)", ``Larson2012.sec7_measure),
   ("Section 7 (sec7:jonsson)", ``Larson2012.sec7_jonsson),
   ("Section 7 (sec7:unique)", ``Larson2012.sec7_unique),
   ("Section 7 (sec7:countable)", ``Larson2012.sec7_countable),
   ("Section 7 (sec7:delta0)", ``Larson2012.sec7_delta0),
   ("Section 7 (sec7:delta0)", ``Larson2012.sec7_delta0_coded),
   ("Section 7 (sec7:height)", ``Larson2012.sec7_height),
   ("Section 7 (sec7:sets)", ``Larson2012.sec7_sets),
   ("Section 7, first paragraph (sec7:ad)", ``Larson2012.sec7_ad),
   ("Section 7 (sec7:chang)", ``Larson2012.sec7_chang),
   ("Part of (sec7:chang)", ``Larson2012.IsSharp.exists_chang),
   ("Section 7 (sec7:woodin-limit)", ``Larson2012.sec7_woodinLimit),
   ("Section 7 (sec7:condition)", ``Larson2012.sec7_condition),
   ("Section 7 (sec7:limit)", ``Larson2012.sec7_limit),
   ("Section 7 (sec7:limit-wf)", ``Larson2012.sec7_limit_wf),
   ("Section 7 (sec7:limit-wf)", ``Larson2012.sec7_limit_wf_jonsson),
   ("Section 7 (sec7:symmetric)", ``Larson2012.sec7_symmetric),
   ("Section 7 (sec7:limit-sharp)", ``Larson2012.sec7_limit_sharp),
   ("Section 7 (sec7:sharp)", ``Larson2012.sec7_sharp),
   ("After Definition 8.1 (rem:8.1-zero)", ``Larson2012.definition8_1_zero),
   ("After Definition 8.1 (rem:8.1-ultrapowers)", ``Larson2012.definition8_1_ultrapowers),
   ("Exercise 8.3 (ex:8.3)", ``Larson2012.exercise8_3),
   ("Lemma 8.4 (lem:8.4)", ``Larson2012.lemma8_4),
   ("Theorem 8.7 (thm:8.7)", ``Larson2012.theorem8_7),
   ("Theorem 8.8 (thm:8.8)", ``Larson2012.theorem8_8),
   ("Theorem 8.9 (thm:8.9)", ``Larson2012.theorem8_9),
   ("Before Theorem 8.7 (rem:8.6-projective)", ``Larson2012.remark8_6_projective),
   ("Before Theorem 8.7 (rem:8.6-limit)", ``Larson2012.remark8_6_limit),
   ("Remark 8.12 (rem:8.12)", ``Larson2012.remark8_12),
   ("Remark 8.12 (rem:8.12)", ``Larson2012.remark8_12_false_of_finite),
   ("Before Theorem 8.13 (rem:8.12-limit)", ``Larson2012.remark8_12_limit),
   ("Theorem 8.13 (thm:8.13)", ``Larson2012.theorem8_13),
   ("Theorem 8.14 (thm:8.14)", ``Larson2012.theorem8_14),
   ("Before Theorem 8.15 (rem:8.15-model)", ``Larson2012.remark8_15_model),
   ("Before Theorem 8.15 (rem:8.15-generic)", ``Larson2012.remark8_15_generic),
   ("Theorem 8.15 (thm:8.15)", ``Larson2012.theorem8_15),
   ("Section 8, last paragraphs (sec8:hypotheses)", ``Larson2012.sec8_hypotheses),
   ("Section 8, last paragraphs (sec8:sharp-ub)", ``Larson2012.sec8_sharp_ub),
   ("Section 8, last paragraphs (sec8:preimage)", ``Larson2012.sec8_preimage),
   ("Section 8, last paragraphs (sec8:sets)", ``Larson2012.sec8_sets),
   ("Section 8, last paragraph (sec8:derived)", ``Larson2012.sec8_derived)]

/-- The general lemmas of `Larson2012/Basic/` that prove numbered results of the paper, with the
labels of these results. Their docstrings name no label; the routes count a use of the lemma as a
use of the numbered result. -/
meta def packageLabels : List (Name × String) :=
  [(``Larson2012.IsStatIn.sUnion_eq, "rem:stat-union"),
    (``Larson2012.IsStatIn.proj, "lem:1.3.1"),
    (``Larson2012.IsStatIn.lift, "lem:1.3.2"),
    (``Larson2012.IsStatIn.lift_pkEq, "lem:1.3.3"),
    (``Larson2012.exists_closedSeq_lift, "lem:1.3.4"),
    (``Larson2012.Stat.fodor, "lem:1.4"),
    (``Larson2012.mem_im, "lem:1.11.1"),
    (``Larson2012.im_eq, "lem:1.11.1"),
    (``Larson2012.mem_cl_inter, "lem:1.11.1"),
    (``Larson2012.mem_gen_iff_im_mem_j, "lem:1.11.3")]

/-- The theorems that Palomar's comparator checks (`theorem_names` of
`palomar/Larson2012/comparator.json`), as the Solution restates them. -/
meta def solutionResults : List Name :=
  [``Larson2012Challenge.exists_gen, ``Larson2012Challenge.exists_genExt,
    ``Larson2012Challenge.genExt_unique, ``Larson2012Challenge.genExt_countable,
    ``Larson2012Challenge.sat_code, ``Larson2012Challenge.inL_least,
    ``Larson2012Challenge.chang_least, ``Larson2012Challenge.adjoin_least,
    ``Larson2012Challenge.countable_tower, ``Larson2012Challenge.theorem2_4,
    ``Larson2012Challenge.theorem3_10, ``Larson2012Challenge.corollary3_11,
    ``Larson2012Challenge.theorem4_5, ``Larson2012Challenge.lemma5_1,
    ``Larson2012Challenge.theorem6_2, ``Larson2012Challenge.remark6_4,
    ``Larson2012Challenge.section7_ad, ``Larson2012Challenge.theorem8_15]

/-- Lean's standard axioms. -/
meta def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Whether `m` is a module of the libraries: under the root `SetModel`, the package of set theory,
or under the root `Larson2012` (`External/`, the paper's library and the Solution), but not the
Challenge. -/
meta def isLibraryModule (m : Name) : Bool :=
  (`SetModel).isPrefixOf m || (`Larson2012).isPrefixOf m && m != `Larson2012.Challenge

/-- The constants declared in the library. -/
meta def libraryConstants (env : Environment) : NameSet := Id.run do
  let mut s : NameSet := {}
  for m in env.header.moduleNames, d in env.header.moduleData do
    if isLibraryModule m then
      for c in d.constNames do
        s := s.insert c
  return s

/-- The constants used by the type and the value of `c`. -/
meta def usedConstants (env : Environment) (c : Name) : Array Name :=
  match env.find? c with
  | some (.thmInfo t) => t.type.getUsedConstants ++ t.value.getUsedConstants
  | some (.defnInfo d) => d.type.getUsedConstants ++ d.value.getUsedConstants
  | some (.opaqueInfo o) => o.type.getUsedConstants ++ o.value.getUsedConstants
  | some (.inductInfo i) => i.type.getUsedConstants ++ i.ctors.toArray
  | some ci => ci.type.getUsedConstants
  | none => #[]

/-- The external results reached from `root` through constants of the library, without looking
inside the proofs of the external results themselves. `deps` caches the constants of the library
that each constant uses, across calls. -/
meta def externalUses (env : Environment) (library : NameSet) (deps : NameMap (Array Name))
    (root : Name) :
    List Name × NameMap (Array Name) := Id.run do
  let externals := externalResults.map (·.2)
  let mut deps := deps
  let mut visited : NameSet := {}
  let mut stack : List Name := [root]
  let mut found : NameSet := {}
  while true do
    match stack with
    | [] => break
    | c :: rest =>
      stack := rest
      if visited.contains c then continue
      visited := visited.insert c
      if c != root && externals.contains c then
        found := found.insert c
        continue
      let ds := match deps.find? c with
        | some ds => ds
        | none => (usedConstants env c).filter library.contains
      deps := deps.insert c ds
      for d in ds do
        if !visited.contains d then stack := d :: stack
  return (externalResults.filterMap fun (_, n) => if found.contains n then some n else none, deps)

/-- Where `#audit` writes the routes, relative to the project root (`.lake/` is not committed). -/
meta def routeFile : System.FilePath := ".lake/route_deps.tsv"

/-- The numbered results that the proof of `root` uses: those reached from it through constants
of the library, without looking inside the proofs of numbered results themselves. -/
meta def resultUses (env : Environment) (library results : NameSet) (root : Name) :
    Array Name := Id.run do
  let mut visited : NameSet := {}
  let mut stack : List Name := (usedConstants env root).toList
  let mut found : Array Name := #[]
  while true do
    match stack with
    | [] => break
    | c :: rest =>
      stack := rest
      if visited.contains c || c == root then continue
      visited := visited.insert c
      if results.contains c then
        found := found.push c
        continue
      if !library.contains c then continue
      for d in usedConstants env c do
        if !visited.contains d then stack := d :: stack
  return found

/-- The code spans of the docstring of `c` that contain no comma, and no space unless they begin like a
label of the paper: the candidates for its TeX label. -/
meta def docLabels (env : Environment) (c : Name) : IO (Array String) := do
  let some doc ← findDocString? env c | return #[]
  let mut out : Array String := #[]
  let mut inside := false
  for part in doc.splitOn "`" do
    let spaces : Bool := part.toList.any (·.isWhitespace) && !("thm:".isPrefixOf part)
    if inside && !part.isEmpty && !part.toList.contains ',' && !spaces then
      out := out.push part
    inside := !inside
  return out

elab "#audit" : command => do
  let env ← getEnv
  let mut bad : Array Name := #[]
  let library := libraryConstants env
  let mut deps : NameMap (Array Name) := {}
  let mut rows : Array String := #["| Result | Lean | Results from prior work used | Axioms |",
    "| --- | --- | --- | --- |"]
  for (label, n) in paperResults do
    let axs ← liftCoreM <| collectAxioms n
    if axs.any (!standardAxioms.contains ·) then bad := bad.push n
    let (uses, deps') := externalUses env library deps n
    deps := deps'
    let usesStr := if uses.isEmpty then "–" else ", ".intercalate (uses.map fun u => s!"`{u}`")
    let axStr := ", ".intercalate (axs.toList.map toString)
    rows := rows.push s!"| {label} | `{n}` | {usesStr} | {axStr} |"
  for n in solutionResults ++ externalResults.map (·.2) do
    let axs ← liftCoreM <| collectAxioms n
    if axs.any (!standardAxioms.contains ·) then bad := bad.push n
  -- Every declaration of the library, including private and auxiliary ones.
  for c in library do
    let axs ← liftCoreM <| collectAxioms c
    if axs.any (!standardAxioms.contains ·) then bad := bad.push c
  -- The routes: for each numbered result and each general lemma that proves one, its labels and
  -- the results it uses.
  let routed := paperResults ++ packageLabels.map fun (n, l) => (s!"Basic ({l})", n)
  let results : NameSet := routed.foldl (fun s p => s.insert p.2) {}
  let mut routes : Array String := #[]
  for (label, n) in routed do
    let labels ← match packageLabels.lookup n with
      | some l => pure #[l]
      | none => docLabels env n
    let uses := resultUses env library results n
    routes := routes.push (s!"{label}\t{n}\t{",".intercalate labels.toList}\t" ++
      ",".intercalate (uses.map toString).toList)
  IO.FS.createDirAll ".lake"
  IO.FS.writeFile routeFile ("\n".intercalate routes.toList ++ "\n")
  logInfo ("\n".intercalate rows.toList ++
    s!"\n\nChecked {library.size} declarations of the library: " ++
    (if bad.isEmpty then "all use only the standard axioms." else "see the error."))
  unless bad.isEmpty do
    throwError m!"non-standard axioms used by: {bad}"

end Audit

#audit
