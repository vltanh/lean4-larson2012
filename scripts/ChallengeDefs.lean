module

public meta import Lean.Elab.Command
import all Larson2012.Basic.Forcing.Isomorphisms
import all Larson2012.Basic.Forcing.MaximalPrinciple
import all Larson2012.Basic.Forcing.UniformEvaluation
import all Larson2012.Basic.SetTheory.Beth
import all Larson2012.Basic.SetTheory.CardinalArithmetic
import all Larson2012.Basic.SetTheory.ConstructibleCollapse
import all Larson2012.Basic.SetTheory.ConstructibleFragment
import all Larson2012.Basic.SetTheory.CountableSubmodel
import all Larson2012.Basic.SetTheory.DefinableIn
import all Larson2012.Basic.SetTheory.DefinableInAttr
import all Larson2012.Basic.SetTheory.DependentChoice
import all Larson2012.Basic.SetTheory.ElementarySubmodels
import all Larson2012.Basic.SetTheory.ExtensionalCollapse
import all Larson2012.Basic.SetTheory.FiniteSequences
import all Larson2012.Basic.SetTheory.InjectiveChoice
import all Larson2012.Basic.SetTheory.NormalUltrapower
import all Larson2012.Basic.SetTheory.PairedSequences
import all Larson2012.Basic.SetTheory.SeqClosure
import all Larson2012.Basic.SetTheory.SeqHull
import all Larson2012.Basic.SetTheory.SkolemClosure
import all Larson2012.Basic.SetTheory.SkolemFunctions
import all Larson2012.Basic.SetTheory.StationaryOrdinals
import all Larson2012.Basic.SetTheory.Structures
import all Larson2012.ChangModel.Absoluteness
import all Larson2012.ChangModel.Defs
import all Larson2012.Clubs
import all Larson2012.CompletelyJonsson.Antichains
import all Larson2012.CompletelyJonsson.Basic
import all Larson2012.CompletelyJonsson.CollapsedSubmodels
import all Larson2012.CompletelyJonsson.ConditionSplitting
import all Larson2012.CompletelyJonsson.ElementaryTraces
import all Larson2012.CompletelyJonsson.LocalFormula
import all Larson2012.CompletelyJonsson.MeasurableHulls
import all Larson2012.CompletelyJonsson.StationaryLifts
import all Larson2012.CompletelyJonsson.WoodinLimit
import all Larson2012.Defs
import all Larson2012.External.ForemanMagidor.MutualStationarity
import all Larson2012.External.Martin.CoanalyticSets
import all Larson2012.External.Martin.HomogeneousGames
import all Larson2012.External.Martin.IteratedMeasures
import all Larson2012.External.MartinSteel.Complements
import all Larson2012.External.Presat.EndExtension
import all Larson2012.External.Presat.IteratedHull
import all Larson2012.External.Presat.Measurable
import all Larson2012.External.Presat.NormalMeasure
import all Larson2012.Factoring.Factoring
import all Larson2012.Factoring.GeneratedSubmodels
import all Larson2012.Factoring.Restriction
import all Larson2012.Factoring.SelfGeneric
import all Larson2012.ForcingApplications.BooleanAlgebras
import all Larson2012.ForcingApplications.Defs
import all Larson2012.ForcingApplications.DenseEmbeddings
import all Larson2012.ForcingApplications.Examples
import all Larson2012.ForcingApplications.Factors
import all Larson2012.ForcingApplications.IterationExtensions
import all Larson2012.ForcingApplications.LiftedGenerics
import all Larson2012.ForcingApplications.QuotientNames
import all Larson2012.ForcingApplications.TowerFilters
import all Larson2012.HomogeneousSets.Bridges
import all Larson2012.HomogeneousSets.Defs
import all Larson2012.HomogeneousSets.Determinacy
import all Larson2012.HomogeneousSets.TowerUltrapower
import all Larson2012.HomogeneousSets.Towers
import all Larson2012.HomogeneousSets.TreeProduction
import all Larson2012.HomogeneousSets.UniversallyBaire
import all Larson2012.MainResults
import all Larson2012.Sharps.Absoluteness
import all Larson2012.Sharps.Basic
import all Larson2012.Sharps.Defs
import all Larson2012.Sharps.Determinacy
import all Larson2012.StationaryTower.CardinalConditions
import all Larson2012.StationaryTower.ConstructibleUltrapower
import all Larson2012.StationaryTower.CriticalPointLemmas
import all Larson2012.StationaryTower.CriticalPoints
import all Larson2012.StationaryTower.DominatingFunction
import all Larson2012.StationaryTower.GenericEmbedding
import all Larson2012.StationaryTower.GenericFunctions
import all Larson2012.StationaryTower.GenericUltrapower
import all Larson2012.StationaryTower.Generics
import all Larson2012.StationaryTower.NotGeneric
import all Larson2012.StationaryTower.StationarySets
import all Larson2012.StationaryTower.WellfoundedPart
import all Larson2012.Tower
import all Larson2012.Wellfoundedness.CapturingChains
import all Larson2012.Wellfoundedness.CapturingEmbeddings
import all Larson2012.Wellfoundedness.ClosedSequences
import all Larson2012.Wellfoundedness.Closure
import all Larson2012.Wellfoundedness.CollapseClosure
import all Larson2012.Wellfoundedness.CollapseMap
import all Larson2012.Wellfoundedness.CollapsedUltrapower
import all Larson2012.Wellfoundedness.DecidingAntichains
import all Larson2012.Wellfoundedness.ExistsCollapse
import all Larson2012.Wellfoundedness.SemiProper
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
# The definitions behind the main results

Run with `lake env lean scripts/ChallengeDefs.lean` after `lake build`. It writes to
`.lake/challenge_defs.tsv` the definitions of the library that the statements of the main results
use, directly or through other definitions, each with its module. `scripts/make_challenge.py` copies
them into the Challenge.
-/

open Lean Elab Command

/-- The main results. -/
meta def mainResults : List Name :=
  [`Larson2012.main_exists_gen, `Larson2012.main_exists_genExt, `SetModel.IsGenExt.exists_equiv_of,
    `Larson2012.main_sat_code, `Larson2012.main_inL_least, `Larson2012.main_theorem2_4,
    `Larson2012.main_theorem3_10, `Larson2012.main_corollary3_11, `Larson2012.main_theorem4_5,
    `Larson2012.main_lemma5_1, `Larson2012.main_theorem6_2, `Larson2012.main_remark6_4,
    `Larson2012.main_sec7_ad, `Larson2012.main_theorem8_15]

/-- Whether `n` is declared in the library or in the package `SetModel`. -/
meta def inLibrary (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some i =>
    let m := env.header.moduleNames[i.toNat]!
    (`Larson2012).isPrefixOf m || (`SetModel).isPrefixOf m
  | none => false

/-- The constants that the statement of `n` uses, or its value if it is a definition. -/
meta def used (env : Environment) (n : Name) : Array Name :=
  match env.find? n with
  | some (.defnInfo d) => d.type.getUsedConstants ++ d.value.getUsedConstants
  | some (.inductInfo i) => i.type.getUsedConstants ++ i.ctors.toArray
  | some (.opaqueInfo d) => d.type.getUsedConstants ++ d.value.getUsedConstants
  | some c => c.type.getUsedConstants
  | none => #[]

run_cmd do
  let env ← getEnv
  let mut seen : NameSet := {}
  let mut stack : List (Name × Bool) := mainResults.map (·, true)
  let mut rows : Array String := #[]
  while true do
    match stack with
    | [] => break
    | (n, root) :: rest =>
      stack := rest
      if seen.contains n || !inLibrary env n then continue
      seen := seen.insert n
      let kind := if env.isProjectionFn n || n.isInternalDetail || Meta.isMatcherCore env n
        then "generated" else match env.find? n with
        | some (.defnInfo _) => "def" | some (.thmInfo _) => "theorem"
        | some (.inductInfo _) => "inductive" | some (.ctorInfo _) => "constructor"
        | some (.recInfo _) => "recursor" | some (.axiomInfo _) => "axiom"
        | _ => "other"
      unless root do
        let m := env.header.moduleNames[(env.getModuleIdxFor? n).get!.toNat]!
        rows := rows.push s!"{kind}\t{n}\t{m}"
      stack := (used env n).toList.map (·, false) ++ stack
  IO.FS.writeFile ".lake/challenge_defs.tsv" ("\n".intercalate rows.toList ++ "\n")
  logInfo m!"{rows.size} constants"
