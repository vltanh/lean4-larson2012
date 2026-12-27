# Audit of the paper and the formalization

Paper: Paul B. Larson, *Six lectures on the stationary tower*, lecture notes dated November 19, 2012, [paulblarson.github.io/toronto_tower.pdf](https://paulblarson.github.io/toronto_tower.pdf). There is no public TeX source and no arXiv version. The audit was made against the PDF. Section and result numbers are the paper's.

Status of the formalization:

- Every claim of the paper is proved, except the last sentences of Remark 6.4 and the other exceptions of Section 9. The false statements are refuted, and the closest correct versions are proved (Sections 3 and 4).
- The results that the paper takes from the literature are proved in `External/` and in the library [SetModel](https://github.com/vltanh/lean4-set-model). Section 2 names the argument for each.
- `lake build` succeeds with no `sorry` outside the Challenge, and there is no project axiom. [`scripts/Audit.lean`](../../scripts/Audit.lean) checks that all declarations use only [`propext`](https://leanprover-community.github.io/mathlib4_docs/Init/Core.html#propext), [`Classical.choice`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Classical.choice) and [`Quot.sound`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Quot.sound).
- The Challenge states the main results with all definitions written out from Mathlib. Comparator accepts the Solution.
- The proofs follow the paper's, with the departures listed in Section 7.

## 1. Summary

The notes develop Woodin's stationary tower in six lectures, up to the absoluteness of the theory of the Chang model, the sharp of the reals and the Tree Production Lemma. Most of the false statements are in exercises and remarks. Theorem 8.9, the second part of Lemma 1.16 for uncountable `κ` and Lemma 1.3(3) for finite `κ` are false as printed too, and hold with one more hypothesis. The other numbered theorems, lemmas and corollaries hold.

| Kind | Findings |
| --- | --- |
| False statements, with a correct version | "`S ∈ G`" read literally (E1); Remark 1.7 and its consequences for uncountable `κ` (E2); Remark 1.12 for sets that are not transitive (E4); Exercise 1.13 for `ℚ^κ` (E5); Exercise 1.14 (E6); Remark 2.2 for finite sets (E8); Exercise 2.9 (E10); Exercise 3.7 (E13); Exercise 3.12 (E17); the last sentence of Exercise 3.13 (E18); Remark 4.3 for finite `P` (E20); Remark 5.2 for uncountable `κ` (E22); Exercise 5.3 (E23); Exercise 6.3 for partial orders with atoms (E24); the club of indiscernibles for successor ordinals (E26); Theorem 8.9 as printed (E29); Lemma 1.3(3) and Remark 8.12 for finite cardinals (E31) |
| Errors in proofs | Lemma 1.11 (E3), Lemma 1.17 (E7), Lemma 3.8 (E14), Theorem 4.5 (E20), Lemma 5.1 (E21), Lemma 8.4 (E28) |
| Gaps | Example 2.8 (E9), the hint of Exercise 2.10 (E11), Theorem 3.10 (E15), Corollary 3.11 (E16), Exercise 3.13 (E18), Section 7 (E27) |
| Definitions to correct | "club" in the definition of semi-proper sets, and that definition for the towers `ℚ^γ` (E12) |
| Claims for which no proof was found | the last sentences of Remark 6.4 (E25) |
| Missing hypotheses | Section 4 |
| Redundant hypotheses | Section 5 |
| Cited results | one is stated with too weak a hypothesis (E29), and one is used for more than it states (E15); the others are used correctly (Section 2) |

## 2. Results from prior work and how the paper uses them

The paper has no bibliography. It names the authors of the results that it takes from the literature. For some facts it refers to its author's *Notes on getting presaturation from collapsing a Woodin cardinal* ([November 18, 2012](https://paulblarson.github.io/toronto_presat.pdf)), as "the previous set of notes" and "the first set of notes". They are called the companion notes here.

### Proved in `External/`

| Result | Where the paper uses it | Source | Theorem in `External/` | Argument |
| --- | --- | --- | --- | --- |
| End-extension at a measurable cardinal | Theorem 2.4, Examples 2.8 and 4.7 | the companion notes, Theorem 1.20 | [`presat_theorem1_20`](../../Larson2012/External/Presat/EndExtension.lean#L314) | the source's |
| Solovay's theorem on the Levy collapse | Theorem 6.1 | R. M. Solovay, *A model of set-theory in which every set of reals is Lebesgue measurable*, Ann. of Math. (2) 92 (1970) | [`CollapseLike.lebMeas`](../../Larson2012/External/Solovay/Measure.lean#L121), [`CollapseLike.hasPSP`](../../Larson2012/External/Solovay/PerfectSet.lean#L172), [`CollapseLike.hasBP`](../../Larson2012/External/Solovay/Baire.lean#L74) | the construction of the proof of Theorem 6.2, with Cohen reals, perfect trees of generic filters and random reals |
| The Chang model need not satisfy the axiom of choice | Section 6 | K. Kunen, *A model for the negation of the axiom of choice*, Lecture Notes in Math. 337 (1973) | [`CollapseLike.not_isZFC_chang`](../../Larson2012/External/Solovay/Definition.lean#L92) | from the analysis of the Levy collapse for Theorem 6.1, not Kunen's argument |
| Coanalytic sets are homogeneously Suslin | Theorem 8.7 | D. A. Martin, *Measurable cardinals and analytic games*, Fund. Math. 66 (1970), as divided into two theorems by I. Neeman, *Determinacy in L(ℝ)*, Section 4 | [`isHomSuslin_of_isCoanalytic`](../../Larson2012/External/Martin/CoanalyticSets.lean#L155) | iterated measures along the Brouwer–Kleene order |
| Homogeneously Suslin sets are determined | Theorem 8.8 | the same | [`IsHomSuslin.isDet`](../../Larson2012/External/Martin/HomogeneousGames.lean#L39) | the auxiliary closed game |
| The Martin–Steel theorem | Theorem 8.9 | D. A. Martin and J. R. Steel, *A proof of projective determinacy*, J. Amer. Math. Soc. 2 (1989), in the form of Neeman, Section 5 | [`IsWHomSuslin.isHomSuslinLt_compl`](../../Larson2012/External/MartinSteel/Complements.lean#L573) | Neeman's Section 5, in the library SetModel |
| Trees for complements | Theorem 8.13 | D. A. Martin and R. M. Solovay, *A basis theorem for Σ¹₃ sets of reals*, Ann. of Math. (2) 89 (1969) | [`IsWHomSuslin.isCompl`](../../Larson2012/External/MartinSolovay/WeaklyHomogeneous.lean#L404) | the Martin–Solovay tree |
| Weakly homogeneously Suslin sets from trees | Theorem 8.14 | Woodin; J. R. Steel, *The derived model theorem*, Theorem 3.1 | [`isWHomSuslinLt_of_complProj`](../../Larson2012/External/Woodin/WeaklyHomogeneous.lean#L529) | the property of Baire and a capturing argument, not Steel's |
| The Tree Production Lemma | Theorem 8.15 | Woodin; Steel, *The derived model theorem*, Lemma 4.1 and Theorem 4.2, a form with one formula and other hypotheses | [`exists_trees_of_correct`](../../Larson2012/External/Woodin/TreeProduction.lean#L309) | the source's, with countable sets in place of reals that code submodels |

Two more results support these proofs and proofs of the paper. The paper does not cite them.

| Result | Used for | Source | Theorem in `External/` |
| --- | --- | --- | --- |
| Complementing trees give the property of Baire, for one partial order | Theorem 8.14, Remark 8.12 | Q. Feng, M. Magidor and H. Woodin, *Universally Baire sets of reals* (1992) | [`exists_witBP_of_complProj`](../../Larson2012/External/FengMagidorWoodin/PropertyOfBaire.lean#L213) |
| Mutually stationary sequences of sets of points of cofinality `ω` | Exercise 3.2, and Exercise 3.7 for the countable tower | M. Foreman and M. Magidor, *Mutually stationary sequences of sets and the non-saturation of the non-stationary ideal on P_κ(λ)*, Acta Math. 186 (2001) | [`exists_closedSeq_mutuallyStat`](../../Larson2012/External/ForemanMagidor/MutualStationarity.lean#L614) |

McAloon's theorem is Exercise 6.3 of the paper, with a hint. It is proved in the paper's library by the hint ([`exercise6_3`](../../Larson2012/ChangModel/Absoluteness.lean#L203)).

### Standard facts used without citation

| Fact | Where | In the formalization |
| --- | --- | --- |
| Łoś's theorem for generic ultrapowers | Section 1 | [`SetModel.TowerUF.los`](https://github.com/vltanh/lean4-set-model/blob/97f30e797e9c23e4ecc1b9fd7629b1ab41ae0296/SetModel/Ultrapower/Los.lean#L263) |
| Mostowski collapse of the wellfounded part | Section 1 | [`SetModel.SetTheory.Mostowski`](https://github.com/vltanh/lean4-set-model/blob/97f30e797e9c23e4ecc1b9fd7629b1ab41ae0296/SetModel/SetTheory/Mostowski.lean), [`IsCollOf`](../../Larson2012/Tower.lean#L252) |
| The forcing theorem, two-step iterations, quotients | Sections 4 to 8 | the modules `SetModel.Forcing` |
| Absorption by the Levy collapse, its homogeneity | Sections 6 to 8 | [`SetModel.Forcing.LevyCollapse`](https://github.com/vltanh/lean4-set-model/blob/97f30e797e9c23e4ecc1b9fd7629b1ab41ae0296/SetModel/Forcing/LevyCollapse.lean), [`SetModel.Forcing.SymmetricCollapse`](https://github.com/vltanh/lean4-set-model/blob/97f30e797e9c23e4ecc1b9fd7629b1ab41ae0296/SetModel/Forcing/SymmetricCollapse.lean) |
| `L(X)` and definability in it | Sections 4, 6, 7 | [`SetModel.OrdinalDefinability.InL`](https://github.com/vltanh/lean4-set-model/blob/97f30e797e9c23e4ecc1b9fd7629b1ab41ae0296/SetModel/OrdinalDefinability/InL.lean) |
| The facts about `A^#` that the paper lists without proof | Sections 7 and 8 | [`Larson2012.Sharps.Basic`](../../Larson2012/Sharps/Basic.lean) |

### Does the paper use each cited result correctly?

| Cited result | Where | Verdict |
| --- | --- | --- |
| Theorem 1.20 of the companion notes | Theorem 2.4, Examples 2.8 and 4.7 | correct; in Example 2.8 the repetition of the extension needs an argument (E9) |
| Remark 1.22 and Lemma 4.10 of the companion notes | Exercise 1.21, Lemma 3.5 | correct |
| Theorem 5.19 of the companion notes | Theorem 3.10 | used for a sequence of sets, with `j(δ) = δ` and with a larger initial segment of `V` in `M`, which it does not state (E15) |
| Exercise 1.9 of the companion notes | Lemma 8.4 | correct |
| Solovay's theorem | Theorem 6.1 | correct, in the form for sets of reals that are definable from a countable sequence of ordinals |
| Kunen's theorem | Section 6 | correct |
| Martin's theorems | Theorems 8.7 and 8.8 | correct |
| The Martin–Steel theorem | Theorem 8.9 | the hypothesis is too weak (E29) |
| The Martin–Solovay theorem | Theorem 8.13 | correct |
| Theorem 8.14 | Section 8 | correct |
| The Tree Production Lemma | Section 8 | correct; the paper's form, with two formulas, is a variant of the printed ones, and it is proved here |

None of the original articles in the tables was consulted. The verdicts rest on Neeman and Steel, who restate the theorems, and for Kunen's theorem on the proof here.

## 3. Errors and gaps in the paper

Most of the false statements are in exercises and remarks. Theorem 8.9 (E29), the second part of Lemma 1.16 for uncountable `κ` (E2) and Lemma 1.3(3) for finite `κ` (E31) are false as printed too, and hold with one more hypothesis. Degenerate cases are in E31 and misprints in E32.

### E1. Definition 1.6, Remark 1.9, Exercise 1.13, Lemma 1.16, Exercise 1.19: "`S ∈ G`"

After Definition 1.1, "stationary" means stationary in `P(⋃ S)`. A set `S` of subsets of `X` can then belong to `G` although `⋃ S` is a proper subset of `X`, and the equivalences that have "`S ∈ G`" on one side fail. For example, in Definition 1.6 let `a = b = P({0, 1})`, `f(X) = X ∖ {0}` and `g(X) = 0`. The set of the `X` with `f(X) = g(X)` is `P({0})`, which belongs to every generic filter on the full tower, and `[f]_G ≠ [g]_G`.
What is meant is that `S` belongs to `G` and `⋃ S = X`, that is, `S ∈ G_X` in the notation of Remark 1.9, where `G_X` has to be read in the same way. With this reading, and with the corrections of E2 and E5, the results hold.
Lean: [`OnLevel`](../../Larson2012/Tower.lean#L210), [`definition1_6_ult`](../../Larson2012/StationaryTower/GenericUltrapower.lean#L41), [`definition1_6_false_literal`](../../Larson2012/StationaryTower/GenericUltrapower.lean#L61), [`exercise1_13_false_literal`](../../Larson2012/StationaryTower/GenericEmbedding.lean#L209).

### E2. Remark 1.7 and its consequences, for the towers `ℚ^κ` with `κ` uncountable

The elements of a condition of `ℚ^κ_{<α}` have size exactly `κ`, but their traces on a smaller set can have size less than `κ`. So the projection of a condition need not be a condition, and Remark 1.7 fails. If there is a completely Jónsson cardinal `l` between `κ` and `α`, the sets `A ⊆ l` of size `κ` with a countably infinite trace on `κ` form a condition that is incompatible with `[κ]^κ`, although `[κ]^κ` is a set to which Remark 1.7 applies. Chang's Conjecture gives such a condition as well, for `κ = ω₁`.
The remark holds for a generic filter `G` if and only if `G` contains `[Z]^κ` for some set `Z` of size `κ`. This is the case for all `G` if `κ = ω`, and below the condition `κ⁺ ∖ κ`. Remark 1.9 and Exercise 1.13 need the same condition for uncountable `κ`. The second part of Lemma 1.16 and Exercise 1.19 need the weaker condition that `[κ⁺]^κ ∈ G`: if there is a completely Jónsson cardinal `l` between `κ⁺` and `α`, the sets `A ⊆ l` of size `κ` with a countably infinite trace on `κ⁺` form a condition that refutes both. Exercises 2.9 and 2.10 need a corresponding restriction on the conditions of the tower (E10, E11). The results of Sections 3 to 5 for the size towers do not need it.
Lean: [`MeetsSize`](../../Larson2012/Tower.lean#L214), [`remark1_7_size`](../../Larson2012/StationaryTower/GenericUltrapower.lean#L143), [`remark1_7_size_iff`](../../Larson2012/StationaryTower/GenericUltrapower.lean#L158), [`remark1_7_false_of_isComplJonsson`](../../Larson2012/CompletelyJonsson/SmallTraces.lean#L120), [`remark1_7_false_of_chang`](../../Larson2012/StationaryTower/GenericUltrapower.lean#L416), [`lemma1_16_size_false_of_isComplJonsson`](../../Larson2012/CompletelyJonsson/SmallTraces.lean#L183).

### E3. Lemma 1.11(3) and (4), proofs

- Part (3) represents `j[⋃ a]` by the identity function on `[⋃ a]^κ`. For uncountable `κ` this set need not belong to `G` (E2). The function `Y ↦ ⋃ a ∩ Y` on a condition `b ∈ G` with `⋃ a ⊆ ⋃ b` represents it.
- Part (4) describes `G ∩ V_β` by "`j[X] ∈ j(X)`". This must be `j[⋃ X] ∈ j(X)`, for the conditions `X`: the printed relation fails for `X = P(Z)`.

The lemma holds. Lean: [`lemma1_11_3`](../../Larson2012/StationaryTower/GenericEmbedding.lean#L56), [`lemma1_11_4`](../../Larson2012/StationaryTower/GenericEmbedding.lean#L92).

### E4. Remark 1.12

"The transitive collapse of `X ∩ Y`" represents `X` if and only if `X` is transitive: for `X = {1}` the collapse is `{0}`. For an arbitrary `X`, take the image of `X` under the collapse of `T ∩ Y`, for a transitive set `T` with `X ∈ T`.
Lean: [`remark1_12_wf`](../../Larson2012/StationaryTower/GenericEmbedding.lean#L136), [`remark1_12_transitive`](../../Larson2012/StationaryTower/GenericEmbedding.lean#L143).

### E5. Exercise 1.13, the set for `ℚ^κ`

The set `{X ∈ [β ∪ κ]^κ | β R ot(X ∩ δ)}` must be `{X ∈ [δ ∪ κ]^κ | β R ot(X ∩ δ)}`. With `κ = β = ω`, `δ = ω₁` and `≥` for `R`, the printed set belongs to `G`, but `j(ω) = ω < ω₁`.
Lean: [`exercise1_13_size`](../../Larson2012/StationaryTower/GenericEmbedding.lean#L250).

### E6. Exercise 1.14

- "If `λ` is a cardinal of uncountable cofinality, then `λ` is a stationary subset of `P(⋃ λ)`" is false for singular `λ`, for example `ℶ_{ω₁}`. If `h` maps `cof λ` cofinally into `λ`, no ordinal below `λ` contains `cof λ` and is closed under `h`. An infinite cardinal is stationary if and only if it is regular and uncountable. Lemma 1.16 remains true, because both of its sides fail for a singular `λ`, but its proof uses `λ` as a condition.
- "Club only in the case `λ = ω₁`": with Definition 1.1, `λ` is never club, because `λ` itself is closed under every function. What holds is that some club of `P(λ)` is contained in `λ ∪ {λ}` if and only if `λ = ω₁`.

Lean: [`exercise1_14_stat_iff`](../../Larson2012/StationaryTower/CardinalConditions.lean#L86), [`exercise1_14_stat_false`](../../Larson2012/StationaryTower/CardinalConditions.lean#L123), [`exercise1_14_not_club`](../../Larson2012/StationaryTower/CardinalConditions.lean#L166), [`exercise1_14_club`](../../Larson2012/StationaryTower/CardinalConditions.lean#L215), [`lemma1_16_full`](../../Larson2012/StationaryTower/CriticalPoints.lean#L56).

### E7. Lemma 1.17, proof

The cardinal `γ` is chosen in `(|⋃ a|, κ)`. For `b ≤ a` it is also needed that `⋃ a ⊆ V_{γ⁺}`, which this does not give. It is enough to take `γ > |V_ρ|`, where `ρ` is the maximum of `ω` and the rank of `⋃ a`. The lemma holds.
Lean: [`lemma1_17`](../../Larson2012/StationaryTower/CriticalPoints.lean#L90).

### E8. Remark 2.2

Both displays are false if `⋃ a` is finite. For `a = {{0}}`, a stationary set of subsets of `V_α` consists, up to a nonstationary set, of sets `X` with `X ∩ α` infinite, and none of these satisfies `|X ∩ α| ≤ 1`. The second display fails for finite `λ` for the same reason. Both hold for infinite `⋃ a` and `λ`. The first display prints `V_κ` and `κ` for `V_α` and `α`.
Lean: [`remark2_2_le`](../../Larson2012/CompletelyJonsson/Basic.lean#L89), [`remark2_2_eq`](../../Larson2012/CompletelyJonsson/Basic.lean#L143), [`remark2_2_le_false_of_finite`](../../Larson2012/CompletelyJonsson/Basic.lean#L102), [`remark2_2_eq_false_of_finite`](../../Larson2012/CompletelyJonsson/Basic.lean#L177).

### E9. Example 2.8

- "One can show for each regular cardinal `ρ` … `sup(X ∩ λ) ∈ A_λ` for each `λ` in `I ∩ X`": the explanation is for one fixed `λ`. An end-extension for one `λ` can add larger members of `I` to `X`, and the paper does not say why the repetition stops. It stops before the stage `κ⁺`, by Fodor's lemma.
- The sets `b_λ` consist of submodels of `V_{λ⁺}`, and `λ⁺ < α` can fail for the largest `λ`. The level `λ + 1` is enough.

The example holds. Lean: [`example2_8`](../../Larson2012/CompletelyJonsson/Antichains.lean#L211), [`example2_8_stat`](../../Larson2012/CompletelyJonsson/Antichains.lean#L33), [`example2_8_antichain`](../../Larson2012/CompletelyJonsson/Antichains.lean#L136).

### E10. Exercise 2.9

- "For all `d ∈ D`, `X ∩ ⋃ d ∉ d`" must be "for all `d ∈ D ∩ X`". Otherwise the exercise is false: for an uncountable set `Y`, every `X` captures an element of `D = {{Y, x} : x ⊊ Y}`, and `P(Y) ∖ {Y}` is incompatible with all of them.
- "Of cardinality less than `|V_β|`" makes the exercise false for `β = ω` and `D = ∅`. The bound `|V_{β+1}|` works, for infinite `β`.
- "Stationary" must be read as stationary in `P(V_{β+1})` (E1).
- The version for uncountable `κ` needs a condition below `[V_{β+1}]^κ` (E2). Without it the version fails in some models (not formalized). Take `D = {[ω₁]^{ω₁}}` and `β = ω₁ + 2`. A measurable cardinal below `α` gives a condition that is incompatible with `[ω₁]^{ω₁}`, so `D` is not predense. By GCH and `□_ν` for `ω₁ ≤ ν ≤ ℵ_{ω₁+2}`, almost no `X ⊆ V_{β+1}` of size `ω₁` has a countable trace on `ω₁`, so the set of the exercise is not stationary. These hypotheses hold in suitable models `L[U]`.

Lean: [`exercise2_9`](../../Larson2012/CompletelyJonsson/Antichains.lean#L346), [`exercise2_9_size`](../../Larson2012/CompletelyJonsson/Antichains.lean#L569), [`exercise2_9_false_all`](../../Larson2012/CompletelyJonsson/Antichains.lean#L423), [`exercise2_9_false_size`](../../Larson2012/CompletelyJonsson/Antichains.lean#L401), [`exercise2_9_false_literal`](../../Larson2012/CompletelyJonsson/Antichains.lean#L491).

### E11. Exercise 2.10, hint

The "maximal element of `C` below `κ`" does not exist if `C ∩ κ` is empty. If it exists, the elements of `B ∩ P_{<κ}` are in `V_{β+2}`, and need not be in `V_β`, so that Exercise 2.9 must be applied to a larger ordinal. Any bound of `C ∩ κ` below `κ` that is large enough works. For uncountable `λ`, the version for `ℚ^λ` needs an antichain below `[λ]^λ` (E2).
Lean: [`exercise2_10`](../../Larson2012/CompletelyJonsson/Antichains.lean#L763), [`exercise2_10_size`](../../Larson2012/CompletelyJonsson/Antichains.lean#L793).

### E12. Definition 3.1

- The elements of `sp(D)` are subsets of `V_{κ+1}`, so "`sp(D)` is club in `[V_κ]^{<κ}`" must be "`sp(D)` contains a club of `[V_{κ+1}]^{<κ}`". The companion notes (Definition 4.7), *Three days of Ω-logic* (Definition 1.18) and the errata of Larson's book say "contains a club".
- "We do not need a separate definition of semi-properness for `ℚ^γ_{<κ}`": with clubs of `[V_{κ+1}]^{<κ}`, the predense set of the `[V_β]^γ`, for `γ < β < κ`, is not semi-proper. No `X` with `V_{γ+1} ⊆ X` has an extension that captures one of its elements, because the trace on `V_β` has more than `γ` elements. Exercise 3.15 for `ℚ^γ_{<κ}` would then be false. The club must be taken in `[V_{κ+1}]^γ`.
- "We can assume that `|Y| = |X|`" holds for `D ⊆ ℚ^γ_{<κ}` if `|X| ≥ γ`.
- Exercise 3.2 uses the definition for ordinals that are not `ℶ`-fixed points.

Lean: [`IsSemiProper`](../../palomar/Larson2012/Challenge.lean#L649), [`IsSemiProperFor`](../../Larson2012/Defs.lean#L234), [`remark3_1_size`](../../Larson2012/Wellfoundedness/SemiProper.lean#L33), [`exercise3_2`](../../Larson2012/Wellfoundedness/SemiProper.lean#L201).

### E13. Exercise 3.7

The set `D` is predense, but the second claim, that `κ ∈ C` whenever `D ∩ P_{<κ}` is semi-proper, is false. The condition `{{x}}`, where `x` is not an ordinal, belongs to `D`, and almost every set captures it, so that `D ∩ P_{<κ}` is semi-proper for every `ℶ`-fixed point `κ < α`. Without such conditions the claim still fails for `κ` above a limit point `γ` of `C`: the `X ⊆ V_γ` that are closed under the next element of `C` form a condition in `D` that contains a club.
For every club `C` there is another predense set with the claimed property, and the assumption that `α` has uncountable cofinality is not needed. The paper uses the exercise in the proof of Lemma 3.8 (E14).
Lean: [`exercise3_7_predense`](../../Larson2012/Wellfoundedness/SemiProper.lean#L903), [`exercise3_7_false`](../../Larson2012/Wellfoundedness/SemiProper.lean#L977), [`exercise3_7`](../../Larson2012/Wellfoundedness/SemiProper.lean#L1109), [`exercise3_7_size`](../../Larson2012/Wellfoundedness/SemiProper.lean#L1155).

### E14. Lemma 3.8

- The statement must say `λ < κ`. Otherwise the set `c` of the proof is not a condition of `P_{<κ}`. Exercises 3.9 and 3.13 also need `χ < λ`.
- The proof finds `λ` with `a ∈ V_λ` by Exercise 3.7, which is false (E13). It is enough to cut the sets `D_α` to the conditions of rank above that of `a`.
- "Applying Lemma 3.5, we have that `c` is stationary": Lemma 3.5 captures an element of one set `D_α`, and it is applied `γ` many times. At a limit step the union must still have size less than `λ`, which is not clear for a singular `λ`. The sizes of all extensions have a common bound below `λ`.
- In the definition of `c` and `h_α`, "`D_α ∩ X`" must be `D_α ∩ V_λ ∩ X`.

The lemma holds with `λ < κ`. Lean: [`lemma3_8`](../../Larson2012/Wellfoundedness/Closure.lean#L51), [`exercise3_9`](../../Larson2012/Wellfoundedness/Closure.lean#L67).

### E15. Theorem 3.10, proof

- The embedding is taken from "Theorem 5.19 from the first set of notes" (the companion notes). As stated there, the theorem is about one set `A ⊆ δ`, has `V_{f(κ)} ⊆ M`, and says nothing on `j(δ)`. It gives the listed properties after coding the sequence of the `D_α` in one set and replacing `f` by a larger function.
- "The sets `D_α`, … all in `X`" for `X ≺ V_δ`: `D_α` is in general unbounded in `V_δ`, and `D_α ∩ V_λ` is meant.

The theorem holds. Lean: [`theorem3_10`](../../Larson2012/Wellfoundedness/Closure.lean#L99).

### E16. Corollary 3.11, proof

Lemma 3.8 for `γ` many sets needs a `λ` such that `D_α ∩ V_λ` is semi-proper for all `α < γ`. Theorem 3.10 gives this for `α < λ`, and does not exclude `λ ≤ γ`. The proof of Theorem 3.10 gives `λ` above any ordinal below `δ`. The corollary holds.
Lean: [`corollary3_11`](../../Larson2012/Wellfoundedness/Closure.lean#L121).

### E17. Exercise 3.12

The exercise is false for `δ` many antichains. It asks for one `b` that works for all `α < δ`. For `ξ < δ` let `A_ξ` be the antichain of the conditions `{X ⊆ η : ot X = ξ}`, which decide that `j(ξ) = η`. For every condition `b` there is a `ξ` such that `b` is compatible with `δ` many elements of `A_ξ`. It holds for fewer than `δ` many antichains.
Lean: [`exercise3_12_false`](../../Larson2012/Wellfoundedness/Closure.lean#L172), [`exercise3_12`](../../Larson2012/Wellfoundedness/Closure.lean#L161).

### E18. Exercise 3.13, last sentence

"Conclude then that `j(χ⁺) = δ`, so `V_δ^M = V_δ^{V[G]}`." The first equation holds. The second is false for every generic filter: in `V[G]` the ordinals below `δ` have at most the size of some `μ < δ`, and each element of `P(P(μ))^M` is represented by a function in `V_δ`, so that `M` has at most `δ` many of them, and `V[G]` has more. What holds is that `M` and `V[G]` have the same sets of hereditary size less than `δ`. The later sections use only that `M` is closed under `ω`-sequences.
There is also a gap before this. For uncountable `χ`, the version of Exercise 3.12 for `χ` many antichains does not give `j(χ⁺) = δ` for every generic filter: if `G` contains a condition whose elements `X` satisfy `|X ∩ χ| < χ`, then `j(χ) > χ` (E2). The version for fewer than `δ` many antichains gives it.
Lean: [`exercise3_13_closed`](../../Larson2012/Wellfoundedness/Closure.lean#L250), [`exercise3_13_closed_false`](../../Larson2012/Wellfoundedness/Closure.lean#L268).

### E19. Exercise 3.15, hint

In the hint "`2^κ` semiproper" is "`2^κ`-supercompact". The two sets `X` and `Y` are interchanged: `X ≺ V_η^M` and `Y = X ∩ V_{κ+1}`. The condition "`{a, b, j↾V_{κ+1}} ∈ M`" must say that `a`, `b`, `j↾V_{κ+1}` and `D` are elements of `X`. For `ℚ^λ_{<κ}` the set `a` is `[V_{κ+1}]^λ ∖ sp(D)`. With this the hint proves the exercise.
Lean: [`exercise3_15`](../../Larson2012/Wellfoundedness/Closure.lean#L295), [`exercise3_15_size`](../../Larson2012/Wellfoundedness/Closure.lean#L302).

### E20. Remarks 4.1 and 4.3, Theorem 4.5

- Remark 4.1: "`[[Ǎ ∈ σ]] ≠ 0` for each `A ∈ C`" is for `A ≠ 0`, and so is "for all `A' ≤ A` in `C`".
- Remark 4.3 is false if `P` is finite and "countable" includes finite: let `P` consist of two incompatible conditions and `Q` of one.
- Remark 4.3, last paragraph: Exercise 1.20 needs `ω₁ < α`, and the last part of Exercise 1.13 is about the ordinals below `α`, so for `ω < α ≤ ω₁` neither shows that `P(P)^V` becomes countable. It does, by the argument of Exercise 1.20 for the set `P(P)`.
- Theorem 4.5 applies Remark 4.3 to `Q`, which can be finite. Then `[P(Q)]^{ℵ₀}` is empty. The proof works for `Q × ω`.

The theorem holds. Lean: [`remark4_1`](../../Larson2012/ForcingApplications/Factors.lean#L163), [`remark4_3_name`](../../Larson2012/ForcingApplications/Factors.lean#L545), [`remark4_3_false_of_finite`](../../Larson2012/ForcingApplications/Factors.lean#L597), [`remark4_3_tower`](../../Larson2012/ForcingApplications/Factors.lean#L684), [`theorem4_5`](../../Larson2012/ForcingApplications/Examples.lean#L175).

### E21. Lemma 5.1, proof

- The ordinal `ξ` of the last step must be greater than `ξ_j` for all `j ≤ i`, and it is `ξ_{i+1}`. With "`j < i`", as printed, item (4) can fail. Item (5) also needs `d ∈ X_{i+1}`.
- The sets `D` are predense in `Q_{<δ}`, so the reference must be to Theorem 3.10 for `Q_{<δ}`, that is, Exercise 3.13.

The lemma holds. Lean: [`lemma5_1_stat`](../../Larson2012/Factoring/Factoring.lean#L56), [`lemma5_1`](../../Larson2012/Factoring/Factoring.lean#L112).

### E22. Remark 5.2

For an uncountable `κ`, the remark is false if only `P_{<α}` is replaced by `ℚ^κ_{<α}`. No generic filter on `ℚ^κ_{<α}` contains an element of `Q_{<δ}`, because the elements of its conditions have size `κ`. So the two claims of Lemma 5.1, that the set `a` is stationary and that `a ∈ G` if and only if `G ∩ Q_{<δ}` is generic, contradict each other. The remark holds with `ℚ^κ_{<δ}` in place of `Q_{<δ}`, for `κ < δ`.
Lean: [`remark5_2`](../../Larson2012/Factoring/Factoring.lean#L144), [`remark5_2_size`](../../Larson2012/Factoring/Factoring.lean#L270), [`remark5_2_size_false`](../../Larson2012/Factoring/Factoring.lean#L320), [`remark5_2_size_compatible`](../../Larson2012/Factoring/Factoring.lean#L185).

### E23. Exercise 5.3

The exercise is false as printed. The conditions of `P_{<δ₁}` whose elements have size at least `δ₀` form a predense set, and no `X` of size less than `δ₀` captures one of them. Two corrections hold: `X` countable with the towers `Q_{<δ_i}`, which is what Exercise 6.5 and Section 7 use, and the full towers with `|X ∩ V_{δ_i}| < δ_i` for all `i`.
Lean: [`exercise5_3_false`](../../Larson2012/Factoring/Factoring.lean#L625), [`exercise5_3_countable`](../../Larson2012/Factoring/Factoring.lean#L520), [`exercise5_3`](../../Larson2012/Factoring/Factoring.lean#L556).

### E24. Exercise 6.3

- The exercise is false for partial orders with atoms, for example two incompatible conditions. If `P` is uncountable and its forcing makes it countable, it has no atoms.
- The hint does not say why there are antichains of size `|P|` below each condition. For a singular `|P|` they are built along the cofinality.
- The last step of the hint, "show that `π(a) ≤ p`", fails for partial orders that are not separative. The range of `π` is dense in the separative quotient.

Lean: [`exercise6_3`](../../Larson2012/ChangModel/Absoluteness.lean#L203), [`exercise6_3_false_of_atoms`](../../Larson2012/ChangModel/Absoluteness.lean#L209).

### E25. Remark 6.4, last sentences

The remark ends with two claims that are not formalized: the theory of the Chang model is also invariant under forcing of cardinality less than `δ` if `δ` is a limit of Woodin cardinals with a measurable cardinal above it, and this hypothesis can be weakened. The paper gives no proof and no reference. The proof of Theorem 6.2 does not apply, because it uses that `δ` is a Woodin cardinal. For `L(ℝ)` in place of the Chang model the statement is a theorem of Woodin (Steel, *An outline of inner model theory*, Theorem 7.22), and it is formalized ([`remark6_4_reals`](../../Larson2012/Sharps/Absoluteness.lean#L326)). For the Chang model the statements in the literature assume more: a proper class of Woodin cardinals (Asperó and Viale, [arXiv:1805.08732](https://arxiv.org/abs/1805.08732), Theorem 1.1, attributed to Woodin, with an outline; also Asperó and Karagila, [arXiv:1806.04077](https://arxiv.org/abs/1806.04077), footnote 8, without a proof, where one supercompact cardinal is the alternative), or a proper class of Woodin limits of Woodin cardinals (Gappo and Sargsyan, [arXiv:2302.06487](https://arxiv.org/abs/2302.06487), citing Larson's book).

### E26. Section 7, the facts about `A^#`

- The third fact, "the indiscernibles form a club of ordertype `α`", holds for limit ordinals `α`. For a successor ordinal `α` the indiscernibles have a largest element, so they are bounded. The same sentence prints `Γ(ℝ^#, κ)` for `Γ(A^#, κ)`.
- The paper sketches the definition of `A^#` and does not mention remarkability. This is not an error, but the condition is needed: if `A^#` exists, then there is a second theory that has wellfounded models for all ordinals `α`, in which the indiscernibles are closed, unbounded for limit `α`, and generate the model. It says that the first indiscernible is singular. So remarkability belongs to the definition, as in the literature (W. Chan, [*An introduction to combinatorics of determinacy*](https://arxiv.org/abs/1906.04344), Definition 4.13, for sharps of reals). The second theory is not formalized.

Lean: [`IsEM`](../../Larson2012/Sharps/Defs.lean#L93), [`IsSharp`](../../Larson2012/Sharps/Defs.lean#L126), [`sec7_height`](../../Larson2012/Sharps/Basic.lean#L144).

### E27. Section 7, `(ℝ^#)^N = (ℝ^N)^#`

The paper assumes "enough wellfoundedness for `N`", and says without an argument that `N` has it "if `α` is Woodin or even completely Jónsson or less". This is right for both kinds of cardinals. Two points need an argument for a completely Jónsson cardinal `α`.

- The generic embedding maps the ordinals below `α` to ordinals below `α`, by the normality of the nonstationary ideal. So `N` is wellfounded below `j_N(ζ)` for every `ζ < α`, although `N` need not be wellfounded. This part of `N` contains the sharp of its reals.
- The paper applies the argument in small generic extensions as well, and does not say that the hypothesis on `α` passes to them. It does: a completely Jónsson cardinal remains completely Jónsson after forcing with a partial order of `V_α`. For a condition `a` of the extension, take names for an elementary submodel `X` with `|X ∩ α| = α` whose trace on a small level is countable. This trace is contained in an elementary submodel `W` with `W ∩ ⋃a ∈ a`, and the values at elements of `W` of the functions in `X` form a set as required.

Lean: [`sec7_limit_wf`](../../Larson2012/Sharps/Absoluteness.lean#L164), [`sec7_limit_wf_jonsson`](../../Larson2012/Sharps/Absoluteness.lean#L182), [`sec7_limit_sharp`](../../Larson2012/Sharps/Absoluteness.lean#L213), [`IsComplJonsson.chk`](../../Larson2012/CompletelyJonsson/SmallExtensions.lean#L168), [`sec7_sharp`](../../Larson2012/Sharps/Absoluteness.lean#L312).

### E28. Lemma 8.4, proof

The sets `⋂_{n ≥ i} {σ↾i : σ ∈ A_n}` need not be closed under restriction, and then the rank function `f` need not exist. For example, let `{⟨z⟩} ∉ μ₁`, remove `⟨z⟩` from `A₁`, and add to `A_n`, for `n ≥ 2`, all sequences that begin with `z`. The sets `{σ ∈ Z^i : σ↾j ∈ A_j for all j ≤ i}` work. The lemma holds.
Lean: [`lemma8_4`](../../Larson2012/HomogeneousSets/Towers.lean#L235).

### E29. Theorem 8.9

The theorem of Martin and Steel is about `δ⁺`-weakly homogeneously Suslin sets, as in *Three days of Ω-logic*, Theorem 4.5. The paper has "weakly homogeneously Suslin", which means `ℵ₁`-weakly. With this hypothesis one Woodin cardinal would give projective determinacy: the conclusion of the theorem is the hypothesis for the next projection, and there are measurable cardinals below `δ`. This fails in the minimal inner model with a Woodin cardinal, whose reals have a projective wellorder (J. R. Steel, *Projectively well-ordered inner models*, Ann. Pure Appl. Logic 74, 1995). The applications that the paper names use the theorem with the right hypothesis: they have a Woodin cardinal for each projection.
Lean: [`theorem8_9`](../../Larson2012/HomogeneousSets/Determinacy.lean#L47).

### E30. Remark 1.15

`[ω₂]^{ω₁}` stands there for the subsets of `ω₂` of order type `ω₁`. By Definition 1.1 it is the set of the subsets of size `ω₁`, which is always stationary and does not force `j(ω₁) = ω₂`.
Lean: [`remark1_15`](../../Larson2012/StationaryTower/CardinalConditions.lean#L319), [`remark1_15_forces`](../../Larson2012/StationaryTower/CriticalPoints.lean#L28).

### E31. Degenerate cases

- Lemma 1.3(3) needs an infinite `κ`: for `X = {0}`, `Y = {0, 1}` and `κ = 1` the set `{X}` is stationary in `[X]^1`, but not in `[Y]^1`. The size-`κ` towers are meant for infinite `κ`.
- Exercise 1.13 for the full tower needs `δ ≠ 0`, and Exercise 1.20 needs `β ≠ 0`.
- "`ℶ_κ = κ`, i.e., `|V_κ| = κ`" (before Lemma 1.17) holds for uncountable `κ`.
- Exercise 1.21: `ω₁ ∖ ω` is a condition of the countable tower, and `ω₁` is not.
- Theorem 4.5: `V_0` is empty, so `α` and `β` must be positive.
- Remark 8.12 fails for finite `κ ≥ 2`: a finite partial order adds nothing, and `Col(ω, κ)` adds a real.

Lean: [`lemma1_3_3_false_of_finite`](../../Larson2012/StationaryTower/StationarySets.lean#L227), [`isBethFixed_iff`](../../Larson2012/StationaryTower/CardinalConditions.lean#L388), [`exercise1_21`](../../Larson2012/StationaryTower/CriticalPoints.lean#L220), [`theorem4_5`](../../Larson2012/ForcingApplications/Examples.lean#L175), [`remark8_12_false_of_finite`](../../Larson2012/HomogeneousSets/UniversallyBaire.lean#L58).

### E32. Misprints

- Lemma 1.3(4): the conclusion is about `[Y]^{<κ}`, not `[Y]^κ`. Proof of Lemma 1.4: `y ∈ (⋃ a)^{<ω}` is `ȳ`.
- Before Lemma 1.17: `ℶ_β = sup_{α<β} ℶ_β` is `sup_{α<β} ℶ_α`.
- Lemma 1.11: `i_x` is `i_X`, and `i(X) ∈ c_a(a)` is `i(X) ∈ c_a(X)`.
- Section 1 and Exercise 2.9: `Q_α` and `Q^κ_α` are `Q_{<α}` and `Q^κ_{<α}`.
- Remark 2.6: "cofinally many Jónsson cardinals" is "completely Jónsson". Example 2.8: `(κ, δ)` is `(κ, α)`, twice.
- Proof of Lemma 3.8: `Ult(V, U)` is `Ult(V, G)`, `X ∈ C` is `X ∈ c`, "`b ≤ d`" is "`d ≤ b`", and `f_b^α` and `f_α^b` are the same function.
- Proof of Theorem 3.10: the second half of the first clause on `f` is about `D_β ∩ V_{f(α)}`.
- Example 4.6: "regular cardinals below a Woodin cardinal `κ`" with `γ < λ < κ`: only `γ` and `λ` are meant. Example 4.7: "`ot(X ∩ κ)`" is "`ot(X ∩ κ) = κ`", `M` is the collapse of `Y`, and the sequence of the `M_α` includes `M_κ`.
- Proof of Lemma 5.1: `X_{α+1}` is `X_{i+1}`, `Q_{δ+1}` is `Q_{<δ}`, and `j[⋃ d] ∈ d` is `j[⋃ d] ∈ j(d)`.
- Remark 5.4: `G ⊆ P_{<α}` is `G ⊆ P_{<β}`, and `P_α` is `P_{<α}`.
- Proof of Theorem 6.2: the reference to Lemma 5.1 is to Remark 5.2, for the countable tower, and `δ = ω₁^{V[G]}` is used without a proof. `V[H ∩ Col(ω, α)]` is `V[H ∩ Col(ω, <α)]`. Hint of Exercise 6.3: `τ(p) = n` is `τ(n) = p`, and `a ∪ (|a|, p)` is `a ∪ {(|a|, p)}`. Remark 6.4: "than no forcing" is "then".
- Section 7: "`d ∈ X ∩ ⋃D`" is "`d ∈ X ∩ D`". `Col(ω, λ)` is `Col(ω, <λ)` where `H` is chosen, and so it is in the definition of `ψ` after Theorem 8.15. "Every set of reals is weakly homogeneously Suslin", and the corresponding sentences in Section 8, are about the sets of reals in `L(ℝ)`.
- Definition 8.1: `μ_i` in the last display is `μ_j`, `μ₀` is the trivial ultrafilter on `{∅}`, and the classes for `k_{i₀,i₁}` are taken with respect to `μ_{i₀}` and `μ_{i₁}`.
- Definition 8.6: "`ℵ₁`-homogeneously" and "`γ`-homogeneously" in the last two sentences are "weakly homogeneously".
- After Theorem 8.15: `ϕ(y)` stands for the binary formula, and `<δ` is `<λ` in the last two sentences: in the second "`<δ`-universally Baire", and twice in "each such set is `<δ`-universally Baire, and thus `<δ`-homogeneously Suslin".

## 4. Missing hypotheses

| Where | Missing hypothesis | Counterexample without it | In the formalization |
| --- | --- | --- | --- |
| Remarks 1.7 and 1.9, Exercise 1.13, for `ℚ^κ` with `κ` uncountable | `[Z]^κ ∈ G` for a set `Z` of size `κ` (E2) | [`remark1_7_false_of_isComplJonsson`](../../Larson2012/CompletelyJonsson/SmallTraces.lean#L120) | `MeetsSize G` |
| Lemma 1.16, second part, and Exercise 1.19, for `κ` uncountable | `[κ⁺]^κ ∈ G` (E2) | [`lemma1_16_size_false_of_isComplJonsson`](../../Larson2012/CompletelyJonsson/SmallTraces.lean#L183) | [`lemma1_16_size`](../../Larson2012/StationaryTower/CriticalPoints.lean#L78), [`exercise1_19`](../../Larson2012/StationaryTower/CriticalPoints.lean#L128) |
| Exercises 2.9 and 2.10, for `κ` uncountable | conditions below `[V_{β+1}]^κ` and antichains below `[λ]^λ` (E10, E11) | in some models `L[U]` for Exercise 2.9 (not formalized) | [`exercise2_9_size`](../../Larson2012/CompletelyJonsson/Antichains.lean#L569), [`exercise2_10_size`](../../Larson2012/CompletelyJonsson/Antichains.lean#L793) |
| Exercise 1.14 | `λ` regular (E6) | [`exercise1_14_stat_false`](../../Larson2012/StationaryTower/CardinalConditions.lean#L123) | [`exercise1_14_stat_iff`](../../Larson2012/StationaryTower/CardinalConditions.lean#L86) |
| Remark 2.2 | `⋃ a` and `λ` infinite (E8) | [`remark2_2_le_false_of_finite`](../../Larson2012/CompletelyJonsson/Basic.lean#L102), [`remark2_2_eq_false_of_finite`](../../Larson2012/CompletelyJonsson/Basic.lean#L177) | [`remark2_2_le`](../../Larson2012/CompletelyJonsson/Basic.lean#L89), [`remark2_2_eq`](../../Larson2012/CompletelyJonsson/Basic.lean#L143) |
| Lemma 3.8, Exercises 3.9 and 3.13 | `λ < κ`, and `χ < λ` for `ℚ^χ_{<κ}` (E14) | none needed: the set `c` of the proof is not a condition otherwise | [`lemma3_8`](../../Larson2012/Wellfoundedness/Closure.lean#L51), [`exercise3_9`](../../Larson2012/Wellfoundedness/Closure.lean#L67) |
| Exercise 3.12 | fewer than `δ` many antichains (E17) | [`exercise3_12_false`](../../Larson2012/Wellfoundedness/Closure.lean#L172) | [`exercise3_12`](../../Larson2012/Wellfoundedness/Closure.lean#L161) |
| Remark 4.3 | `P` infinite (E20) | [`remark4_3_false_of_finite`](../../Larson2012/ForcingApplications/Factors.lean#L597) | [`remark4_3_name`](../../Larson2012/ForcingApplications/Factors.lean#L545) |
| Exercise 6.3 | `P` without atoms (E24) | [`exercise6_3_false_of_atoms`](../../Larson2012/ChangModel/Absoluteness.lean#L209) | [`exercise6_3`](../../Larson2012/ChangModel/Absoluteness.lean#L203) |
| Theorem 8.9 | `A` is `δ⁺`-weakly homogeneously Suslin (E29) | one Woodin cardinal does not give projective determinacy (not formalized) | [`theorem8_9`](../../Larson2012/HomogeneousSets/Determinacy.lean#L47) |

The degenerate cases are in E31.

## 5. Redundant hypotheses

The Lean statements leave out these hypotheses of the paper, because the proofs do not use them.

| Result | Hypothesis that is not needed | Lean |
| --- | --- | --- |
| Lemma 1.3(3) | `κ ≤ \|X\|` | [`lemma1_3_3`](../../Larson2012/StationaryTower/StationarySets.lean#L213) |
| Example 2.8 | `κ < α`, and `δ` is a cardinal | [`example2_8`](../../Larson2012/CompletelyJonsson/Antichains.lean#L211) |
| Exercise 2.10, the equivalence of `a` with its lift | `δ` is strongly inaccessible | [`exercise2_10_equiv`](../../Larson2012/CompletelyJonsson/Antichains.lean#L679) |
| Exercise 1.13 | `β ≤ δ` | [`exercise1_13_full`](../../Larson2012/StationaryTower/GenericEmbedding.lean#L196) |
| Exercise 3.7 | `α` has uncountable cofinality | [`exercise3_7`](../../Larson2012/Wellfoundedness/SemiProper.lean#L1109) |
| Lemma 3.8 and Exercise 3.9 | `κ` is strongly inaccessible | [`lemma3_8`](../../Larson2012/Wellfoundedness/Closure.lean#L51), [`exercise3_9`](../../Larson2012/Wellfoundedness/Closure.lean#L67) |
| Exercise 3.9 | `γ ≤ χ`; any ordinal `γ < κ` will do | [`exercise3_9`](../../Larson2012/Wellfoundedness/Closure.lean#L67) |
| Exercise 3.13 | the length of the sequences is `χ`; any ordinal `γ < δ` will do | [`exercise3_13_closed`](../../Larson2012/Wellfoundedness/Closure.lean#L250) |
| Example 4.7 | the ultrafilter is normal | [`example4_7`](../../Larson2012/ForcingApplications/Examples.lean#L480), [`example4_7_iteration`](../../Larson2012/ForcingApplications/Examples.lean#L430) |
| Remark 5.4 | `α < β` | [`remark5_4`](../../Larson2012/Factoring/Factoring.lean#L684) |
| Theorem 8.15 | `δ` is a Woodin cardinal; that it is strongly inaccessible is enough. The statement keeps the hypothesis | [`theorem8_15`](../../Larson2012/HomogeneousSets/TreeProduction.lean#L58), [`exists_trees_of_correct`](../../Larson2012/External/Woodin/TreeProduction.lean#L309) |

Exercise 3.2 asks for a predense set that is not semi-proper, and assumes that there is an antichain of a certain kind. The proof does not use the antichain. The Lean statement keeps it, because the exercise is about it ([`exercise3_2`](../../Larson2012/Wellfoundedness/SemiProper.lean#L201)).

## 6. How the formalization reads the paper

- **The universe.** `V` is a type with a binary relation that satisfies the axioms of ZFC (`IsZFC V`). It need not be wellfounded. All notions of the paper are notions of `V`.
- **Generic filters.** A generic filter is a filter that meets the dense sets of `V`, and its extension is built from names (`G.Ext`). Such filters exist over countable models ([`main_exists_gen`](../../Larson2012/MainResults.lean#L83)). Statements about the existence of a forcing extension, and the statements on universally Baire sets and on determinacy that are proved from them, are for countable `V`. A first-order statement that holds in all countable models of ZFC is a theorem of ZFC. Remark 6.4 and the determinacy of `L(ℝ)` are also proved for all models ([`main_remark6_4`](../../Larson2012/MainResults.lean#L336), [`main_sec7_ad`](../../Larson2012/MainResults.lean#L438)).
- **Generic ultrapowers.** `Ult(V, G)` can be ill-founded, as in the paper. The critical point of `j` is the least ordinal `κ` such that the predecessors of `j(κ)` are not exactly the `j(β)` with `β < κ`. When the paper identifies the wellfounded part with its collapse, the Lean statements name the element (`wf G x`) or a collapse map (`IsCollOf G π`).
- **Clubs and stationary sets** are those of Definition 1.1, given by functions from finite sequences, for `P(X)`, `[X]^κ` and `[X]^{<κ}` with `X` nonempty. The library SetModel has other forms, which are connected by lemmas ([`isDenseEmb_towF_towerQ`](../../Larson2012/External/Woodin/CountableTower.lean#L121) for the countable tower).
- **`S ∈ G`** for a set `S` of subsets of `X` means that `S ∈ G` and `⋃ S = X` (`OnLevel G X S`), the filter `G_X` of Remark 1.9 (E1).
- **The size-`κ` towers.** The cardinal `κ` is infinite. The condition that `[Z]^κ ∈ G` for a set `Z` of size `κ` (`MeetsSize G`) is needed for some results with an uncountable `κ` (Section 4).
- **Classes.** `L(X)` is the class `InL X`, and the Chang model is the union of the classes `L(β^ω)` for the ordinals `β` ([`InChang`](../../palomar/Larson2012/Challenge.lean#L671)). Elementary equivalence and elementary embeddings of class models are those of first-order structures.
- **Large cardinals.** Woodin and supercompact cardinals are given by embeddings `j : V_μ → M` of sets, the definition of the library, and strongly compact cardinals by the extension of filters to ultrafilters.
- **Theories.** A theory `T`, as in Theorem 4.5, is a subset of `V_ω`: a set of codes of sentences.
- **Sets of reals.** The reals are the elements of `ω^ω`. Lebesgue measurability is stated for subsets of `2^ω`: clopen sets approximate the set up to an arbitrarily small outer measure. Nothing is lost: binary expansion maps `2^ω` to `[0, 1]`, is injective outside a countable set and preserves the measure.
- **The sharp.** `A^#` is a set of codes of formulas with constants for the elements of `A` and for indiscernibles, and `Γ(A^#, α)` is its model generated by `α` indiscernibles. The indiscernibles are remarkable (E26). In the paper `A^#` is a subset of `A`, by a coding of the sentences that is not described. The second fact, on the `Δ₀` formula, is proved for sets of sentences ([`sec7_delta0`](../../Larson2012/Sharps/Basic.lean#L234)) and for sets of codes ([`sec7_delta0_coded`](../../Larson2012/Sharps/Basic.lean#L264)). The bounded quantifiers of the formula range also over `V_ω`, the finite sequences of constants and an enumeration of `V_ω`, because no real is an element of a real, so that the digits of the reals are not visible in the structure `⟨A, {B}, ∈⟩`. The wellfoundedness of `Γ(B, α)` is that of the relation `∈` that `B` defines on terms.
- **Forcing equivalence** of two partial orders means that both have a dense embedding into one partial order ([`ForcEquiv`](../../Larson2012/ForcingApplications/Defs.lean#L43)).

Corrected statements are listed with their E-items in Section 3, and missing hypotheses in Section 4.

## 7. Departures from the paper's proofs

| Result | The paper's argument | The formalization's | Why it is necessary | E-item |
| --- | --- | --- | --- | --- |
| Lemma 1.11(3) | the identity on `[⋃ a]^κ` represents `j[⋃ a]` | `Y ↦ ⋃ a ∩ Y` on some `b ∈ G` | `[⋃ a]^κ` need not be in `G` | E3 |
| Lemma 1.11(4) | the `X` with `j[X] ∈ j(X)` | the conditions `X` with `j[⋃ X] ∈ j(X)` | the printed relation is wrong | E3 |
| Lemma 1.16, first part | Lemma 1.11(3) for the condition `λ` | Lemma 1.11(3) for the subsets of `P(λ)` | a singular `λ` is not a condition | E6 |
| Lemma 1.17 | `γ > \|⋃ a\|` | `γ > \|V_ρ\|` | `b ≤ a` fails otherwise | E7 |
| Example 2.8 | end-extension for one `λ` | iteration for the least bad `λ`, which stops by Fodor's lemma; the level `λ + 1` | gap; `λ⁺ < α` can fail | E9 |
| Exercise 2.10 | the largest element of `C` below `κ` | a bound of `C ∩ κ` | it need not exist | E11 |
| Lemma 3.8 | `a ∈ V_λ` by Exercise 3.7 | the sets `D_α` cut to conditions of large rank; a common bound of the sizes at limit steps | Exercise 3.7 is false; gap | E13, E14 |
| Theorem 3.10 | `j : V → M` with `j(δ) = δ` | `j : V_μ → M`, with the images of `f↾λ` and `D_ξ ∩ V_λ` | classes: a Woodin cardinal is defined by embeddings of sets | E15 |
| Corollary 3.11 | a `λ` from Theorem 3.10 for `γ` many sets | the `λ` is taken above `γ` | Theorem 3.10 does not exclude `λ ≤ γ` | E16 |
| Exercise 3.13 | Exercise 3.12 for `χ` many antichains gives `j(χ⁺) = δ` | for `μ` many, where `j(χ)` injects into `μ < δ` | `j(χ) > χ` is possible | E18 |
| Exercise 3.13 | `V_δ^M = V_δ^{V[G]}` | the sets of hereditary size less than `δ` | the printed equation is false | E18 |
| Exercise 3.15 | the hint as printed | the hint with `X ≺ V_η^M`, `Y = X ∩ V_{κ+1}` and the parameters in `X` | the printed conditions do not fit together | E19 |
| Remark 4.3 | Remark 4.1 for complete Boolean algebras | the same argument for the regular open algebra of `Q` and the partial order `P` | the name is to be a `P`-name | E20 |
| Remark 4.3, the towers | Exercise 1.20 or 1.13 | the argument of 1.20 for `P(P)` | they do not cover `α ≤ ω₁` | E20 |
| Theorem 4.5 | Remark 4.3 for `Q` | for `Q × ω` | `Q` can be finite | E20 |
| Lemma 5.1 | `ξ > ξ_j` for `j < i`, and Theorem 3.10 | `ξ_{i+1}` above all `ξ_j`, `j ≤ i`, and Exercise 3.13 for `ℚ_{<δ}` | item (4) can fail; the sets are predense in `ℚ_{<δ}` | E21 |
| Exercise 6.3 | a tree of conditions | a tree of regular open sets | the last step needs a separative order | E24 |
| Lemma 8.4 | `⋂_{n≥i} {σ↾i : σ ∈ A_n}` | `{σ : σ↾j ∈ A_j for all j ≤ i}` | not closed under restriction | E28 |

Smaller differences, where the printed step is correct, are in the docstrings and in [`route_differences.tsv`](route_differences.tsv).

## 8. What each result depends on

The table is generated by [`scripts/Audit.lean`](../../scripts/Audit.lean). The last column lists the theorems of `External/` that a proof uses. The route check ([`scripts/route_check.py`](../../scripts/route_check.py)) compares the results that each proof uses with those that the paper's proof cites. The differences are recorded in [`route_differences.tsv`](route_differences.tsv), each with its reason.

| Result | Lean | Results from prior work used |
| --- | --- | --- |
| After Definition 1.1 (rem:club-union) | [`Larson2012.club_sUnion`](../../Larson2012/StationaryTower/StationarySets.lean#L28) | – |
| After Definition 1.1 (rem:stat-union) | [`Larson2012.stat_sUnion`](../../Larson2012/StationaryTower/StationarySets.lean#L36) | – |
| Remark 1.2 (rem:1.2) | [`Larson2012.remark1_2`](../../Larson2012/StationaryTower/StationarySets.lean#L49) | – |
| Remark 1.2 (rem:1.2) | [`Larson2012.remark1_2_mem`](../../Larson2012/StationaryTower/StationarySets.lean#L61) | – |
| Lemma 1.3(1) (lem:1.3.1) | [`Larson2012.lemma1_3_1`](../../Larson2012/StationaryTower/StationarySets.lean#L178) | – |
| Lemma 1.3(2) (lem:1.3.2) | [`Larson2012.lemma1_3_2`](../../Larson2012/StationaryTower/StationarySets.lean#L200) | – |
| Lemma 1.3(3) (lem:1.3.3) | [`Larson2012.lemma1_3_3`](../../Larson2012/StationaryTower/StationarySets.lean#L213) | – |
| Lemma 1.3(3) (lem:1.3.3) | [`Larson2012.lemma1_3_3_false_of_finite`](../../Larson2012/StationaryTower/StationarySets.lean#L227) | – |
| The argument of the upward parts of Lemma 1.3 (lem:1.3.4) | [`Larson2012.exists_closedSeq_lift`](../../Larson2012/StationaryTower/StationarySets.lean#L139) | – |
| Lemma 1.3(4) (lem:1.3.4) | [`Larson2012.lemma1_3_4`](../../Larson2012/StationaryTower/StationarySets.lean#L296) | – |
| Lemma 1.4 (lem:1.4) | [`Larson2012.lemma1_4`](../../Larson2012/StationaryTower/StationarySets.lean#L318) | – |
| Definition 1.5 (def:1.5) | [`Larson2012.definition1_5_order`](../../Larson2012/StationaryTower/StationarySets.lean#L364) | – |
| After Definition 1.5 (rem:1.5-glb) | [`Larson2012.definition1_5_glb`](../../Larson2012/StationaryTower/StationarySets.lean#L378) | – |
| Definition 1.6 (def:1.6-ult) | [`Larson2012.definition1_6_ult`](../../Larson2012/StationaryTower/GenericUltrapower.lean#L41) | – |
| Definition 1.6 (def:1.6-ult) | [`Larson2012.definition1_6_false_literal`](../../Larson2012/StationaryTower/GenericUltrapower.lean#L61) | – |
| Remark 1.7 (rem:1.7) | [`Larson2012.remark1_7_full`](../../Larson2012/StationaryTower/GenericUltrapower.lean#L106) | – |
| Remark 1.7 (rem:1.7) | [`Larson2012.remark1_7_size`](../../Larson2012/StationaryTower/GenericUltrapower.lean#L143) | – |
| Remark 1.7 (rem:1.7) | [`Larson2012.remark1_7_functions`](../../Larson2012/StationaryTower/GenericUltrapower.lean#L186) | – |
| Remark 1.7 (rem:1.7) | [`Larson2012.remark1_7_false_of_chang`](../../Larson2012/StationaryTower/GenericUltrapower.lean#L416) | – |
| Lemma 1.8 (lem:1.8) | [`Larson2012.lemma1_8`](../../Larson2012/StationaryTower/GenericUltrapower.lean#L194) | – |
| Part of (rem:1.9) | [`Larson2012.ufAt`](../../Larson2012/StationaryTower/GenericUltrapower.lean#L207) | – |
| Part of (rem:1.9) | [`Larson2012.remark1_9_ultrafilter`](../../Larson2012/StationaryTower/GenericUltrapower.lean#L228) | – |
| Part of (rem:1.9-maps) | [`Larson2012.remark1_9_maps`](../../Larson2012/StationaryTower/GenericUltrapower.lean#L332) | – |
| Remark 1.9 (rem:1.9-limit) | [`Larson2012.remark1_9_limit`](../../Larson2012/StationaryTower/GenericUltrapower.lean#L357) | – |
| Remark 1.9 (rem:1.9-generic) | [`Larson2012.remark1_9_not_generic`](../../Larson2012/StationaryTower/NotGeneric.lean#L293) | – |
| Remark 1.9 (rem:1.9-generic) | [`Larson2012.remark1_9_not_generic_add_omega`](../../Larson2012/StationaryTower/NotGeneric.lean#L345) | – |
| Remark 1.10 (rem:1.10) | [`Larson2012.remark1_10_stat`](../../Larson2012/StationaryTower/GenericUltrapower.lean#L364) | – |
| Remark 1.10 (rem:1.10-principal) | [`Larson2012.remark1_10_principal`](../../Larson2012/StationaryTower/GenericUltrapower.lean#L372) | – |
| Lemma 1.11(1) (lem:1.11.1) | [`Larson2012.lemma1_11_1`](../../Larson2012/StationaryTower/GenericEmbedding.lean#L25) | – |
| Lemma 1.11(1) (lem:1.11.1) | [`Larson2012.lemma1_11_1_im`](../../Larson2012/StationaryTower/GenericEmbedding.lean#L30) | – |
| The elements of `im G X` (lem:1.11.1) | [`Larson2012.mem_im`](../../Larson2012/StationaryTower/WellfoundedPart.lean#L249) | – |
| Part of (lem:1.11.1) | [`Larson2012.im_eq`](../../Larson2012/StationaryTower/WellfoundedPart.lean#L202) | – |
| Part of (lem:1.11.1) | [`Larson2012.mem_cl_inter`](../../Larson2012/StationaryTower/WellfoundedPart.lean#L219) | – |
| Proof of Lemma 1.11(2) (lem:1.11.2-collapse) | [`Larson2012.lemma1_11_2_collapse`](../../Larson2012/StationaryTower/GenericEmbedding.lean#L45) | – |
| Part of (lem:1.11.2-collapse) | [`Larson2012.wf_eq`](../../Larson2012/StationaryTower/WellfoundedPart.lean#L301) | – |
| Part of (lem:1.11.2-collapse) | [`Larson2012.col_im`](../../Larson2012/StationaryTower/WellfoundedPart.lean#L426) | – |
| Part of (lem:1.11.2-collapse) | [`Larson2012.ot_im_of_isTrans`](../../Larson2012/StationaryTower/WellfoundedPart.lean#L482) | – |
| Lemma 1.11(2) (lem:1.11.2) | [`Larson2012.lemma1_11_2`](../../Larson2012/StationaryTower/GenericEmbedding.lean#L39) | – |
| Part of (lem:1.11.2) | [`Larson2012.wfEmb`](../../Larson2012/StationaryTower/WellfoundedPart.lean#L354) | – |
| Lemma 1.11(3) (lem:1.11.3) | [`Larson2012.lemma1_11_3`](../../Larson2012/StationaryTower/GenericEmbedding.lean#L56) | – |
| Proof of Lemma 1.11(4) (lem:1.11.4-restrict) | [`Larson2012.lemma1_11_4_restrict`](../../Larson2012/StationaryTower/GenericEmbedding.lean#L83) | – |
| Part of (lem:1.11.4-restrict) | [`Larson2012.exists_j_restrict`](../../Larson2012/StationaryTower/WellfoundedPart.lean#L605) | – |
| Lemma 1.11(4) (lem:1.11.4) | [`Larson2012.lemma1_11_4`](../../Larson2012/StationaryTower/GenericEmbedding.lean#L92) | – |
| Remark 1.12 (rem:1.12) | [`Larson2012.remark1_12_wf`](../../Larson2012/StationaryTower/GenericEmbedding.lean#L136) | – |
| Remark 1.12 (rem:1.12) | [`Larson2012.remark1_12_transitive`](../../Larson2012/StationaryTower/GenericEmbedding.lean#L143) | – |
| Part of (rem:1.12) | [`Larson2012.wf_ot_eq_cl`](../../Larson2012/StationaryTower/WellfoundedPart.lean#L489) | – |
| Part of (rem:1.12) | [`Larson2012.wf_eq_cl_col`](../../Larson2012/StationaryTower/WellfoundedPart.lean#L507) | – |
| Remark 1.12 (rem:1.12-form) | [`Larson2012.remark1_12_form`](../../Larson2012/StationaryTower/GenericEmbedding.lean#L151) | – |
| Exercise 1.13 (ex:1.13) | [`Larson2012.exercise1_13_full`](../../Larson2012/StationaryTower/GenericEmbedding.lean#L196) | – |
| Exercise 1.13 (ex:1.13) | [`Larson2012.exercise1_13_false_literal`](../../Larson2012/StationaryTower/GenericEmbedding.lean#L209) | – |
| Exercise 1.13 (ex:1.13) | [`Larson2012.exercise1_13_size`](../../Larson2012/StationaryTower/GenericEmbedding.lean#L250) | – |
| Part of (ex:1.13) | [`Larson2012.j_wf_iff_onLevel`](../../Larson2012/StationaryTower/GenericEmbedding.lean#L181) | – |
| Exercise 1.13 (ex:1.13-succ) | [`Larson2012.exercise1_13_succ`](../../Larson2012/StationaryTower/GenericEmbedding.lean#L268) | – |
| Exercise 1.14 (ex:1.14-stat) | [`Larson2012.exercise1_14_stat_iff`](../../Larson2012/StationaryTower/CardinalConditions.lean#L86) | – |
| Exercise 1.14 (ex:1.14-stat) | [`Larson2012.exercise1_14_stat_false`](../../Larson2012/StationaryTower/CardinalConditions.lean#L123) | – |
| Exercise 1.14 (ex:1.14-club) | [`Larson2012.exercise1_14_not_club`](../../Larson2012/StationaryTower/CardinalConditions.lean#L166) | – |
| Exercise 1.14 (ex:1.14-club) | [`Larson2012.exercise1_14_club`](../../Larson2012/StationaryTower/CardinalConditions.lean#L215) | – |
| Exercise 1.14 (ex:1.14-size) | [`Larson2012.exercise1_14_size`](../../Larson2012/StationaryTower/CardinalConditions.lean#L251) | – |
| Remark 1.15 (rem:1.15) | [`Larson2012.remark1_15`](../../Larson2012/StationaryTower/CardinalConditions.lean#L319) | – |
| Remark 1.15 (rem:1.15-forces) | [`Larson2012.remark1_15_forces`](../../Larson2012/StationaryTower/CriticalPoints.lean#L28) | – |
| Lemma 1.16 (lem:1.16) | [`Larson2012.lemma1_16_full`](../../Larson2012/StationaryTower/CriticalPoints.lean#L56) | – |
| Lemma 1.16 (lem:1.16) | [`Larson2012.lemma1_16_size`](../../Larson2012/StationaryTower/CriticalPoints.lean#L78) | – |
| Before Lemma 1.17 (def:beth) | [`Larson2012.beth_spec`](../../Larson2012/StationaryTower/CardinalConditions.lean#L346) | – |
| Before Lemma 1.17 (rem:beth-card) | [`Larson2012.card_Vs_omegaAdd`](../../Larson2012/StationaryTower/CardinalConditions.lean#L353) | – |
| Before Lemma 1.17 (rem:beth-fixed) | [`Larson2012.isBethFixed_iff`](../../Larson2012/StationaryTower/CardinalConditions.lean#L388) | – |
| Lemma 1.17 (lem:1.17) | [`Larson2012.lemma1_17`](../../Larson2012/StationaryTower/CriticalPoints.lean#L90) | – |
| Exercise 1.18 (ex:1.18) | [`Larson2012.exercise1_18`](../../Larson2012/StationaryTower/CriticalPoints.lean#L107) | – |
| Exercise 1.19 (ex:1.19) | [`Larson2012.exercise1_19`](../../Larson2012/StationaryTower/CriticalPoints.lean#L128) | – |
| Exercise 1.20 (ex:1.20) | [`Larson2012.exercise1_20`](../../Larson2012/StationaryTower/CriticalPoints.lean#L149) | – |
| Part of (ex:1.20) | [`Larson2012.gen_countable`](../../Larson2012/ForcingApplications/Factors.lean#L643) | – |
| Exercise 1.21 (ex:1.21) | [`Larson2012.exercise1_21`](../../Larson2012/StationaryTower/CriticalPoints.lean#L220) | – |
| Remark 1.22 (rem:1.22) | [`Larson2012.remark1_22`](../../Larson2012/StationaryTower/CriticalPoints.lean#L284) | – |
| Extra Credit 1.23 (q:1.23) | [`Larson2012.extraCredit1_23`](../../Larson2012/StationaryTower/CriticalPoints.lean#L310) | – |
| Remark 2.2 (rem:2.2-le) | [`Larson2012.remark2_2_le`](../../Larson2012/CompletelyJonsson/Basic.lean#L89) | – |
| Remark 2.2 (rem:2.2-le) | [`Larson2012.remark2_2_le_omega`](../../Larson2012/CompletelyJonsson/Basic.lean#L95) | – |
| Remark 2.2 (rem:2.2-le) | [`Larson2012.remark2_2_le_false_of_finite`](../../Larson2012/CompletelyJonsson/Basic.lean#L102) | – |
| Remark 2.2 (rem:2.2-eq) | [`Larson2012.remark2_2_eq`](../../Larson2012/CompletelyJonsson/Basic.lean#L143) | – |
| Remark 2.2 (rem:2.2-eq) | [`Larson2012.remark2_2_eq_false_of_finite`](../../Larson2012/CompletelyJonsson/Basic.lean#L177) | – |
| Remark 2.2 (rem:2.2-local) | [`Larson2012.remark2_2_local`](../../Larson2012/CompletelyJonsson/Basic.lean#L204) | – |
| Remark 2.2 (rem:2.2-local) | [`Larson2012.rJonsson_iff`](../../Larson2012/CompletelyJonsson/LocalFormula.lean#L486) | – |
| Remark 2.2 (rem:2.2-local) | [`Larson2012.exists_jonssonFormula`](../../Larson2012/CompletelyJonsson/LocalFormula.lean#L532) | – |
| Exercise 2.3 (ex:2.3) | [`Larson2012.exercise2_3`](../../Larson2012/CompletelyJonsson/Basic.lean#L225) | – |
| Exercise 2.3 (ex:2.3-cof) | [`Larson2012.exercise2_3_cof`](../../Larson2012/CompletelyJonsson/Basic.lean#L271) | [`Larson2012.IsExtendable.exists_endExt_size`](../../Larson2012/External/Presat/EndExtension.lean#L649) |
| Theorem 2.4 (thm:2.4) | [`Larson2012.isComplJonsson_of_isMeasurable`](../../Larson2012/CompletelyJonsson/Basic.lean#L361) | [`Larson2012.IsExtendable.exists_endExt_size`](../../Larson2012/External/Presat/EndExtension.lean#L649) |
| Theorem 2.4 (thm:2.4) | [`Larson2012.IsMeasOn.ae_isComplJonsson`](../../Larson2012/CompletelyJonsson/Basic.lean#L393) | [`Larson2012.IsExtendable.exists_endExt_size`](../../Larson2012/External/Presat/EndExtension.lean#L649), [`Larson2012.IsMeasOn.ae_diag`](../../Larson2012/External/Presat/NormalMeasure.lean#L141) |
| Theorem 2.4 (thm:2.4) | [`Larson2012.theorem2_4`](../../Larson2012/CompletelyJonsson/Basic.lean#L467) | [`Larson2012.IsExtendable.exists_endExt_size`](../../Larson2012/External/Presat/EndExtension.lean#L649), [`Larson2012.IsMeasOn.exists_isNormalOn`](../../Larson2012/External/Presat/NormalMeasure.lean#L62), [`Larson2012.IsMeasOn.ae_diag`](../../Larson2012/External/Presat/NormalMeasure.lean#L141) |
| Theorem 2.5 (thm:2.5) | [`Larson2012.theorem2_5`](../../Larson2012/CompletelyJonsson/Basic.lean#L509) | – |
| Theorem 2.5 (thm:2.5-reg) | [`Larson2012.theorem2_5_reg`](../../Larson2012/CompletelyJonsson/Basic.lean#L541) | – |
| Remark 2.6 (rem:2.6) | [`Larson2012.remark2_6`](../../Larson2012/CompletelyJonsson/Basic.lean#L590) | – |
| Exercise 2.7 (ex:2.7) | [`Larson2012.exercise2_7`](../../Larson2012/CompletelyJonsson/Basic.lean#L725) | – |
| Example 2.8 (ex:2.8-stat) | [`Larson2012.example2_8_stat`](../../Larson2012/CompletelyJonsson/Antichains.lean#L33) | [`Larson2012.IsExtendable.exists_endExt_dl_mem_leC`](../../Larson2012/External/Presat/EndExtension.lean#L766) |
| Example 2.8 (ex:2.8-antichain) | [`Larson2012.example2_8_antichain`](../../Larson2012/CompletelyJonsson/Antichains.lean#L136) | [`Larson2012.IsExtendable.exists_endExt_dl_mem_leC`](../../Larson2012/External/Presat/EndExtension.lean#L766) |
| Example 2.8 (ex:2.8) | [`Larson2012.example2_8`](../../Larson2012/CompletelyJonsson/Antichains.lean#L211) | [`Larson2012.IsExtendable.exists_endExt_dl_mem_leC`](../../Larson2012/External/Presat/EndExtension.lean#L766) |
| Exercise 2.9 (ex:2.9) | [`Larson2012.exercise2_9`](../../Larson2012/CompletelyJonsson/Antichains.lean#L346) | – |
| Exercise 2.9 (ex:2.9) | [`Larson2012.exercise2_9_false_size`](../../Larson2012/CompletelyJonsson/Antichains.lean#L401) | – |
| Exercise 2.9 (ex:2.9) | [`Larson2012.exercise2_9_false_all`](../../Larson2012/CompletelyJonsson/Antichains.lean#L423) | – |
| Exercise 2.9 (ex:2.9) | [`Larson2012.exercise2_9_false_literal`](../../Larson2012/CompletelyJonsson/Antichains.lean#L491) | – |
| Exercise 2.9 (ex:2.9-size) | [`Larson2012.exercise2_9_size`](../../Larson2012/CompletelyJonsson/Antichains.lean#L569) | – |
| Exercise 2.9 (ex:2.9-size) | [`Larson2012.exercise2_9_countable`](../../Larson2012/CompletelyJonsson/Antichains.lean#L616) | – |
| Exercise 2.10 (ex:2.10-equiv) | [`Larson2012.exercise2_10_equiv`](../../Larson2012/CompletelyJonsson/Antichains.lean#L679) | – |
| Exercise 2.10 (ex:2.10) | [`Larson2012.exercise2_10`](../../Larson2012/CompletelyJonsson/Antichains.lean#L763) | – |
| Exercise 2.10 (ex:2.10-size) | [`Larson2012.exercise2_10_size`](../../Larson2012/CompletelyJonsson/Antichains.lean#L793) | – |
| After Definition 3.1 (rem:3.1-subset) | [`Larson2012.remark3_1_subset`](../../Larson2012/Wellfoundedness/SemiProper.lean#L27) | – |
| After Definition 3.1 (rem:3.1-size) | [`Larson2012.remark3_1_size`](../../Larson2012/Wellfoundedness/SemiProper.lean#L33) | – |
| Exercise 3.2 (ex:3.2) | [`Larson2012.exercise3_2`](../../Larson2012/Wellfoundedness/SemiProper.lean#L201) | [`Larson2012.exists_closedSeq_mutuallyStat`](../../Larson2012/External/ForemanMagidor/MutualStationarity.lean#L614) |
| Exercise 3.3 (ex:3.3) | [`Larson2012.exercise3_3`](../../Larson2012/Wellfoundedness/SemiProper.lean#L348) | – |
| Exercise 3.3 (ex:3.3-size) | [`Larson2012.exercise3_3_size`](../../Larson2012/Wellfoundedness/SemiProper.lean#L386) | – |
| Exercise 3.4 (ex:3.4) | [`Larson2012.exercise3_4`](../../Larson2012/Wellfoundedness/SemiProper.lean#L438) | – |
| Exercise 3.4 (ex:3.4-size) | [`Larson2012.exercise3_4_size`](../../Larson2012/Wellfoundedness/SemiProper.lean#L471) | – |
| Proof of Lemma 3.5 (lem:3.5-proof) | [`Larson2012.lemma3_5_values`](../../Larson2012/Wellfoundedness/SemiProper.lean#L676) | – |
| Lemma 3.5 (lem:3.5) | [`Larson2012.exists_capturesBy_sizeLt`](../../Larson2012/Wellfoundedness/CapturingChains.lean#L338) | – |
| Lemma 3.5 (lem:3.5) | [`Larson2012.lemma3_5`](../../Larson2012/Wellfoundedness/SemiProper.lean#L879) | – |
| Exercise 3.6 (ex:3.6) | [`Larson2012.exercise3_6`](../../Larson2012/Wellfoundedness/SemiProper.lean#L888) | – |
| Exercise 3.7 (ex:3.7-predense) | [`Larson2012.exercise3_7_predense`](../../Larson2012/Wellfoundedness/SemiProper.lean#L903) | – |
| Exercise 3.7 (ex:3.7-false) | [`Larson2012.exercise3_7_false`](../../Larson2012/Wellfoundedness/SemiProper.lean#L977) | – |
| Corrected form of Exercise 3.7 (ex:3.7) | [`Larson2012.exercise3_7`](../../Larson2012/Wellfoundedness/SemiProper.lean#L1109) | – |
| Corrected form of Exercise 3.7 (ex:3.7-size) | [`Larson2012.exercise3_7_size`](../../Larson2012/Wellfoundedness/SemiProper.lean#L1155) | [`Larson2012.exists_closedSeq_mutuallyStat`](../../Larson2012/External/ForemanMagidor/MutualStationarity.lean#L614) |
| Lemma 3.8 (lem:3.8) | [`Larson2012.closedUnderSeq_of_semiProper`](../../Larson2012/Wellfoundedness/ClosedSequences.lean#L289) | – |
| Lemma 3.8 (lem:3.8) | [`Larson2012.lemma3_8`](../../Larson2012/Wellfoundedness/Closure.lean#L51) | – |
| Exercise 3.9 (ex:3.9) | [`Larson2012.exercise3_9`](../../Larson2012/Wellfoundedness/Closure.lean#L67) | – |
| The embedding argument of Theorem 3.10 (thm:3.10) | [`Larson2012.exists_isMeasurable_semiProper`](../../Larson2012/Wellfoundedness/CapturingEmbeddings.lean#L946) | – |
| Theorem 3.10 (thm:3.10) | [`Larson2012.theorem3_10`](../../Larson2012/Wellfoundedness/Closure.lean#L99) | – |
| Corollary 3.11 (cor:3.11) | [`Larson2012.corollary3_11`](../../Larson2012/Wellfoundedness/Closure.lean#L121) | [`Larson2012.IsExtendable.exists_endExt_size`](../../Larson2012/External/Presat/EndExtension.lean#L649), [`Larson2012.IsMeasOn.exists_isNormalOn`](../../Larson2012/External/Presat/NormalMeasure.lean#L62), [`Larson2012.IsMeasOn.ae_diag`](../../Larson2012/External/Presat/NormalMeasure.lean#L141) |
| Proof of Corollary 3.11 (cor:3.11-inacc) | [`Larson2012.corollary3_11_inacc`](../../Larson2012/Wellfoundedness/Closure.lean#L151) | [`Larson2012.IsExtendable.exists_endExt_size`](../../Larson2012/External/Presat/EndExtension.lean#L649), [`Larson2012.IsMeasOn.exists_isNormalOn`](../../Larson2012/External/Presat/NormalMeasure.lean#L62), [`Larson2012.IsMeasOn.ae_diag`](../../Larson2012/External/Presat/NormalMeasure.lean#L141) |
| Corrected form of Exercise 3.12 (ex:3.12) | [`Larson2012.exercise3_12`](../../Larson2012/Wellfoundedness/Closure.lean#L161) | – |
| Exercise 3.12 (ex:3.12-false) | [`Larson2012.exercise3_12_false`](../../Larson2012/Wellfoundedness/Closure.lean#L172) | [`Larson2012.IsExtendable.exists_endExt_size`](../../Larson2012/External/Presat/EndExtension.lean#L649), [`Larson2012.IsMeasOn.exists_isNormalOn`](../../Larson2012/External/Presat/NormalMeasure.lean#L62), [`Larson2012.IsMeasOn.ae_diag`](../../Larson2012/External/Presat/NormalMeasure.lean#L141) |
| Exercise 3.13 (ex:3.13) | [`Larson2012.exercise3_13`](../../Larson2012/Wellfoundedness/Closure.lean#L216) | – |
| Exercise 3.13 (ex:3.13-closed) | [`Larson2012.exercise3_13_closed`](../../Larson2012/Wellfoundedness/Closure.lean#L250) | – |
| Exercise 3.13 (ex:3.13-closed) | [`Larson2012.exercise3_13_closed_false`](../../Larson2012/Wellfoundedness/Closure.lean#L268) | – |
| Exercise 3.13 (ex:3.13-antichains) | [`Larson2012.exists_sizeLt_compatSet`](../../Larson2012/Wellfoundedness/ClosedSequences.lean#L416) | – |
| Exercise 3.13 (ex:3.13-antichains) | [`Larson2012.exercise3_13_antichains`](../../Larson2012/Wellfoundedness/Closure.lean#L278) | – |
| Definition 3.14 (def:3.14) | [`Larson2012.definition3_14_iff`](../../Larson2012/Wellfoundedness/Closure.lean#L288) | – |
| Exercise 3.15 (ex:3.15) | [`Larson2012.exercise3_15`](../../Larson2012/Wellfoundedness/Closure.lean#L295) | – |
| Exercise 3.15 (ex:3.15-size) | [`Larson2012.exercise3_15_size`](../../Larson2012/Wellfoundedness/Closure.lean#L302) | – |
| After Exercise 3.15 (rem:3.15) | [`Larson2012.remark3_15`](../../Larson2012/Wellfoundedness/Closure.lean#L312) | – |
| Remark 4.1 (rem:4.1-embedding) | [`Larson2012.remark4_1_embedding`](../../Larson2012/ForcingApplications/Factors.lean#L84) | – |
| Remark 4.1 (rem:4.1-pairs) | [`Larson2012.remark4_1_pairs`](../../Larson2012/ForcingApplications/Factors.lean#L319) | – |
| Remark 4.1 (rem:4.1-pairs) | [`Larson2012.remark4_1_pairs_dense`](../../Larson2012/ForcingApplications/Factors.lean#L384) | – |
| Remark 4.1 (rem:4.1) | [`Larson2012.remark4_1`](../../Larson2012/ForcingApplications/Factors.lean#L163) | – |
| Remark 4.1 (rem:4.1) | [`Larson2012.exists_quo_iter`](../../Larson2012/ForcingApplications/QuotientNames.lean#L573) | – |
| Exercise 4.2 (ex:4.2) | [`Larson2012.exercise4_2`](../../Larson2012/ForcingApplications/Factors.lean#L473) | – |
| Remark 4.3 (rem:4.3-name) | [`Larson2012.remark4_3_name`](../../Larson2012/ForcingApplications/Factors.lean#L545) | – |
| Remark 4.3 (rem:4.3-name) | [`Larson2012.remark4_3_false_of_finite`](../../Larson2012/ForcingApplications/Factors.lean#L597) | – |
| Remark 4.3 (rem:4.3) | [`Larson2012.remark4_3`](../../Larson2012/ForcingApplications/Factors.lean#L626) | – |
| Remark 4.3 (rem:4.3-tower) | [`Larson2012.remark4_3_tower`](../../Larson2012/ForcingApplications/Factors.lean#L684) | – |
| Exercise 4.4 (ex:4.4) | [`Larson2012.exercise4_4`](../../Larson2012/ForcingApplications/Factors.lean#L742) | – |
| Exercise 4.4 (ex:4.4-illfounded) | [`Larson2012.exercise4_4_illfounded`](../../Larson2012/ForcingApplications/Factors.lean#L845) | – |
| Exercise 4.4 (ex:4.4-omega1) | [`Larson2012.exercise4_4_omega1`](../../Larson2012/ForcingApplications/Factors.lean#L864) | – |
| Proof of Theorem 4.5 (thm:4.5-image) | [`Larson2012.forces_modelsTh_image`](../../Larson2012/ForcingApplications/Examples.lean#L102) | [`Larson2012.IsExtendable.exists_endExt_size`](../../Larson2012/External/Presat/EndExtension.lean#L649), [`Larson2012.IsMeasOn.exists_isNormalOn`](../../Larson2012/External/Presat/NormalMeasure.lean#L62), [`Larson2012.IsMeasOn.ae_diag`](../../Larson2012/External/Presat/NormalMeasure.lean#L141) |
| Theorem 4.5 (thm:4.5) | [`Larson2012.theorem4_5`](../../Larson2012/ForcingApplications/Examples.lean#L175) | [`Larson2012.IsExtendable.exists_endExt_size`](../../Larson2012/External/Presat/EndExtension.lean#L649), [`Larson2012.IsMeasOn.exists_isNormalOn`](../../Larson2012/External/Presat/NormalMeasure.lean#L62), [`Larson2012.IsMeasOn.ae_diag`](../../Larson2012/External/Presat/NormalMeasure.lean#L141) |
| Example 4.6 (ex:4.6) | [`Larson2012.example4_6`](../../Larson2012/ForcingApplications/Examples.lean#L342) | – |
| Example 4.6 (ex:4.6-extension) | [`Larson2012.example4_6_extension`](../../Larson2012/ForcingApplications/Examples.lean#L356) | [`Larson2012.IsExtendable.exists_endExt_size`](../../Larson2012/External/Presat/EndExtension.lean#L649), [`Larson2012.IsMeasOn.exists_isNormalOn`](../../Larson2012/External/Presat/NormalMeasure.lean#L62), [`Larson2012.IsMeasOn.ae_diag`](../../Larson2012/External/Presat/NormalMeasure.lean#L141) |
| Example 4.7 (ex:4.7-iteration) | [`Larson2012.example4_7_iteration`](../../Larson2012/ForcingApplications/Examples.lean#L430) | [`Larson2012.IsSeed.endExt`](../../Larson2012/External/Presat/EndExtension.lean#L212), [`Larson2012.IsExtendable.cmp_seedSeq_mem_iff`](../../Larson2012/External/Presat/IteratedHull.lean#L218), [`Larson2012.IsExtendable.isIteration`](../../Larson2012/External/Presat/Iteration.lean#L195) |
| Part of (ex:4.7-iteration) | [`Larson2012.IsExtendable.inL_clp_hullChain`](../../Larson2012/External/Presat/IteratedHull.lean#L331) | [`Larson2012.IsSeed.endExt`](../../Larson2012/External/Presat/EndExtension.lean#L212), [`Larson2012.IsExtendable.cmp_seedSeq_mem_iff`](../../Larson2012/External/Presat/IteratedHull.lean#L218) |
| Part of (ex:4.7-iteration) | [`Larson2012.IsExtendable.isIteration`](../../Larson2012/External/Presat/Iteration.lean#L195) | [`Larson2012.IsSeed.endExt`](../../Larson2012/External/Presat/EndExtension.lean#L212), [`Larson2012.IsExtendable.isUltEmb`](../../Larson2012/External/Presat/Iteration.lean#L111) |
| Example 4.7 (ex:4.7) | [`Larson2012.example4_7`](../../Larson2012/ForcingApplications/Examples.lean#L480) | [`Larson2012.IsSeed.endExt`](../../Larson2012/External/Presat/EndExtension.lean#L212), [`Larson2012.IsExtendable.cmp_seedSeq_mem_iff`](../../Larson2012/External/Presat/IteratedHull.lean#L218) |
| Example 4.7 (ex:4.7-extension) | [`Larson2012.example4_7_extension`](../../Larson2012/ForcingApplications/Examples.lean#L534) | [`Larson2012.IsSeed.endExt`](../../Larson2012/External/Presat/EndExtension.lean#L212), [`Larson2012.IsExtendable.exists_endExt_size`](../../Larson2012/External/Presat/EndExtension.lean#L649), [`Larson2012.IsExtendable.cmp_seedSeq_mem_iff`](../../Larson2012/External/Presat/IteratedHull.lean#L218), [`Larson2012.IsMeasOn.exists_isNormalOn`](../../Larson2012/External/Presat/NormalMeasure.lean#L62), [`Larson2012.IsMeasOn.ae_diag`](../../Larson2012/External/Presat/NormalMeasure.lean#L141) |
| Lemma 5.1 (lem:5.1-stat) | [`Larson2012.lemma5_1_stat`](../../Larson2012/Factoring/Factoring.lean#L56) | – |
| Lemma 5.1 (lem:5.1) | [`Larson2012.lemma5_1`](../../Larson2012/Factoring/Factoring.lean#L112) | – |
| Remark 5.2 (rem:5.2) | [`Larson2012.remark5_2`](../../Larson2012/Factoring/Factoring.lean#L144) | – |
| Remark 5.2 (rem:5.2-size) | [`Larson2012.remark5_2_size_compatible`](../../Larson2012/Factoring/Factoring.lean#L185) | – |
| Remark 5.2 (rem:5.2-size) | [`Larson2012.remark5_2_size`](../../Larson2012/Factoring/Factoring.lean#L270) | – |
| Remark 5.2 (rem:5.2-size-false) | [`Larson2012.remark5_2_size_false`](../../Larson2012/Factoring/Factoring.lean#L320) | – |
| Corrected form of Exercise 5.3 (ex:5.3-countable) | [`Larson2012.exercise5_3_countable`](../../Larson2012/Factoring/Factoring.lean#L520) | – |
| Corrected form of Exercise 5.3 (ex:5.3) | [`Larson2012.exercise5_3`](../../Larson2012/Factoring/Factoring.lean#L556) | – |
| Exercise 5.3 (ex:5.3-false) | [`Larson2012.exercise5_3_false`](../../Larson2012/Factoring/Factoring.lean#L625) | [`Larson2012.IsExtendable.exists_endExt_size`](../../Larson2012/External/Presat/EndExtension.lean#L649), [`Larson2012.IsMeasOn.exists_isNormalOn`](../../Larson2012/External/Presat/NormalMeasure.lean#L62), [`Larson2012.IsMeasOn.ae_diag`](../../Larson2012/External/Presat/NormalMeasure.lean#L141) |
| Remark 5.4 (rem:5.4) | [`Larson2012.remark5_4`](../../Larson2012/Factoring/Factoring.lean#L684) | – |
| Part of (rem:5.4) | [`Larson2012.liftUlt`](../../Larson2012/ChangModel/DirectLimit.lean#L56) | – |
| Part of (sec6:zf) | [`Larson2012.chang_isZF`](../../Larson2012/ChangModel/Absoluteness.lean#L30) | – |
| Part of (sec6:closure) | [`Larson2012.chang_least`](../../Larson2012/ChangModel/Absoluteness.lean#L36) | – |
| Part of (sec6:dc) | [`Larson2012.chang_dc`](../../Larson2012/ChangModel/Absoluteness.lean#L45) | – |
| Part of (sec6:choice) | [`Larson2012.chang_not_choice`](../../Larson2012/ChangModel/Absoluteness.lean#L74) | [`Larson2012.CollapseLike.not_isZFC_chang`](../../Larson2012/External/Solovay/Definition.lean#L92) |
| Theorem 6.1 (thm:6.1) | [`Larson2012.theorem6_1`](../../Larson2012/ChangModel/Absoluteness.lean#L54) | [`Larson2012.CollapseLike.hasBP`](../../Larson2012/External/Solovay/Baire.lean#L74), [`Larson2012.CollapseLike.lebMeas`](../../Larson2012/External/Solovay/Measure.lean#L121), [`Larson2012.CollapseLike.hasPSP`](../../Larson2012/External/Solovay/PerfectSet.lean#L172) |
| Theorem 6.2 (thm:6.2-ult) | [`Larson2012.theorem6_2_ult`](../../Larson2012/ChangModel/Absoluteness.lean#L93) | – |
| Theorem 6.2 (thm:6.2-ult) | [`Larson2012.exists_sameSeq_tower`](../../Larson2012/ChangModel/TowerExtension.lean#L129) | – |
| Theorem 6.2 (thm:6.2-ext) | [`Larson2012.theorem6_2_ext`](../../Larson2012/ChangModel/Absoluteness.lean#L116) | – |
| Theorem 6.2 (thm:6.2) | [`Larson2012.theorem6_2`](../../Larson2012/ChangModel/Absoluteness.lean#L137) | – |
| Exercise 6.3 (ex:6.3) | [`Larson2012.exercise6_3`](../../Larson2012/ChangModel/Absoluteness.lean#L203) | – |
| Exercise 6.3 (ex:6.3) | [`Larson2012.exercise6_3_false_of_atoms`](../../Larson2012/ChangModel/Absoluteness.lean#L209) | – |
| Exercise 6.3 (ex:6.3) | [`Larson2012.exists_isDenseEmb_colSeq`](../../Larson2012/ChangModel/McAloon.lean#L505) | – |
| Exercise 6.3 (ex:6.3) | [`Larson2012.mcAloon`](../../Larson2012/ChangModel/McAloon.lean#L571) | – |
| Exercise 6.3 (ex:6.3) | [`Larson2012.mcAloon_false_of_atoms`](../../Larson2012/ChangModel/McAloon.lean#L578) | – |
| Remark 6.4 (rem:6.4-step) | [`Larson2012.remark6_4_step`](../../Larson2012/ChangModel/McAloon.lean#L752) | – |
| Remark 6.4 (rem:6.4-absorption) | [`Larson2012.remark6_4_absorption`](../../Larson2012/ChangModel/Absoluteness.lean#L215) | – |
| Remark 6.4 (rem:6.4-absorption) | [`Larson2012.prod_levyCol_forcEquiv`](../../Larson2012/ChangModel/McAloon.lean#L1076) | – |
| Remark 6.4 (rem:6.4) | [`Larson2012.remark6_4`](../../Larson2012/ChangModel/Absoluteness.lean#L227) | – |
| Remark 6.4 (rem:6.4-reals) | [`Larson2012.remark6_4_reals`](../../Larson2012/Sharps/Absoluteness.lean#L326) | [`Larson2012.IsExtendable.exists_endExt_size`](../../Larson2012/External/Presat/EndExtension.lean#L649), [`Larson2012.IsMeasOn.exists_isNormalOn`](../../Larson2012/External/Presat/NormalMeasure.lean#L62), [`Larson2012.IsMeasOn.ae_diag`](../../Larson2012/External/Presat/NormalMeasure.lean#L141) |
| Exercise 6.5 (ex:6.5) | [`Larson2012.exercise6_5`](../../Larson2012/ChangModel/Absoluteness.lean#L265) | – |
| Section 7 (sec7:definable) | [`Larson2012.sec7_definable`](../../Larson2012/Sharps/Basic.lean#L34) | – |
| Section 7 (sec7:od) | [`Larson2012.sec7_od`](../../Larson2012/Sharps/Basic.lean#L56) | – |
| Section 7 (sec7:models) | [`Larson2012.sec7_models`](../../Larson2012/Sharps/Basic.lean#L89) | – |
| Section 7 (sec7:unique-model) | [`Larson2012.sec7_model_unique`](../../Larson2012/Sharps/Basic.lean#L102) | – |
| Section 7 (sec7:measure) | [`Larson2012.sec7_measure`](../../Larson2012/Sharps/Basic.lean#L117) | [`Larson2012.IsMeasOn.ae_diag`](../../Larson2012/External/Presat/NormalMeasure.lean#L141) |
| Section 7 (sec7:jonsson) | [`Larson2012.sec7_jonsson`](../../Larson2012/Sharps/Basic.lean#L164) | – |
| Section 7 (sec7:unique) | [`Larson2012.sec7_unique`](../../Larson2012/Sharps/Basic.lean#L182) | – |
| Section 7 (sec7:countable) | [`Larson2012.sec7_countable`](../../Larson2012/Sharps/Basic.lean#L195) | – |
| Section 7 (sec7:delta0) | [`Larson2012.sec7_delta0`](../../Larson2012/Sharps/Basic.lean#L234) | – |
| Section 7 (sec7:delta0) | [`Larson2012.sec7_delta0_coded`](../../Larson2012/Sharps/Basic.lean#L264) | – |
| Section 7 (sec7:height) | [`Larson2012.sec7_height`](../../Larson2012/Sharps/Basic.lean#L144) | – |
| Section 7 (sec7:sets) | [`Larson2012.sec7_sets`](../../Larson2012/Sharps/Basic.lean#L298) | – |
| Section 7, first paragraph (sec7:ad) | [`Larson2012.sec7_ad`](../../Larson2012/Sharps/Determinacy.lean#L40) | [`Larson2012.IsHomSuslin.isDet`](../../Larson2012/External/Martin/HomogeneousGames.lean#L39), [`Larson2012.IsWHomSuslin.isCompl`](../../Larson2012/External/MartinSolovay/WeaklyHomogeneous.lean#L404), [`Larson2012.IsWHomSuslin.isHomSuslinLt_compl`](../../Larson2012/External/MartinSteel/Complements.lean#L573), [`Larson2012.IsExtendable.exists_endExt_size`](../../Larson2012/External/Presat/EndExtension.lean#L649), [`Larson2012.IsMeasOn.exists_isNormalOn`](../../Larson2012/External/Presat/NormalMeasure.lean#L62), [`Larson2012.IsMeasOn.ae_diag`](../../Larson2012/External/Presat/NormalMeasure.lean#L141), [`Larson2012.exists_trees_of_correct`](../../Larson2012/External/Woodin/TreeProduction.lean#L309), [`Larson2012.isWHomSuslinLt_of_complProj`](../../Larson2012/External/Woodin/WeaklyHomogeneous.lean#L529) |
| Section 7 (sec7:chang) | [`Larson2012.sec7_chang`](../../Larson2012/Sharps/Basic.lean#L343) | – |
| Part of (sec7:chang) | [`Larson2012.IsSharp.exists_chang`](../../Larson2012/Sharps/Basic.lean#L324) | – |
| Section 7 (sec7:woodin-limit) | [`Larson2012.sec7_woodinLimit`](../../Larson2012/Sharps/Absoluteness.lean#L60) | [`Larson2012.IsExtendable.exists_endExt_size`](../../Larson2012/External/Presat/EndExtension.lean#L649), [`Larson2012.IsMeasOn.exists_isNormalOn`](../../Larson2012/External/Presat/NormalMeasure.lean#L62), [`Larson2012.IsMeasOn.ae_diag`](../../Larson2012/External/Presat/NormalMeasure.lean#L141) |
| Section 7 (sec7:condition) | [`Larson2012.sec7_condition`](../../Larson2012/Sharps/Absoluteness.lean#L80) | – |
| Section 7 (sec7:limit) | [`Larson2012.sec7_limit`](../../Larson2012/Sharps/Absoluteness.lean#L112) | – |
| Section 7 (sec7:limit-wf) | [`Larson2012.sec7_limit_wf`](../../Larson2012/Sharps/Absoluteness.lean#L164) | [`Larson2012.IsExtendable.exists_endExt_size`](../../Larson2012/External/Presat/EndExtension.lean#L649), [`Larson2012.IsMeasOn.exists_isNormalOn`](../../Larson2012/External/Presat/NormalMeasure.lean#L62), [`Larson2012.IsMeasOn.ae_diag`](../../Larson2012/External/Presat/NormalMeasure.lean#L141) |
| Section 7 (sec7:limit-wf) | [`Larson2012.sec7_limit_wf_jonsson`](../../Larson2012/Sharps/Absoluteness.lean#L182) | – |
| Section 7 (sec7:symmetric) | [`Larson2012.sec7_symmetric`](../../Larson2012/Sharps/Absoluteness.lean#L133) | – |
| Section 7 (sec7:limit-sharp) | [`Larson2012.sec7_limit_sharp`](../../Larson2012/Sharps/Absoluteness.lean#L213) | [`Larson2012.IsExtendable.exists_endExt_size`](../../Larson2012/External/Presat/EndExtension.lean#L649), [`Larson2012.IsMeasOn.exists_isNormalOn`](../../Larson2012/External/Presat/NormalMeasure.lean#L62), [`Larson2012.IsMeasOn.ae_diag`](../../Larson2012/External/Presat/NormalMeasure.lean#L141) |
| Section 7 (sec7:sharp) | [`Larson2012.sec7_sharp`](../../Larson2012/Sharps/Absoluteness.lean#L312) | [`Larson2012.IsExtendable.exists_endExt_size`](../../Larson2012/External/Presat/EndExtension.lean#L649), [`Larson2012.IsMeasOn.exists_isNormalOn`](../../Larson2012/External/Presat/NormalMeasure.lean#L62), [`Larson2012.IsMeasOn.ae_diag`](../../Larson2012/External/Presat/NormalMeasure.lean#L141) |
| After Definition 8.1 (rem:8.1-zero) | [`Larson2012.definition8_1_zero`](../../Larson2012/HomogeneousSets/Towers.lean#L27) | – |
| After Definition 8.1 (rem:8.1-ultrapowers) | [`Larson2012.definition8_1_ultrapowers`](../../Larson2012/HomogeneousSets/Towers.lean#L49) | – |
| Exercise 8.3 (ex:8.3) | [`Larson2012.exercise8_3`](../../Larson2012/HomogeneousSets/Towers.lean#L190) | – |
| Lemma 8.4 (lem:8.4) | [`Larson2012.lemma8_4`](../../Larson2012/HomogeneousSets/Towers.lean#L235) | – |
| Theorem 8.7 (thm:8.7) | [`Larson2012.theorem8_7`](../../Larson2012/HomogeneousSets/Determinacy.lean#L32) | [`Larson2012.isHomSuslin_of_isCoanalytic`](../../Larson2012/External/Martin/CoanalyticSets.lean#L155) |
| Theorem 8.8 (thm:8.8) | [`Larson2012.theorem8_8`](../../Larson2012/HomogeneousSets/Determinacy.lean#L36) | [`Larson2012.IsHomSuslin.isDet`](../../Larson2012/External/Martin/HomogeneousGames.lean#L39) |
| Theorem 8.9 (thm:8.9) | [`Larson2012.theorem8_9`](../../Larson2012/HomogeneousSets/Determinacy.lean#L47) | [`Larson2012.IsWHomSuslin.isHomSuslinLt_compl`](../../Larson2012/External/MartinSteel/Complements.lean#L573) |
| Before Theorem 8.7 (rem:8.6-projective) | [`Larson2012.remark8_6_projective`](../../Larson2012/HomogeneousSets/Determinacy.lean#L69) | [`Larson2012.isHomSuslin_of_isCoanalytic`](../../Larson2012/External/Martin/CoanalyticSets.lean#L155), [`Larson2012.IsHomSuslin.isDet`](../../Larson2012/External/Martin/HomogeneousGames.lean#L39), [`Larson2012.IsWHomSuslin.isHomSuslinLt_compl`](../../Larson2012/External/MartinSteel/Complements.lean#L573) |
| Before Theorem 8.7 (rem:8.6-limit) | [`Larson2012.remark8_6_limit`](../../Larson2012/HomogeneousSets/Determinacy.lean#L79) | [`Larson2012.IsWHomSuslin.isHomSuslinLt_compl`](../../Larson2012/External/MartinSteel/Complements.lean#L573) |
| Remark 8.12 (rem:8.12) | [`Larson2012.remark8_12`](../../Larson2012/HomogeneousSets/UniversallyBaire.lean#L35) | – |
| Remark 8.12 (rem:8.12) | [`Larson2012.remark8_12_false_of_finite`](../../Larson2012/HomogeneousSets/UniversallyBaire.lean#L58) | [`Larson2012.exists_witBP_of_complProj`](../../Larson2012/External/FengMagidorWoodin/PropertyOfBaire.lean#L213) |
| Before Theorem 8.13 (rem:8.12-limit) | [`Larson2012.remark8_12_limit`](../../Larson2012/HomogeneousSets/UniversallyBaire.lean#L105) | [`Larson2012.IsWHomSuslin.isCompl`](../../Larson2012/External/MartinSolovay/WeaklyHomogeneous.lean#L404), [`Larson2012.isWHomSuslinLt_of_complProj`](../../Larson2012/External/Woodin/WeaklyHomogeneous.lean#L529) |
| Theorem 8.13 (thm:8.13) | [`Larson2012.theorem8_13`](../../Larson2012/HomogeneousSets/UniversallyBaire.lean#L79) | [`Larson2012.IsWHomSuslin.isCompl`](../../Larson2012/External/MartinSolovay/WeaklyHomogeneous.lean#L404) |
| Theorem 8.14 (thm:8.14) | [`Larson2012.theorem8_14`](../../Larson2012/HomogeneousSets/UniversallyBaire.lean#L96) | [`Larson2012.isWHomSuslinLt_of_complProj`](../../Larson2012/External/Woodin/WeaklyHomogeneous.lean#L529) |
| Before Theorem 8.15 (rem:8.15-model) | [`Larson2012.remark8_15_model`](../../Larson2012/HomogeneousSets/TreeProduction.lean#L23) | – |
| Before Theorem 8.15 (rem:8.15-generic) | [`Larson2012.remark8_15_generic`](../../Larson2012/HomogeneousSets/TreeProduction.lean#L36) | – |
| Theorem 8.15 (thm:8.15) | [`Larson2012.theorem8_15`](../../Larson2012/HomogeneousSets/TreeProduction.lean#L58) | [`Larson2012.exists_trees_of_correct`](../../Larson2012/External/Woodin/TreeProduction.lean#L309) |
| Section 8, last paragraphs (sec8:hypotheses) | [`Larson2012.sec8_hypotheses`](../../Larson2012/Sharps/Absoluteness.lean#L348) | [`Larson2012.IsExtendable.exists_endExt_size`](../../Larson2012/External/Presat/EndExtension.lean#L649), [`Larson2012.IsMeasOn.exists_isNormalOn`](../../Larson2012/External/Presat/NormalMeasure.lean#L62), [`Larson2012.IsMeasOn.ae_diag`](../../Larson2012/External/Presat/NormalMeasure.lean#L141) |
| Section 8, last paragraphs (sec8:sharp-ub) | [`Larson2012.sec8_sharp_ub`](../../Larson2012/Sharps/Absoluteness.lean#L400) | [`Larson2012.IsExtendable.exists_endExt_size`](../../Larson2012/External/Presat/EndExtension.lean#L649), [`Larson2012.IsMeasOn.exists_isNormalOn`](../../Larson2012/External/Presat/NormalMeasure.lean#L62), [`Larson2012.IsMeasOn.ae_diag`](../../Larson2012/External/Presat/NormalMeasure.lean#L141), [`Larson2012.exists_trees_of_correct`](../../Larson2012/External/Woodin/TreeProduction.lean#L309) |
| Section 8, last paragraphs (sec8:preimage) | [`Larson2012.sec8_preimage`](../../Larson2012/Sharps/Basic.lean#L311) | – |
| Section 8, last paragraphs (sec8:sets) | [`Larson2012.sec8_sets`](../../Larson2012/Sharps/Absoluteness.lean#L441) | [`Larson2012.IsWHomSuslin.isCompl`](../../Larson2012/External/MartinSolovay/WeaklyHomogeneous.lean#L404), [`Larson2012.IsWHomSuslin.isHomSuslinLt_compl`](../../Larson2012/External/MartinSteel/Complements.lean#L573), [`Larson2012.IsExtendable.exists_endExt_size`](../../Larson2012/External/Presat/EndExtension.lean#L649), [`Larson2012.IsMeasOn.exists_isNormalOn`](../../Larson2012/External/Presat/NormalMeasure.lean#L62), [`Larson2012.IsMeasOn.ae_diag`](../../Larson2012/External/Presat/NormalMeasure.lean#L141), [`Larson2012.exists_trees_of_correct`](../../Larson2012/External/Woodin/TreeProduction.lean#L309), [`Larson2012.isWHomSuslinLt_of_complProj`](../../Larson2012/External/Woodin/WeaklyHomogeneous.lean#L529) |
| Section 8, last paragraph (sec8:derived) | [`Larson2012.sec8_derived`](../../Larson2012/Sharps/Determinacy.lean#L63) | [`Larson2012.IsHomSuslin.isDet`](../../Larson2012/External/Martin/HomogeneousGames.lean#L39), [`Larson2012.IsWHomSuslin.isCompl`](../../Larson2012/External/MartinSolovay/WeaklyHomogeneous.lean#L404), [`Larson2012.IsWHomSuslin.isHomSuslinLt_compl`](../../Larson2012/External/MartinSteel/Complements.lean#L573), [`Larson2012.exists_trees_of_correct`](../../Larson2012/External/Woodin/TreeProduction.lean#L309), [`Larson2012.isWHomSuslinLt_of_complProj`](../../Larson2012/External/Woodin/WeaklyHomogeneous.lean#L529) |

## 9. Not formalized

- **The last sentences of Remark 6.4**, that a limit of Woodin cardinals with a measurable cardinal above it is enough for the invariance of the theory of the Chang model, and that this can be weakened. The paper gives no proof and no reference, and no proof was found in the literature (E25). The statement for `L(ℝ)` is formalized ([`remark6_4_reals`](../../Larson2012/Sharps/Absoluteness.lean#L326)).
- **The open question after Exercise 3.13**, whether the image of the ordinals under the embedding of `ℚ_{<δ}` depends on the generic filter (Section 11).
- **Remarks that announce uses**, such as that the results on `ℝ^#` are useful in the development of `P_max`.

## 10. The paper in the literature

The notes are not published in a journal. They are linked from the [author's page](https://paulblarson.github.io/preprints.html), without a date and without an erratum. The searches for this section were made on December 26, 2026, on arXiv, zbMATH Open, Crossref, GitHub, the Isabelle Archive of Formal Proofs, Metamath and the web. The works below are the closest ones: those on the stationary tower, on the absoluteness of the Chang model and of `L(ℝ)`, and those that correct a statement of the notes.

### Before the paper

- W. H. Woodin introduced the stationary tower. [*Supercompact cardinals, sets of reals, and weakly homogeneous trees*](https://pmc.ncbi.nlm.nih.gov/articles/PMC282022) (Proc. Natl. Acad. Sci. USA 85, 1988) shows that if there is a supercompact cardinal, then every set of reals in `L(ℝ)` is the projection of a weakly homogeneous tree.
- D. A. Martin and J. R. Steel, *A proof of projective determinacy* (J. Amer. Math. Soc. 2, 1989), derive projective determinacy from Woodin cardinals.
- S. Shelah and W. H. Woodin, *Large cardinals imply that every reasonably definable set of reals is Lebesgue measurable* (Israel J. Math. 70, 1990).
- D. R. Burke, [*Precipitous towers of normal filters*](https://arxiv.org/abs/math/9503209) (J. Symb. Log. 62, 1997), shows that a tower of normal filters of supercompact height is precipitous if each of its filters is the club filter restricted to a stationary set, and that this assumption is needed.
- P. B. Larson, [*The Stationary Tower: Notes on a Course by W. Hugh Woodin*](https://bookstore.ams.org/ULECT/32) (AMS University Lecture Series 32, 2004), is the book on the subject, by the author of the notes. This project did not have access to it. Its [errata](https://paulblarson.github.io/staterr.dvi) (2007) replace "is club in" by "contains a club in" in the definition of semi-proper sets, as in E12.
- J. R. Steel, [*The derived model theorem*](https://math.berkeley.edu/~steel/papers/dm.pdf) (Logic Colloquium 2006, 2009), contains a proof of Theorem 8.14 and of a form of Theorem 8.15. Steel's [*A stationary-tower-free proof of the derived model theorem*](https://math.berkeley.edu/~steel/papers/dm2.jul06.pdf) (Contemp. Math. 425, 2007) proves Theorem 8.14 without the tower, for trees that project to complements in all extensions by forcing of size `δ`.
- I. Neeman, [*Determinacy in L(ℝ)*](https://www.math.ucla.edu/~ineeman/detLR.pdf) (Handbook of Set Theory, 2010), proves determinacy in `L(ℝ)` from infinitely many Woodin cardinals with a measurable cardinal above them, without the stationary tower.
- R. Ketchersid, P. Larson and J. Zapletal, *Regular embeddings of the stationary tower and Woodin's Σ²₂ maximality theorem* (J. Symb. Log. 75, 2010), present Woodin's proof of the maximality theorem from a measurable Woodin cardinal, by regular embeddings of the countable tower into forcings that collapse `δ` to `ω₁`.
- P. B. Larson, [*Three days of Ω-logic*](https://paulblarson.github.io/omega_logic.pdf) (Ann. Japan Assoc. Philos. Sci. 19, 2011), is a survey by the author of the notes with many of the same results. It states Theorem 3.10 and the closure of the generic ultrapowers, and proves Exercise 3.15 and Theorems 4.5 and 8.14. It states the Martin–Steel theorem and the definition of semi-proper sets in the corrected forms of E29 and E12.

The notes do not claim new results. They select the results on the tower that lead to the absoluteness of the theory of the Chang model and to the sharp of the reals, with short proofs and exercises.

### Concurrent work

- S. Cox and M. Viale, [*Martin's Maximum and tower forcing*](https://arxiv.org/abs/1110.1584) (Israel J. Math. 197, 2013; first version October 2011), show that under forcing axioms certain towers of ideals with critical point `ω₂` are not presaturated.
- M. Viale, [*Martin's maximum revisited*](https://arxiv.org/abs/1110.1181) (Arch. Math. Logic 55, 2016; first version October 2011), relates the stationary tower to forcing axioms and shows that `MM⁺⁺` decides the `Π₂`-theory of `H_{ω₂}` for stationary set preserving forcings. It quotes the invariance of the theory of the Chang model from Larson's book, for a proper class of Woodin limits of Woodin cardinals.
- M. Viale, [*Category forcings, MM⁺⁺⁺, and generic absoluteness for the theory of strong forcing axioms*](https://arxiv.org/abs/1305.2058) (J. Amer. Math. Soc. 29, 2016; first version May 2013), proves an analogue of the results of Section 6 for `L(Ord^{ω₁})`: forcings that preserve stationary sets and `MM⁺⁺⁺` do not change its theory.

### Since the paper

- W. J. Mitchell, [*The sharp for the Chang model is small*](https://arxiv.org/abs/1705.00208) (Arch. Math. Logic 56, 2017), constructs a sharp for the Chang model, in a weaker sense than Woodin's, from a cardinal `κ` with an extender of length `κ^{+ω₁}`.
- D. Asperó and M. Viale, [*Incompatible category forcing axioms*](https://arxiv.org/abs/1805.08732) (preprint, 2018), state as Theorem 1.1, attributed to Woodin, that the theory of the Chang model with real parameters is invariant under forcing if there is a proper class of Woodin cardinals. They outline the argument and give no proof (E25).
- D. Asperó and A. Karagila, [*Dependent choice, properness, and generic absoluteness*](https://arxiv.org/abs/1806.04077) (Rev. Symb. Log. 14, 2021), prove the invariance of the theory of the Chang model over ZF + DC, if every closed unbounded class of ordinals contains a supercompact cardinal.
- Y. Matsubara and T. Usuba, [*On countable stationary towers*](https://arxiv.org/abs/2010.13043) (Springer Proc. Math. Stat. 369, 2021), derive regularity properties of the sets of reals in `L(ℝ)` from the precipitousness of countable towers of weakly compact height. In [*Countable stationary towers and reflection principles*](https://doi.org/10.1017/jsl.2026.10259) (J. Symb. Log., 2026) they obtain the precipitousness of the countable tower from a stationary reflection principle.
- G. Sargsyan, [*Negative results on precipitous ideals on ω₁*](https://arxiv.org/abs/2110.02733) (J. Symb. Log. 88, 2023), shows that extender models have no generic embeddings with critical point `ω₁` that resemble the stationary tower at the second Woodin cardinal.
- U. Ya'ar, [*Absoluteness for the theory of the inner model constructed from finitely many cofinality quantifiers*](https://arxiv.org/abs/2112.01074) (Ann. Pure Appl. Logic 175, 2024), uses the stationary tower restricted to `<μ`-closed sets to show, from a proper class of Woodin cardinals, that forcing cannot change the theory of these models.
- T. Tanno, [*Stationary tower forcing and universally Baire sets*](https://arxiv.org/abs/2312.10736) (Notre Dame J. Form. Log. 67, 2026; first version December 2023), gives conditions on stationary towers under which the sets of reals in `L(ℝ)` are universally Baire.
- F. Schlutzenberg and J. R. Steel, [*Stationary tower free homogeneously Suslin scales*](https://arxiv.org/abs/2406.02727) (preprint, 2024), give a new proof, without the stationary tower, of Steel's theorem that the `<λ`-homogeneously Suslin sets have the scale property, for `λ` a limit of Woodin cardinals.
- S. Müller and G. Sargsyan, [*Towards a generic absoluteness theorem for Chang models*](https://arxiv.org/abs/2304.07623) (Adv. Math. 476, 2025), prove, from a supercompact cardinal and a proper class of Woodin cardinals, that forcing cannot change the theory of `L(A^∞)`, where `A^∞` is the definable powerset of the class of universally Baire sets.
- T. Gappo and G. Sargsyan, [*Determinacy in the Chang model*](https://arxiv.org/abs/2302.06487) (Proc. Amer. Math. Soc. 154, 2026), show that the Chang model satisfies `AD⁺` in every set generic extension, if there is a certain hod pair with a Woodin limit of Woodin cardinals.

No erratum of the notes was found, and no work that names an error in them. The errata of the book and *Three days of Ω-logic* have the correct forms of the statements of E12 and E29.

### Formalizations

- The library [SetModel](https://github.com/vltanh/lean4-set-model) has stationary towers, their generic ultrapowers, universally Baire sets and the Martin–Steel theorem. This formalization requires it.
- [lean4-ultimate-l](https://github.com/vltanh/lean4-ultimate-l), a formalization of A. Poveda, *The failure of the Ultimate-L conjecture*, uses the same library for tower sealing. [lean-ultimate-l-measures](https://github.com/ap-in-indy/lean-ultimate-l-measures) builds on it.
- The [Lean evaluation problems](https://github.com/leanprover/lean-eval) state projective determinacy from Woodin cardinals and determinacy in `L(ℝ)` in Mathlib, without proofs. They were not used here.

No other formalization of the notes or of the stationary tower was found in Lean, Isabelle or Metamath.

## 11. What's next

### Open directions

- **The size-`κ` towers for uncountable `κ`.** Remark 1.7 fails for some generic filters, and it holds for `G` if and only if `[Z]^κ ∈ G` for some set `Z` of size `κ` (E2). Which values can `j(κ)` have for the other generic filters? Values below `α` come from stationary sets of subsets of order type `κ`, as in Remark 1.15. For `κ = ω₁` and successor cardinals these are instances of Chang's Conjecture, whose consistency is studied by M. Eskew and Y. Hayut, [*On the consistency of local and global versions of Chang's Conjecture*](https://arxiv.org/abs/1607.04904) (Trans. Amer. Math. Soc. 370, 2018).
- **Hypotheses of Theorem 6.2.** The proof uses a Woodin limit of Woodin cardinals. The invariance of the theory of the Chang model is stated in the literature for a proper class of Woodin cardinals (E25). This project did not find a written proof from that hypothesis, and did not have access to Larson's book. For the hypothesis of the last sentences of Remark 6.4 no proof was found.
- **The image of the ordinals.** The paper asks, after Exercise 3.13, whether the image of the ordinals under the embedding of `ℚ_{<δ}`, for a Woodin cardinal `δ`, is independent of the generic filter, "or whether it even can be". No answer was found in the literature. An earlier note of the author, [*Reals constructible from many countable sets of ordinals*](https://paulblarson.github.io/statcon.pdf) (2005), says in the proof of its Theorem 0.6 that `j[ω₂]` is the same for all generic filters if `u₂ = ω₂`.

The question of Extra Credit 1.23 has a positive answer: if the limit ordinal `α > ω` is not a `ℶ`-fixed point, then some condition forces that the critical point of the generic embedding is at least `α` ([`extraCredit1_23`](../../Larson2012/StationaryTower/CriticalPoints.lean#L310)).

### Simpler proofs

- **Exercise 1.20.** Normality and genericity are enough: `G` contains a condition whose elements have size `κ` and contain `κ`, and the surjections `κ → X ∩ V_β` fit together. Exercise 1.13 and Lemma 1.11 are not needed. (Lean: this is the proof of [`exercise1_20`](../../Larson2012/StationaryTower/CriticalPoints.lean#L149); the paper gives no proof.)
- **Remark 2.6.** Instead of the two sets `b₁` and `b₂`, compare the functions `Y ↦ ot(Y ∩ β)` and `Y ↦ β̄(Y ∩ V_α)`: by complete Jónssonness the first takes different values on conditions with the same trace on `V_α`.
- **Exercise 3.15.** A fine `κ`-complete ultrafilter on the subsets of `V_{κ+1}` of size less than `κ` is enough, and the argument covers strongly compact cardinals, as the paper's remark after the exercise says ([`remark3_15`](../../Larson2012/Wellfoundedness/Closure.lean#L312)).
- **Lemma 5.1.** With a countable submodel that generates the others, the bookkeeping function `π` is not needed.
- **Section 7, `(ℝ^#)^V ⊆ (ℝ^#)^{V[H]}`.** The sharp of the reals and the sharp of the symmetric reals can be compared in the collapses of two countable elementary submodels, without a generic embedding and without the limit model `N`. For the cardinal `α` above `λ` it is then enough that `α` is inaccessible and that the sets `V_{η+1}`, for `η < α`, have sharps ([`sharp_ext_of_isEMTheory`](../../Larson2012/Sharps/Hulls/Absoluteness.lean#L80)).
- **Theorem 8.14.** The paper gives no proof. Steel, *The derived model theorem*, Theorem 3.1, and Larson, *Three days of Ω-logic*, Theorem 4.7, use the generic ultrapower by the countable tower, in which the set of the images of all relevant measures is countable. This is shorter than the proof in `External/`.

### The formalization

- `Basic/` holds general facts on elementary submodels, Skolem hulls, collapses and constructible classes. They belong in the library SetModel.
- `External/` holds proofs that other formalizations can use: Martin's theorems, the Martin–Solovay trees, Solovay's theorem on the Levy collapse, and the Tree Production Lemma.
- The derived model theorem in its general form is the next step after Section 8. The formalization has the determinacy of `L(ℝ^*)` for the symmetric reals `ℝ^*` of the Levy collapse ([`sec8_derived`](../../Larson2012/Sharps/Determinacy.lean#L63)).
