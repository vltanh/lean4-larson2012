# Six lectures on the stationary tower, in Lean

[![Lean Action CI](https://github.com/formal-set-theory/lean4-larson2012/actions/workflows/lean_action_ci.yml/badge.svg)](https://github.com/formal-set-theory/lean4-larson2012/actions/workflows/lean_action_ci.yml)

A Lean 4 formalization of Paul B. Larson, [*Six lectures on the stationary tower*](https://paulblarson.github.io/toronto_tower.pdf), lecture notes dated November 19, 2012.

Woodin's stationary tower is a partial order of stationary sets. A generic filter `G` on it gives an elementary embedding `j` of the universe `V` into a generic ultrapower. If the height of the tower is a Woodin cardinal, the ultrapower is wellfounded and closed under short sequences, and `j` transfers truth between `V` and its forcing extensions. The lectures develop the tower and use it to show, under large cardinal hypotheses, that small forcing cannot change the theory of the Chang model `L(Ord^ω)` and that the sharp of the reals of `V` is contained in that of a small forcing extension, and to prove the Tree Production Lemma for universally Baire sets.

**What is proved.** Every mathematical claim of the paper, exercises, remarks and examples included, except the last sentences of Remark 6.4, for which the paper gives no proof and none was found in the literature ([report](docs/Larson2012/REPORT.md), Section 9). This includes the theorems that the paper quotes, among them Solovay's theorem on the Levy collapse, Martin's theorems on homogeneously Suslin sets, the Martin–Steel theorem and the Tree Production Lemma. The theorems are about models `V` of first-order ZFC. Where forcing extensions or universally Baire sets occur, `V` is often assumed to be countable, so that generic filters exist. A first-order statement that holds in all countable models of ZFC is a theorem of ZFC.

**Corrections.** Some statements, most of them exercises and remarks, are false as printed or need a hypothesis. They are refuted in Lean where a counterexample could be formalized, and proved in the closest correct form ([below](#what-the-audit-found)).

## Status

| Section of the paper | Formalization |
| --- | --- |
| 1. The stationary tower | proved; Remark 1.7 and its consequences for the towers of uncountable size, Lemma 1.3(3), Remark 1.12 and Exercises 1.13 and 1.14 in corrected form; the question of 1.23 answered |
| 2. Completely Jónsson cardinals | proved; Remark 2.2 and Exercises 2.9 and 2.10 in corrected form |
| 3. Wellfoundedness | proved; Exercises 3.7, 3.12 and 3.13 in corrected form |
| 4. Forcing applications | proved; Remark 4.3 for infinite partial orders |
| 5. Factoring | proved; Remark 5.2 and Exercise 5.3 in corrected form |
| 6. Absoluteness for the Chang model | proved, except the last sentences of Remark 6.4; Exercise 6.3 for partial orders without atoms |
| 7. `ℝ^#` | proved, with the facts on `A^#` that the paper takes as black boxes |
| 8. Towers of measures | proved, with the theorems that the paper quotes; Theorem 8.9 with the hypothesis of Martin and Steel; Remark 8.12 without the finite cardinals above 1 |

## Main results

The theorems marked ★ are in the Challenge, [`palomar/Larson2012/Challenge.lean`](palomar/Larson2012/Challenge.lean), which states them with every definition written out from Mathlib.

| Paper | Lean | Statement |
| --- | --- | --- |
| Theorem 2.4 ★ | [`Larson2012Challenge.theorem2_4`](palomar/Larson2012/Challenge.lean#L823) | A measurable cardinal is completely Jónsson and a limit of completely Jónsson cardinals |
| Theorem 3.10 ★ | [`Larson2012Challenge.theorem3_10`](palomar/Larson2012/Challenge.lean#L830) | If `δ` is a Woodin cardinal and `D_ξ` (`ξ < δ`) are predense in `ℙ_{<δ}`, there is a measurable `λ < δ` such that `D_ξ ∩ V_λ` is semi-proper for all `ξ < λ` |
| Corollary 3.11 ★ | [`Larson2012Challenge.corollary3_11`](palomar/Larson2012/Challenge.lean#L840) | The generic ultrapower `M` by `ℙ_{<δ}`, for a Woodin cardinal `δ`, is wellfounded and closed under sequences of length less than `δ`, with `j(δ) = δ` and `V_δ^M = V_δ^{V[G]}` |
| Theorem 4.5 ★ | [`Larson2012Challenge.theorem4_5`](palomar/Larson2012/Challenge.lean#L859) | Let `δ` be a Woodin cardinal and `0 < α < δ`. If a partial order in `V_δ` forces `V_α ⊨ T`, then for every partial order `ℚ` in `V_δ` there is an iteration `ℚ ∗ τ` that forces `V_β ⊨ T` for some `β > 0` |
| Lemma 5.1 ★ | [`Larson2012Challenge.lemma5_1`](palomar/Larson2012/Challenge.lean#L876) | If `δ` is a Woodin cardinal, the set `a` of the self-generic `X ≺ V_{δ+1}` is stationary and compatible with every element of `ℚ_{<δ}`, and a generic filter `G` on a taller tower contains `a` if and only if `G ∩ ℚ_{<δ}` is generic for `ℚ_{<δ}` |
| Theorem 6.1 (Solovay) | [`theorem6_1`](Larson2012/ChangModel/Absoluteness.lean#L54) | After forcing with `Col(ω, <κ)`, for `κ` strongly inaccessible, the sets of reals in the Chang model are Lebesgue measurable and have the perfect set property and the property of Baire |
| Theorem 6.2 ★ | [`Larson2012Challenge.theorem6_2`](palomar/Larson2012/Challenge.lean#L889) | If `δ` is a Woodin limit of Woodin cardinals, a forcing extension has an elementary embedding of the Chang model of `V` into that of an extension of `V` by `Col(ω, <δ)` |
| Remark 6.4 ★ | [`Larson2012Challenge.remark6_4`](palomar/Larson2012/Challenge.lean#L906) | Forcing of size less than such a `δ` does not change the theory of the Chang model |
| Section 7 ★ | [`Larson2012Challenge.section7_ad`](palomar/Larson2012/Challenge.lean#L915) | If there are infinitely many Woodin cardinals below a measurable cardinal, the axiom of determinacy holds in `L(ℝ)` |
| Section 7 | [`sec7_delta0`](Larson2012/Sharps/Basic.lean#L234) | For a set of reals `A = ℝ ∩ L(A)`, the sharp `A^#` is the unique theory `B` that satisfies a fixed `Δ₀` formula and whose structures `Γ(B, α)` are wellfounded for all countable `α` |
| Section 7 | [`sec7_sharp`](Larson2012/Sharps/Absoluteness.lean#L313) | If `λ` is the supremum of `ω` many Woodin cardinals and there is a Woodin or completely Jónsson cardinal above it, then `(ℝ^#)^V ⊆ (ℝ^#)^{V[H]}` for forcing of size less than `λ` |
| Theorem 8.15 ★ | [`Larson2012Challenge.theorem8_15`](palomar/Larson2012/Challenge.lean#L926) | The Tree Production Lemma |
| Section 8 | [`sec8_sets`](Larson2012/Sharps/Absoluteness.lean#L442) | Under the hypotheses of the last paragraphs, every set of reals in `L(ℝ)` is `<λ`-universally Baire and `<λ`-homogeneously Suslin |

The Challenge also has theorems that tie its definitions to known notions: generic filters and extensions exist and the extensions are unique, satisfaction in the sets of `V` agrees with Mathlib's first-order logic, `L(X)`, the Chang model and `V[r]` are least class models of ZF, and the ultrapower by the countable tower at a Woodin cardinal contains the reals of the extension.

## What the audit found

| Finding | Report |
| --- | --- |
| Remark 1.7 fails for the towers `ℚ^κ` with `κ` uncountable: the trace of a condition need not be a condition | E2 |
| Exercise 1.14: a cardinal `λ` of uncountable cofinality is stationary only if it is regular | E6 |
| Exercise 3.7 is false for the set that it defines; another set works | E13 |
| Exercise 3.12 is false for `δ` many antichains, and holds for fewer | E17 |
| Exercise 3.13: `V_δ^M = V_δ^{V[G]}` is false for the size towers | E18 |
| Remark 5.2 is false for uncountable `κ` if only the larger tower is replaced | E22 |
| Exercise 5.3 is false as printed, and holds for the countable towers | E23 |
| The last sentences of Remark 6.4 have no proof in the literature that was found | E25 |
| Section 7: for a successor ordinal `α`, the indiscernibles of `Γ(A^#, α)` are not a club | E26 |
| Theorem 8.9 needs a `δ⁺`-weakly homogeneously Suslin set | E29 |

The full list is in the [report](docs/Larson2012/REPORT.md), Sections 3 and 4. The proofs follow the paper's, with the departures in Section 7 of the report.

## Trust

- `lake build` succeeds. The only `sorry`s are the proofs of the Challenge, by design, and there is no project `axiom`.
- [`scripts/Audit.lean`](scripts/Audit.lean) checks that every declaration of the library uses only Lean's standard axioms, and lists the cited results that each theorem uses.
- [`scripts/route_check.py`](scripts/route_check.py) checks that each proof uses the results that the paper's proof cites.
- Comparator accepts the Solution, with Lean's kernel and with NanoDa.
- AI agents wrote the proofs, and other AI agents compared the statements, the proofs and the report with the paper. No person has reviewed any of them.

## Building

The project uses the Lean release in [`lean-toolchain`](lean-toolchain), Mathlib, and the package [lean4-set-model](https://github.com/formal-set-theory/lean4-set-model): set theory in models of ZF and ZFC, with definability, forcing, stationary towers, universally Baire sets and the Martin–Steel theorem. The names that begin with `SetModel.` are in that package, or extend its namespaces.

```sh
lake exe cache get
lake build
lake build SetModel
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/Larson2012/comparator.json
```

`lake build` compiles the modules of the package that the project imports. The audit reads all of them, so it needs `lake build SetModel`.

The files for the [Palomar](https://palomar-registry.org) registry are in [`palomar/Larson2012/`](palomar/Larson2012). The definitions of the Challenge are copied from the library and the package by [`scripts/make_challenge.py`](scripts/make_challenge.py).

| Directory | Contents |
| --- | --- |
| [`Larson2012/`](Larson2012) | the paper, one directory per section, with its own definitions in [`Defs.lean`](Larson2012/Defs.lean) |
| [`Larson2012/Basic/`](Larson2012/Basic) | general set theory and forcing on top of the package, with the definitions and basic facts on stationary sets, towers, generic ultrapowers, the Chang model and homogeneously Suslin sets |
| [`Larson2012/External/`](Larson2012/External) | the results that the paper quotes, by source |
| [`palomar/Larson2012/`](palomar/Larson2012) | the Challenge, the Solution and their configuration |
| [`docs/Larson2012/`](docs/Larson2012) | the report, the credits and the routes of the proofs |
| [`scripts/`](scripts) | the audit, the route check and the tools for the documents |

## Related work and credits

- The [report](docs/Larson2012/REPORT.md), Section 10, places the notes in the literature on the stationary tower, and lists other formalizations.
- The formalization was made by Claude Code at the request of The-Anh Vu-Le, with the procedure of [formalize-math-paper](https://github.com/vltanh/formalize-math-paper). [CREDITS](docs/Larson2012/CREDITS.md) has the details.
- License: [Apache-2.0](LICENSE).
