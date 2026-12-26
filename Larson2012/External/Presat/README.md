# P. B. Larson: end-extensions of elementary submodels at a measurable cardinal

**Source.** P. B. Larson, *Notes on getting presaturation from collapsing a Woodin cardinal*, the "previous set of notes" of the paper.

**What the paper uses.** Theorem 1.20 of these notes: let `U` be a normal ultrafilter on `κ`, let `X ≺ V_λ` have size less than `κ` with `U ∈ X`, and let `γ ∈ ⋂ (X ∩ U)`. Then `X[γ] = {f(γ) : f ∈ X}` is an elementary submodel that
end-extends `X` below `κ`. The paper cites it for Theorem 2.4, Example 2.8 and Example 4.7.

Example 4.7 also uses, without a reference, the fact of Remark 1.21: the transitive collapse of `X[γ]` is the ultrapower of the transitive collapse of `X` by the image of `U`.

**Status: proved.** `presat_theorem1_20`, `IsExtendable.isUltEmb`.

## The Lean statements and the source

| | The source | The Lean statement |
| --- | --- | --- |
| The ultrafilter | normal | any `κ`-complete nonprincipal ultrafilter on `κ` for the end-extension (`IsSeed.endExt`); normal in `presat_theorem1_20` |
| Elementary submodels | of `V_λ` | sets closed under the Skolem functions of `V_Λ` with a choice function and a constant (`IsElem`); `IsElem.isElemSub` gives the elementary submodels of `V_Λ` |

## The proofs

1. *The end-extension* (`IsSeed.endExt`). A function of `X` with values in a set of rank less than `κ` is constant on a set of `U` in `X`, because `U` is `κ`-complete, so its value at `γ` is in `X`. This is the argument of the source.
2. *Iterations* (`IsExtendable.chain`). The hull can be repeated, with unions at limits, so that `Y ∩ κ` has a prescribed size, order type or supremum.
3. *The collapses are iterated ultrapowers* (`IsExtendable.isUltEmb`, `IsExtendable.isIteration`), for Example 4.7 of the paper. The collapse of `X[γ]` is the ultrapower of the collapse `M` of `X` by the image of `U`, formed with the functions in `M` (Remark 1.21 of the source): a set `A ∈ X` belongs to `U` if and only if `γ ∈ A`, and the elements of `X[γ]` are the values `f(γ)`, `f ∈ X`. Repeated with direct limits, this gives the iteration of `M` of length `κ`. The ultrapowers and iterations of a transitive set are defined in `Basic/SetTheory/InternalIterations.lean`, where they are shown to be unique.
4. *The iterates belong to `L(M)`* (`IsExtendable.inL_clp_hullChain`), for Example 4.7 of the paper, which states this without an argument and writes `L[M]` for the model. The iterates are computed in `L(M)` through the finite iterated measures: these measures decide the membership relation between the elements of the hulls.
