# P. B. Larson: end-extensions of elementary submodels at a measurable cardinal

**Source.** P. B. Larson, *Notes on getting presaturation from collapsing a Woodin cardinal*, the "previous set of notes" of the paper.

**What the paper uses.** Theorem 1.20 of these notes: let `U` be a normal ultrafilter on `κ`, let `X ≺ V_λ` have size less than `κ` with `U ∈ X`, and let `γ ∈ ⋂ (X ∩ U)`. Then `X[γ] = {f(γ) : f ∈ X}` is an elementary submodel that
end-extends `X` below `κ`. The paper cites it for Theorem 2.4, Example 2.8 and Example 4.7.

**Status: proved.** `presat_theorem1_20`.

## The Lean statements and the source

| | The source | The Lean statement |
| --- | --- | --- |
| The ultrafilter | normal | any `κ`-complete nonprincipal ultrafilter on `κ` for the end-extension (`IsSeed.endExt`); normal in `presat_theorem1_20` |
| Elementary submodels | of `V_λ` | sets closed under the Skolem functions of `V_Λ` with a choice function and a constant (`IsElem`); `IsElem.isElemSub` gives the elementary submodels of `V_Λ` |

## The proofs

1. *The end-extension* (`IsSeed.endExt`). A function of `X` with values in a set of rank less than `κ` is constant on a set of `U` in `X`, because `U` is `κ`-complete, so its value at `γ` is in `X`. This is the argument of the source.
2. *Iterations* (`IsExtendable.chain`). The hull can be repeated, with unions at limits, so that `Y ∩ κ` has a prescribed size, order type or supremum.
3. *The collapses of the iterated hulls* (`IsExtendable.inL_clp_hullChain`), for Example 4.7 of the paper. The iterated measures decide the membership relation between the elements of the hulls, so that the collapses belong to `L(M)` for the collapse `M` of `X`.
