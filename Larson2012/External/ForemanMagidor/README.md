# M. Foreman and M. Magidor: mutually stationary sets

**Source.** M. Foreman and M. Magidor, *Mutually stationary sequences of sets and the non-saturation of the non-stationary ideal on P_κ(λ)*, Acta Mathematica 186 (2001), 271–300. This project did not have access to the article. The
theorem is stated as later papers quote it.

**What the formalization uses.** The paper does not cite this theorem. The proof of Exercise 3.2 uses it for sets of countable submodels. Exercise 3.7 for the tower `ℚ^ω_{<α}` needs an antichain that is not contained in a rank initial segment, and the theorem
shows that its elements are stationary (`exists_isAnti_size`).

**Status: proved.** `exists_closedSeq_mutuallyStat`: let `K` be a set of regular uncountable cardinals, and for `k ∈ K` let `S k` be a stationary subset of `k` whose points have cofinality `ω`. Then each algebra on a set that contains `K` and its elements has a
countable subalgebra `X` with `sup (X ∩ k) ∈ S k` for all `k ∈ K ∩ X`.

## The proof

The set `X` is the closure of a sequence of ordinals that is built in `ω` steps. A set of finite initial segments is *winning* for given bounds if each of them has extensions in the set arbitrarily far below the bounds. The main step
(`exists_commit`) replaces the bound `k` by an element of `S k`. Otherwise every position would be removed at some stage of a transfinite process, and a set that is closed under the choices of the extensions would contain a position whose stage is
minimal.
