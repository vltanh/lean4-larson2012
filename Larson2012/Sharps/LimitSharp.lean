module

public import Larson2012.Sharps.SharpTransfer
public import Larson2012.Sharps.LimitCollapse
public import Larson2012.Sharps.SmallForcingWoodin
public import Larson2012.Sharps.ChainExtensions
public import Larson2012.CompletelyJonsson.WoodinLimit

/-!
# The sharp of the reals of the limit model

* `exists_sharp_comparison`: if two transitive classes `W` and `N` of a model `U` have the ordinals
  of `U`, and if the reals of `N` are the elements of a set `R` of `W`, then `R^#` in `W` and `ℝ^#`
  in `N` contain the same sentences.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

universe u

namespace Larson2012

variable {V W N U : Type u} [L.Structure V] [L.Structure W] [L.Structure N]
  [L.Structure U] [IsZFC V] [IsZF W] [IsZF N] {j : V ↪ₑ[L] N}

section Values

variable [IsZF U] {i : EndEmb V U} {σ : EndEmb N U}

/-- Suppose that `σ(j(x)) = i(x)` for a set `x`, for its elements, and for the values of a function
`f` on `x`. Then `σ(j(f)) = i(f)`. -/
theorem map_eq_of_isFn {f x : V} (hf : IsFn f x) (hx : σ (j x) = i x)
    (h1 : ∀ y, y ∈ x → σ (j y) = i y ∧ σ (j (app f y)) = i (app f y)) : σ (j f) = i f := by
  have h2 : IsFn (σ (j f)) (i x) := by
    rw [← hx, σ.isFn_iff]
    exact (UP.map_iff (P := fun _ c => IsFn (c 0) (c 1)) (by prove_up) j ![f, x]).2 hf
  refine h2.ext (i.isFn_iff.2 hf) (i.forall_mem.2 fun y hy => ?_)
  obtain ⟨h3, h4⟩ := h1 y hy
  have h5 : app (j f) (j y) = j (app f y) :=
    (UP.map_iff (P := fun _ c => app (c 0) (c 1) = c 2) (by prove_up) j ![f, y, app f y]).2 rfl
  rw [← h3, ← σ.map_app, h5, h4, h3, ← i.map_app]

/-- A real `r'` of `N` that is the real `r` is mapped to `r`. -/
theorem SameReal.map_eq (hσ : ∀ x, x ∈ Vs (omega : V) → σ (j x) = i x) {r : U} {r' : N}
    (h : SameReal i j r r') : σ r' = r := by
  have h1 := mem_Rl.1 (σ.mem_Rl_iff.2 h.2.1)
  have hω : ∀ n, n ∈ (omega : V) → σ (j n) = i n := fun n hn => hσ n (ord_mem_Vs isLim_omega hn)
  refine h1.isFn.ext (mem_Rl.1 h.1).isFn fun n' hn' => ?_
  rw [← i.map_omega] at hn'
  obtain ⟨n, hn, rfl⟩ := i.mem_map.1 hn'
  have h2 := h1.app_mem (i.map_omega ▸ i.mem_iff.2 hn)
  rw [← i.map_omega] at h2
  obtain ⟨m, hm, h3⟩ := i.mem_map.1 h2
  rw [h3]
  refine ((h.2.2 n m hn hm).2 (σ.inj ?_)).symm
  rw [σ.map_app, hω n hn, hω m hm, h3]

theorem map_omega_eq : σ (j omega) = i omega := by
  rw [i.map_omega, ← σ.map_omega]
  exact congrArg σ ((UP.map_iff (P := fun _ c => c 0 = omega) (by prove_up) j ![omega]).2 rfl)

variable (hσ : ∀ x, x ∈ Vs (omega : V) → σ (j x) = i x)
include hσ

theorem map_real_eq {r : V} (hr : r ∈ Rl V) : σ (j r) = i r :=
  map_eq_of_isFn (mem_Rl.1 hr).isFn map_omega_eq fun n hn =>
    ⟨hσ n (ord_mem_Vs isLim_omega hn), hσ _ (ord_mem_Vs isLim_omega ((mem_Rl.1 hr).app_mem hn))⟩

/-- The sentences of the language of `ℝ^#` of `V` are fixed. -/
theorem map_sentence_eq {z : V} (hz : z ∈ sentences (Rl V)) : σ (j z) = i z := by
  obtain ⟨c, p, hc, hp, rfl⟩ := mem_prod.1 hz
  obtain ⟨n, hn, h1⟩ := mem_FinSeq.1 hp
  have h2 : j (opair c p) = opair (j c) (j p) :=
    (UP.map_iff (P := fun _ c => c 2 = opair (c 0) (c 1)) (by prove_up) j ![c, p, opair c p]).2 rfl
  rw [h2, σ.map_opair, i.map_opair, hσ c hc, map_eq_of_isFn h1.isFn
    (hσ n (ord_mem_Vs isLim_omega hn)) fun k hk => ⟨hσ k (ord_mem_Vs isLim_omega
      (isOrd_omega.trans hk hn)), ?_⟩]
  exact (mem_union.1 (h1.app_mem hk)).elim (map_real_eq hσ) fun h3 =>
    hσ _ (ord_mem_Vs isLim_omega h3)

/-- An enumeration of the hereditarily finite sets is fixed. -/
theorem map_enumHF_eq {u : V} (hu : IsEnumHF u) : σ (j u) = i u :=
  map_eq_of_isFn hu.1.isFn map_omega_eq fun n hn =>
    ⟨hσ n (ord_mem_Vs isLim_omega hn), hσ _ (hu.1.app_mem hn)⟩

end Values

/-- **The comparison of two sharps.** Let `W` and `N` be transitive classes of `U` that contain the
ordinals of `U`. If the reals of `N` are the elements of the set `R` of `W`, then `R^#` in `W` and
`ℝ^#` in `N` contain the same sentences, by the uniqueness of the sharp in `U`. -/
theorem sharp_comparison [IsZFC U] {i : EndEmb V U} {σ : EndEmb N U} {e : EndEmb W U}
    (hσ : ∀ x, x ∈ Vs (omega : V) → σ (j x) = i x)
    (he' : ∀ α : U, IsOrd α → ∃ β, e β = α) (hσ' : ∀ α : U, IsOrd α → ∃ β, σ β = α) {R B : W}
    {B' : N} (h1 : ∀ r, r ∈ e R → ∃ r', SameReal i j r r')
    (h2 : ∀ r', r' ∈ Rl N → ∃ r, r ∈ e R ∧ SameReal i j r r') (hB : IsSharp R B)
    (hB' : IsSharp (Rl N) B') : e R = σ (Rl N) ∧ e B = σ B' := by
  have h3 : e R = σ (Rl N) := ext fun r => by
    rw [σ.mem_map]
    constructor
    · intro hr
      obtain ⟨r', h4⟩ := h1 r hr
      exact ⟨r', h4.2.1, (h4.map_eq hσ).symm⟩
    · rintro ⟨r', hr', rfl⟩
      obtain ⟨r, hr, h4⟩ := h2 r' hr'
      rwa [h4.map_eq hσ]
  exact ⟨h3, sec7_unique (e.isSharp_map he' hB) (h3 ▸ σ.isSharp_map hσ' hB')⟩

/-- Two sharps with the same image in `U`, as sets of reals. -/
theorem codeSet_iff_of_sameReal [IsZF U] {i : EndEmb V U} {σ : EndEmb N U} {e : EndEmb W U}
    (hσ : ∀ x, x ∈ Vs (omega : V) → σ (j x) = i x) {B : W} {B' : N} (hB : e B = σ B') {u : V}
    (hu : IsEnumHF u) {u' : W} (hu' : e u' = i u) {r : W} {r' : N}
    (hr : SameReal i j (e r) r') : r ∈ codeSet u' B ↔ r' ∈ codeSet (j u) B' := by
  rw [← e.mem_codeSet_iff, ← σ.mem_codeSet_iff, hr.map_eq hσ, hB, hu', map_enumHF_eq hσ hu]

/-! ### Existence of the sharp in small extensions -/

section Existence

variable {V : Type u} [L.Structure V] [IsZFC V]

theorem exists_isSharp_of_isComplJonsson {A κ : V} (hκ : IsComplJonsson κ) (hA : IsRealsOf A) :
    ∃ B, IsSharp A B := by
  sorry

/-- **Sharps in small extensions.** If `α` is a Woodin cardinal, then every set of reals of an
extension of `V` by a partial order of `V_α` that contains the reals of `L(A)` has a sharp in this
extension, because `α` remains a Woodin cardinal and there are measurable cardinals below it. -/
theorem exists_isSharp_of_isWoodin {α : V} (hα : IsWoodin α) {ℙ : ForcingNotion V} (G : Generic ℙ)
    (hP : ℙ.P ∈ Vs α) (hR : ℙ.R ∈ Vs α) {A : G.Ext} (hA : IsRealsOf A) : ∃ B, IsSharp A B := by
  have h1 := isWoodin_chk G hα hP hR
  obtain ⟨κ, -, h2, -⟩ := h1.exists_isMeasurable (empty_mem_lim h1.1.isLim)
  exact exists_isSharp_of_isComplJonsson (theorem2_4 h2).1 hA

end Existence

end Larson2012
