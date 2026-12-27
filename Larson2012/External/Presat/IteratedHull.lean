module

public import Larson2012.External.Presat.EndExtension
public import Larson2012.External.Martin.IteratedMeasures
public import Larson2012.Basic.SetTheory.DefinableCollapse
public import Larson2012.Basic.SetTheory.DefinableFunctions
public import Larson2012.Basic.SetTheory.ConstructibleCollapse

/-!
# The iterated hull and its collapse

Let `U` be a `κ`-complete nonprincipal ultrafilter on the uncountable cardinal `κ`, let `X` be an
elementary submodel of `V_Λ` of size less than `κ` with `U ∈ X`, and let `Y_ξ`, for `ξ ≤ κ`, be the
stages of the chain `hullChain` of the iterated hulls of `X`. The stage `Y_{η+1}` is the hull of
`Y_η` and of its seed `γ_η`. If `Λ` is a regular cardinal and `M` is the transitive collapse of `X`,
then the transitive collapses of all stages belong to `L(M)`.

Example 4.7 of the paper says that these collapses are the iteration of `M` of length `κ` by the
image of `U`, which is `IsExtendable.isIteration`, and that they therefore belong to `L[M]`. The
paper gives no argument for the second claim. Here the iterates are computed in `L(M)` through the
finite iterated measures `U^k`. The paper writes `L[M]` for this model.

* `IsExtendable.exists_app`: each element of `Y_ξ` is `f(γ_{s(0)}, …, γ_{s(m-1)})` for a function
  `f ∈ X` and a finite sequence `s` of ordinals below `ξ`.
* `IsExtendable.cmp_seedSeq_mem_iff`: an increasing sequence of seeds of length `k` belongs to
  `A ∈ X`, where `A ⊆ κ^k`, if and only if `A` belongs to the iterated measure `U^k`.
* `IsExtendable.app_mem_app_iff`: so the iterated measures decide the membership relation between
  the elements of `Y_ξ`, by the sets `termSet`.
* `IsExtendable.inL_clp_hullChain`: the membership relation of `Y_ξ` is defined from `M` and the
  order of `ξ`, and the transitive collapse of `Y_ξ` belongs to `L(M)`.
* `IsExtendable.ot_hullChain`: the order type of `Y_κ ∩ κ` is `κ`.

The result for a measurable cardinal `κ` is `exists_closedSeq_inL`: the `A ⊆ V_κ` such that `A ∩ κ`
has the order type `κ` and the transitive collapse of `A` is constructible from a real meet the
closed sets of `P(V_κ)`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] {n : ℕ} {Λ g c X κ U : V}

/-- Membership in the iterated measure `U^k` on `κ^k`, by a condition on the elements of `V_Λ`. -/
theorem mem_itMeas_iff_Vs (hΛ : IsLim Λ) (hω : omega ∈ Λ) (hκ : κ ∈ Vs Λ) (hU : U ∈ Vs Λ) {k A : V}
    (hk : k ∈ (omega : V)) (hA : A ⊆ funcs k κ) : A ∈ itMeas U κ (memR k) k ↔
      ∃ S, S ∈ Vs Λ ∧ ((∀ i, i ∈ (omega : V) → ∀ w, w ∈ power (prod omega κ) →
        app S (opair i w) ∈ U) ∧ ∀ v, v ∈ funcs k κ →
          (∀ i, i ∈ k → app v i ∈ app S (opair i (rst v i))) → v ∈ A) := by
  have hkω := isOrd_omega.1 k hk
  have hko := isOrd_of_mem_omega hk
  have hpr : ∀ i, i ∈ k → prR (memR k) k i = i := fun i hi => ext fun z => by
    rw [mem_prR, opair_mem_memR]
    exact ⟨fun h => h.2.2.2, fun h => ⟨hko.trans h hi, hko.trans h hi, hi, h⟩⟩
  have hgen : ∀ S v, Gen κ (memR k) k S ∅ v ↔
      IsFunc v k κ ∧ ∀ i, i ∈ k → app v i ∈ app S (opair i (rst v i)) := fun S v =>
    and_congr_right fun _ => forall₂_congr fun i hi => by
      rw [hpr i hi]; exact ⟨fun h => h (notMem_empty i), fun h _ => h⟩
  rw [mem_itMeas, and_iff_right hA]
  constructor
  · rintro ⟨S, hS, h⟩
    let D : V := prod omega (power (prod omega κ))
    have hωV := ord_mem_Vs hΛ hω
    have hS' : ∀ i w, i ∈ (omega : V) → w ∈ power (prod omega κ) →
        app (lam D (app S)) (opair i w) = app S (opair i w) := fun i w hi hw =>
      app_lam (opair_mem_prod.2 ⟨hi, hw⟩)
    refine ⟨lam D (app S), lam_mem_Vs hΛ (prod_mem_Vs hΛ hωV (power_mem_Vs hΛ
      (prod_mem_Vs hΛ hωV hκ))) hU (by prove_def) fun p hp => ?_, fun i hi w hw => ?_,
      fun v hv h1 => h v ((hgen S v).2 ⟨mem_funcs.1 hv, fun i hi => ?_⟩)⟩
    · obtain ⟨i, w, hi, hw, rfl⟩ := mem_prod.1 hp
      exact hS i w hi hw
    · rw [hS' i w hi hw]; exact hS i w hi hw
    · have h2 := h1 i hi
      rwa [hS' i _ (hkω i hi) (rst_mem_partial hkω (mem_funcs.1 hv) i)] at h2
  · rintro ⟨S, -, hS, h⟩
    exact ⟨S, fun i w hi hw => hS i hi w hw, fun v hv =>
      h v (mem_funcs.2 hv.1) ((hgen S v).1 hv).2⟩

/-! ### The seeds of the iterated hull -/

variable (Λ g c X κ U) in
/-- The sequence of the seeds of the stages of the chain of the iterated hulls of `X`. -/
noncomputable def seedSeq : V := lam κ fun η => seed κ U (hullChain Λ g c X κ U η)

@[defn] protected theorem DT.seedSeq {f g h k l m : (Fin n → V) → V} (hf : DT f) (hg : DT g)
    (hh : DT h) (hk : DT k) (hl : DT l) (hm : DT m) :
    DT fun d => seedSeq (f d) (g d) (h d) (k d) (l d) (m d) := by
  unfold Larson2012.seedSeq; prove_def

namespace IsExtendable

variable (h : IsExtendable Λ g c κ U X)

include h

omit h in
theorem app_seedSeq {η : V} (hη : η ∈ κ) :
    app (seedSeq Λ g c X κ U) η = seed κ U (hullChain Λ g c X κ U η) := app_lam hη

theorem seedSeq_mem {η ξ : V} (hξ : ξ ⊆ κ) (hη : η ∈ ξ) :
    app (seedSeq Λ g c X κ U) η ∈ hullChain Λ g c X κ U ξ := by
  rw [app_seedSeq (hξ η hη)]; exact h.seed_mem hξ hη

/-- The sequences of seeds with indices below `ξ` belong to the stage `ξ`. -/
theorem cmp_seedSeq_mem {ξ s : V} (hξ : ξ ⊆ κ) (hξ' : IsOrd ξ) (hs : s ∈ FinSeq ξ) :
    cmp (seedSeq Λ g c X κ U) s ∈ hullChain Λ g c X κ U ξ :=
  (h.isElem_hullChain hξ hξ').FinSeq_subset h.lim h.alg _
    (cmp_mem_FinSeq hs fun _ hη => h.seedSeq_mem hξ hη)

/-- The elements of the stage `ξ` are the values of the Skolem functions at the pairs of an element
of `X` and a finite sequence of seeds with indices below `ξ`. -/
theorem exists_term {ξ z : V} (hξ : ξ ⊆ κ) (hξ' : IsOrd ξ) (hz : z ∈ hullChain Λ g c X κ U ξ) :
    ∃ f, f ∈ Sk (Vs Λ) g c ∧ ∃ x, x ∈ X ∧ ∃ s, s ∈ FinSeq ξ ∧
      z = app f (opair x (cmp (seedSeq Λ g c X κ U) s)) := by
  let Γ : V := seedSeq Λ g c X κ U
  refine IsOrd.induction (P := fun ξ => ξ ⊆ κ → ∀ z, z ∈ hullChain Λ g c X κ U ξ →
    ∃ f, f ∈ Sk (Vs Λ) g c ∧ ∃ x, x ∈ X ∧ ∃ s, s ∈ FinSeq ξ ∧
      z = app f (opair x (cmp Γ s))) (fun ξ hξ' ih hξ z hz => ?_) hξ' (by prove_def) hξ z hz
  have hX := h.elem
  have hB := h.alg
  have hl := h.lim
  have hκ := h.meas.card.1
  have hΓ : ∀ {ξ s}, IsOrd ξ → ξ ⊆ κ → s ∈ FinSeq ξ → cmp Γ s ∈ Vs Λ := fun h1 h2 hs =>
    (h.isElem_hullChain h2 h1).1 _ (h.cmp_seedSeq_mem h2 h1 hs)
  rcases mem_hullChain.1 hz with hz | ⟨η, hη, hz⟩
  · obtain ⟨f, hf, hf'⟩ := (by prove_sk : SkF (Vs Λ) g c fun z => pfst z)
    refine ⟨f, hf, z, hz, ∅, empty_mem_FinSeq ξ, ?_⟩
    rw [← hf' _ (hB.opair_mem _ _ (hX.1 z hz) (hΓ hξ' hξ (empty_mem_FinSeq ξ)))]
    simp only [pfst_opair]
  · obtain ⟨f, hf, y, hy, rfl⟩ := mem_hullAt.1 hz
    obtain ⟨f', hf', x, hx, s, hs, rfl⟩ := ih η hη (hκ.1 η (hξ η hη)) y hy
    obtain ⟨k, hk, hs⟩ := mem_FinSeq.1 hs
    -- the terms of the stage `η` are terms in the longer sequence
    obtain ⟨F, hF, hF'⟩ := (by prove_sk : SkF (Vs Λ) g c fun z => app f (opair (app f'
      (opair (pfst (pfst z)) (cmp (psnd z) (psnd (psnd (pfst z))))))
      (app (psnd z) (pfst (psnd (pfst z))))))
    have hη' := mem_FinSeq.2 ⟨k, hk, hs⟩
    have hs' : IsFunc s k ξ := hs.isFn.isFunc fun i hi =>
      hξ'.trans (hs.app_mem hi) hη
    have hsn := isFunc_snoc hs' hη
    have hsn' := mem_FinSeq.2 ⟨_, succ_mem_omega hk, hsn⟩
    have hid : lam k (fun i => i) ∈ X := hX.FinSeq_subset hl hB _ (mem_FinSeq.2 ⟨k, hk,
      (isFn_lam k).isFunc fun i hi => by
        rw [app_lam hi]; exact hX.omega_subset hl hB i (isOrd_omega.1 k hk i hi)⟩)
    have hx' := hX.opair_mem hx (hX.opair_mem (hX.omega_subset hl hB k hk) hid)
    refine ⟨F, hF, _, hx', snoc s η, hsn', ?_⟩
    rw [← hF' _ (hB.opair_mem _ _ (hX.1 _ hx') (hΓ hξ' hξ hsn'))]
    simp only [pfst_opair, psnd_opair]
    rw [← cmp_cmp hsn (isFunc_lam_id k), cmp_snoc_lam_id hs' hη, app_cmp hsn (by simp),
      app_snoc_last hs' hη, app_seedSeq (hξ η hη)]

/-- If `Λ` is a regular cardinal, then the elements of the stage `ξ` are the values `f(γ_s)` of the
functions `f ∈ X` at the finite sequences `γ_s` of seeds with indices below `ξ`. -/
theorem exists_app {ξ z : V} (hΛ : IsReg Λ) (hξ : ξ ⊆ κ) (hξ' : IsOrd ξ)
    (hz : z ∈ hullChain Λ g c X κ U ξ) :
    ∃ f, f ∈ X ∧ ∃ s, s ∈ FinSeq ξ ∧ z = app f (cmp (seedSeq Λ g c X κ U) s) := by
  obtain ⟨f, hf, x, hx, s, hs, rfl⟩ := h.exists_term hξ hξ' hz
  have hX := h.elem
  have hB := h.alg
  have hl := h.lim
  have hκ := h.meas.card.1
  have hκX := h.meas.mem_of_mem hl hB hX h.mem
  have hκΛ : κ ∈ Λ := by simpa [rk_ord hκ] using (mem_Vs hl.1).1 (hX.1 κ hκX)
  have hω : omega ∈ Λ := hl.1.trans h.meas.omega_mem hκΛ
  have hF : FinSeq κ ∈ X := (hX.isElemSub hl hB).app_mem_of_defF hl (F := FinSeq)
    (by have hE := hX.isElemSub hl hB; prove_in) hκX
  have hin : ∀ s, s ∈ FinSeq κ → app f (opair x s) ∈ Vs Λ := fun s hs =>
    Sk.app_mem hB hf (hB.opair_mem _ _ (hX.1 x hx) (hB.trans _ (hX.1 _ hF) s hs))
  -- the values of the function belong to some `W ∈ X`
  obtain ⟨W, hWX, h1⟩ := (isElem_iff.1 hX).exists_mem hB (x := opair x (FinSeq κ))
    (P := fun p W => ∀ s, s ∈ Vs Λ → s ∈ psnd p → app f (opair (pfst p) s) ∈ W) (by prove_sk)
    (hX.opair_mem hx hF) (by
      obtain ⟨β, hβ, h⟩ := (hΛ.smallCard hω).bounded (a := FinSeq κ)
        (F := fun s => rk (app f (opair x s)))
        ⟨κ, hκΛ, FinSeq_leC_ord hκ h.meas.omega_subset⟩ (by prove_def)
        fun s hs => (mem_Vs hl.1).1 (hin s hs)
      simp only [pfst_opair, psnd_opair]
      exact ⟨Vs β, Vs_mem_Vs hl hβ, fun s _ hs => (mem_Vs (hl.1.mem hβ)).2 (h s hs)⟩)
  simp only [pfst_opair, psnd_opair] at h1
  have h2 : cmp (seedSeq Λ g c X κ U) s ∈ FinSeq κ := cmp_mem_FinSeq hs fun η hη => by
    rw [app_seedSeq (hξ η hη)]; exact (h.hullChain_of_mem (hξ η hη)).isSeed.1
  exact ⟨_, (isElem_iff.1 hX).cut hB hf hx hF hWX, s, hs,
    (app_cut h2 (h1 _ (hB.trans _ (hX.1 _ hF) _ h2) h2)).symm⟩

/-- An increasing sequence of seeds is generic for the selectors in `X`: the seed `γ_{s(i)}` belongs
to the sets of `U` that are elements of the stage `s(i)`, and this stage contains the seeds
`γ_{s(j)}` for `j < i`. -/
theorem seedSeq_generic {k s S : V} (hk : k ∈ (omega : V)) (hs : IsInc s k κ) (hS : S ∈ X)
    (hSU : ∀ i, i ∈ (omega : V) → ∀ w, w ∈ power (prod omega κ) → app S (opair i w) ∈ U) {i : V}
    (hi : i ∈ k) : app (cmp (seedSeq Λ g c X κ U) s) i ∈
      app S (opair i (rst (cmp (seedSeq Λ g c X κ U) s) i)) := by
  let Γ : V := seedSeq Λ g c X κ U
  have hκ := h.meas.card.1
  have hkω := isOrd_omega.1 k hk
  have hko := isOrd_of_mem_omega hk
  have hη : app s i ∈ κ := hs.1.app_mem hi
  have hY := h.hullChain_of_mem hη
  have hΓ : ∀ {η}, η ∈ κ → app Γ η ∈ κ := fun hη => by
    rw [app_seedSeq hη]; exact (h.hullChain_of_mem hη).isSeed.1
  have h1 : IsFunc (cmp Γ s) k κ := isFunc_cmp hs.1 fun _ => hΓ
  have hik : i ⊆ k := hko.1 i hi
  have h2 : rst (cmp Γ s) i ∈ hullChain Λ g c X κ U (app s i) :=
    hY.elem.FinSeq_subset h.lim h.alg _ (mem_FinSeq.2 ⟨i, hkω i hi,
      (h1.rst hik).isFn.isFunc fun j hj => by
        rw [h1.app_rst hik hj, app_cmp hs.1 (hik j hj)]
        exact h.seedSeq_mem (hκ.1 _ hη) (hs.2 i hi j hj)⟩)
  rw [app_cmp hs.1 hi, app_seedSeq hη]
  exact hY.isSeed.2 _ (hY.elem.app_mem h.lim h.alg (subset_hullChain _ S hS) (hY.elem.opair_mem
    (hY.elem.omega_subset h.lim h.alg i (hkω i hi)) h2))
    (hSU i (hkω i hi) _ (rst_mem_partial hkω h1 i))

/-- **The iterated measures decide the truth at the seeds.** For a set `A ∈ X` of sequences of
length `k`, an increasing sequence of seeds belongs to `A` if and only if `A` belongs to the
iterated measure `U^k`. -/
theorem cmp_seedSeq_mem_iff {k s A : V} (hk : k ∈ (omega : V)) (hs : IsInc s k κ) (hA : A ∈ X)
    (hAk : A ⊆ funcs k κ) :
    cmp (seedSeq Λ g c X κ U) s ∈ A ↔ A ∈ itMeas U κ (memR k) k := by
  have hX := h.elem
  have hB := h.alg
  have hl := h.lim
  have hE := hX.isElemSub hl hB
  have hκX := h.meas.mem_of_mem hl hB hX h.mem
  have hκΛ : κ ∈ Λ := by simpa [rk_ord h.meas.card.1] using (mem_Vs hl.1).1 (hX.1 κ hκX)
  have hω : omega ∈ Λ := hl.1.trans h.meas.omega_mem hκΛ
  have hωX := hE.omega_mem hl hω
  have hkX := hX.omega_subset hl hB k hk
  have hUX := h.mem
  have h1 : IsFunc (cmp (seedSeq Λ g c X κ U) s) k κ := isFunc_cmp hs.1 fun η hη => by
    rw [app_seedSeq hη]; exact (h.hullChain_of_mem hη).isSeed.1
  -- a set of the iterated measure contains the sequence, because it has a selector in `X`
  have key : ∀ A, A ∈ X → A ⊆ funcs k κ → A ∈ itMeas U κ (memR k) k →
      cmp (seedSeq Λ g c X κ U) s ∈ A := fun A hA hAk h2 => by
    obtain ⟨S, hS, h3, h4⟩ := hE.exists_mem (P := fun S => (∀ i, i ∈ (omega : V) →
      ∀ w, w ∈ power (prod omega κ) → app S (opair i w) ∈ U) ∧ ∀ v, v ∈ funcs k κ →
        (∀ i, i ∈ k → app v i ∈ app S (opair i (rst v i))) → v ∈ A) (by prove_in)
      ((mem_itMeas_iff_Vs hl hω (hX.1 κ hκX) (hX.1 U hUX) hk hAk).1 h2)
    exact h4 _ (mem_funcs.2 h1) fun i hi => h.seedSeq_generic hk hs hS h3 hi
  refine ⟨fun h2 => ?_, key A hA hAk⟩
  refine (itMeas_ultra (isWellOn_memR (isOrd_of_mem_omega hk)) hk h.meas.compl hAk).resolve_right
    fun h3 => ?_
  have h4 : funcs k κ \ A ∈ X :=
    hE.app_mem_of_defF hl (F := fun A => funcs k κ \ A) (by prove_in) hA
  exact (mem_sdiff.1 (key _ h4 (fun z hz => (mem_sdiff.1 hz).1) h3)).2 h2

end IsExtendable

/-! ### The collapse of the iterated hull -/

/-- The set of the sequences `v` of length `k` of elements of `κ` with `f(v ∘ p) ∈ f'(v ∘ q)`. -/
noncomputable def termSet (κ k f p f' q : V) : V :=
  sep (funcs k κ) fun v => app f (cmp v p) ∈ app f' (cmp v q)

@[defn] protected theorem DT.termSet {f₁ f₂ f₃ f₄ f₅ f₆ : (Fin n → V) → V} (h₁ : DT f₁)
    (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅) (h₆ : DT f₆) :
    DT fun c => termSet (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) (f₆ c) := by
  unfold Larson2012.termSet; prove_def

theorem termSet_subset (κ k f p f' q : V) : termSet κ k f p f' q ⊆ funcs k κ := fun _ h =>
  ((mem_sep).1 h).1

namespace IsExtendable

variable (h : IsExtendable Λ g c κ U X)

include h

/-- The membership relation between the elements `f(γ_{u ∘ p})` and `f'(γ_{u ∘ q})` of the iterated
hull, where `f, f' ∈ X`, is decided by the iterated measure `U^k`. -/
theorem app_mem_app_iff {k u f f' p q : V} (hk : k ∈ (omega : V)) (hu : IsInc u k κ) (hf : f ∈ X)
    (hf' : f' ∈ X) (hp : p ∈ FinSeq k) (hq : q ∈ FinSeq k) :
    app f (cmp (seedSeq Λ g c X κ U) (cmp u p)) ∈ app f' (cmp (seedSeq Λ g c X κ U) (cmp u q)) ↔
      termSet κ k f p f' q ∈ itMeas U κ (memR k) k := by
  have hl := h.lim
  have hX := h.elem
  have hE := hX.isElemSub hl h.alg
  have hκX := h.meas.mem_of_mem hl h.alg hX h.mem
  have hκΛ : κ ∈ Λ := by simpa [rk_ord h.meas.card.1] using (mem_Vs hl.1).1 (hX.1 κ hκX)
  have hω : omega ∈ Λ := hl.1.trans h.meas.omega_mem hκΛ
  have hkX := hX.omega_subset hl h.alg k hk
  have hpX : ∀ p, p ∈ FinSeq k → p ∈ X := fun p hp => hE.finSeq_mem hl hω
    (FinSeq_subset (Subset.trans (isOrd_omega.1 k hk) (hX.omega_subset hl h.alg)) p hp)
  have hpX' := hpX p hp
  have hqX' := hpX q hq
  have hA : termSet κ k f p f' q ∈ X := hE.app_mem_of_defF hl (F := fun _ => termSet κ k f p f' q)
    (DefF.sep hl hE (F := fun _ => funcs k κ)
      (P := fun _ v => app f (cmp v p) ∈ app f' (cmp v q)) (by prove_in) (by prove_in)
      fun _ => by prove_def) hf
  obtain ⟨m, -, hp⟩ := mem_FinSeq.1 hp
  obtain ⟨m', -, hq⟩ := mem_FinSeq.1 hq
  rw [← h.cmp_seedSeq_mem_iff hk hu hA (termSet_subset _ _ _ _ _ _), termSet, mem_sep, mem_funcs,
    cmp_cmp hu.1 hp, cmp_cmp hu.1 hq]
  exact (and_iff_right (isFunc_cmp hu.1 fun η hη => by
    rw [app_seedSeq hη]; exact (h.hullChain_of_mem hη).isSeed.1)).symm

/-- The relation "`k < ω` and `{v ∈ κ^k | f(v ∘ p) ∈ f'(v ∘ q)} ∈ U^k`" of `k`, `f`, `p`, `f'` and
`q` is defined over `V_Λ` with parameters in `X`. -/
theorem defP_termSet : DefP (Vs Λ) X fun z => pfst z ∈ (omega : V) ∧
    termSet κ (pfst z) (pfst (pfst (psnd z))) (psnd (pfst (psnd z))) (pfst (psnd (psnd z)))
      (psnd (psnd (psnd z))) ∈ itMeas U κ (memR (pfst z)) (pfst z) := by
  have hl := h.lim
  have hX := h.elem
  have hE := hX.isElemSub hl h.alg
  have hUX := h.mem
  have hκX := h.meas.mem_of_mem hl h.alg hX h.mem
  have hκΛ : κ ∈ Λ := by simpa [rk_ord h.meas.card.1] using (mem_Vs hl.1).1 (hX.1 κ hκX)
  have hω : omega ∈ Λ := hl.1.trans h.meas.omega_mem hκΛ
  have hωX := hE.omega_mem hl hω
  refine (by prove_in : DefP (Vs Λ) X fun z => pfst z ∈ (omega : V) ∧ ∃ S, S ∈ Vs Λ ∧
    ((∀ i, i ∈ (omega : V) → ∀ w, w ∈ power (prod omega κ) → app S (opair i w) ∈ U) ∧
      ∀ v, v ∈ funcs (pfst z) κ → (∀ i, i ∈ pfst z → app v i ∈ app S (opair i (rst v i))) →
        app (pfst (pfst (psnd z))) (cmp v (psnd (pfst (psnd z)))) ∈
          app (pfst (psnd (psnd z))) (cmp v (psnd (psnd (psnd z)))))).congr fun z _ =>
    and_congr_right fun hk => ?_
  rw [mem_itMeas_iff_Vs hl hω (hX.1 κ hκX) (hX.1 U hUX) hk (termSet_subset _ _ _ _ _ _)]
  refine exists_congr fun S => and_congr_right fun _ => and_congr_right fun _ =>
    forall₂_congr fun v hv => imp_congr_right fun _ => ?_
  rw [termSet, mem_sep, and_iff_right hv]

/-- The collapses of the iterated hulls belong to `L(M)` (`ex:4.7-iteration`, the general form). Let
`Λ` be a regular cardinal, and let `M` be the transitive collapse of `X`. Then the transitive
collapse of the stage `ξ ≤ κ` of the chain belongs to `L(M)`.

Each element of the stage is `f(γ_s)` for a function `f ∈ X` and a finite sequence `γ_s` of seeds
with indices below `ξ`. The membership relation between two such elements is decided by the iterated
measures `U^k`. So the relation between the pairs `⟨f̄, s⟩`, where `f̄ ∈ M` is the image of `f`, is
defined from `M` and the order of `ξ`, and `L(M)` contains this relation and its transitive
collapse. -/
theorem inL_clp_hullChain {ξ : V} (hΛ : IsReg Λ) (hξ : ξ ⊆ κ) (hξ' : IsOrd ξ) :
    InL (clp X) (clp (hullChain Λ g c X κ U ξ)) := by
  have hl := h.lim
  have hX := h.elem
  have hE := hX.isElemSub hl h.alg
  have hκX := h.meas.mem_of_mem hl h.alg hX h.mem
  have hκΛ : κ ∈ Λ := by simpa [rk_ord h.meas.card.1] using (mem_Vs hl.1).1 (hX.1 κ hκX)
  have hω : omega ∈ Λ := hl.1.trans h.meas.omega_mem hκΛ
  have hext := hE.isExt_Vs hl
  have hY := h.isElem_hullChain hξ hξ'
  let Γ : V := seedSeq Λ g c X κ U
  obtain ⟨C, hC, -, hC'⟩ := hE.exists_inL_col hl h.defP_termSet
  -- the inverse of the collapse of `X`
  obtain ⟨e, -, he⟩ := exists_fn (R := fun m x => x ∈ X ∧ col X x = m) (clp X) fun m hm => by
    obtain ⟨x, hx, rfl⟩ := mem_clp.1 hm
    exact ⟨x, hx, rfl⟩
  have heq : ∀ x, x ∈ X → app e (col X x) = x := fun x hx => by
    obtain ⟨h1, h2⟩ := he _ (mem_clp.2 ⟨x, hx, rfl⟩)
    exact hext.col_inj h1 hx h2
  -- the collapse is the identity on `V_ω`
  have hid : ∀ x, x ∈ Vs (omega : V) → x ∈ X ∧ col X x = x := fun x hx =>
    ⟨hE.Vs_omega_subset hl hω x hx, col_eq_self (isTrans_Vs isOrd_omega)
      (hE.Vs_omega_subset hl hω) (isTrans_Vs isOrd_omega x hx)⟩
  have hidp : ∀ {k p}, k ∈ (omega : V) → p ∈ FinSeq k → p ∈ Vs (omega : V) := fun hk hp =>
    FinSeq_subset_Vs_omega (FinSeq_subset (fun _ hi => ord_mem_Vs isLim_omega
      (isOrd_omega.1 _ hk _ hi)) _ hp)
  refine inL_clp (S := prod (clp X) (FinSeq ξ))
    (v := fun a => app (app e (pfst a)) (cmp Γ (psnd a))) ?_
    (inL_orderRel (inL_self (clp X)) hξ' hC) (fun a ha => ?_) (fun y hy => ?_)
    (fun a b ha hb => ?_) (by prove_def)
  · let ξ' : classSub (InL (clp X)) := ⟨ξ, InL.ord _ hξ'⟩
    have h1 : InL.emb (clp X) (prod (InL.base (clp X)) (FinSeq ξ')) = prod (clp X) (FinSeq ξ) := by
      rw [EndEmb.map_prod, EndEmb.map_FinSeq]; rfl
    exact h1 ▸ (prod (InL.base (clp X)) (FinSeq ξ')).property
  · obtain ⟨m, s, hm, hs, rfl⟩ := mem_prod.1 ha
    simp only [pfst_opair, psnd_opair]
    exact hY.app_mem hl h.alg (subset_hullChain _ _ (he m hm).1) (h.cmp_seedSeq_mem hξ hξ' hs)
  · obtain ⟨f, hf, s, hs, rfl⟩ := h.exists_app hΛ hξ hξ' hy
    exact ⟨opair (col X f) s, opair_mem_prod.2 ⟨mem_clp.2 ⟨f, hf, rfl⟩, hs⟩, by
      simp only [pfst_opair, psnd_opair, heq f hf]; rfl⟩
  · rw [mem_sep (by prove_def), opair_mem_prod, pfst_opair, psnd_opair, and_iff_right ⟨ha, hb⟩]
    obtain ⟨m, s, hm, hs, rfl⟩ := mem_prod.1 ha
    obtain ⟨m', t, hm', ht, rfl⟩ := mem_prod.1 hb
    obtain ⟨f, hf, rfl⟩ := mem_clp.1 hm
    obtain ⟨f', hf', rfl⟩ := mem_clp.1 hm'
    simp only [pfst_opair, psnd_opair, heq f hf, heq f' hf']
    -- the relation between the terms, for the indices `u ∘ p` and `u ∘ q`
    have key : ∀ k u p q, k ∈ (omega : V) → IsInc u k ξ → p ∈ FinSeq k → q ∈ FinSeq k →
        (app f (cmp Γ (cmp u p)) ∈ app f' (cmp Γ (cmp u q)) ↔
          opair k (opair (opair (col X f) p) (opair (col X f') q)) ∈ C) :=
        fun k u p q hk hu hp hq => by
      obtain ⟨hkX, hkc⟩ := hid k (ord_mem_Vs isLim_omega hk)
      obtain ⟨hpX, hpc⟩ := hid p (hidp hk hp)
      obtain ⟨hqX, hqc⟩ := hid q (hidp hk hq)
      have h1 := hX.opair_mem hf hpX
      have h2 := hX.opair_mem hf' hqX
      have h3 := hC' _ (hX.opair_mem hkX (hX.opair_mem h1 h2))
      rw [hE.col_opair hl hkX (hX.opair_mem h1 h2), hE.col_opair hl h1 h2, hE.col_opair hl hf hpX,
        hE.col_opair hl hf' hqX, hkc, hpc, hqc] at h3
      simp only [pfst_opair, psnd_opair, and_iff_right hk] at h3
      rw [h3]
      exact h.app_mem_app_iff hk ⟨hu.1.isFn.isFunc fun i hi => hξ _ (hu.1.app_mem hi), hu.2⟩ hf hf'
        hp hq
    constructor
    · intro h1
      obtain ⟨k, hk, u, hu, p, hp, q, hq, rfl, rfl⟩ := exists_isInc_cmp hξ' hs ht
      refine ⟨k, hk, u, mem_FinSeq.2 ⟨k, hk, hu.1⟩, hu, p, hp, q, hq, ?_⟩
      simp only [pfst_opair, psnd_opair, true_and]
      exact (key k u p q hk hu hp hq).1 h1
    · rintro ⟨k, hk, u, -, hu, p, hp, q, hq, h1⟩
      simp only [pfst_opair, psnd_opair] at h1
      obtain ⟨rfl, rfl, h1⟩ := h1
      exact (key k u p q hk hu hp hq).2 h1

/-- The elements of `κ` in the stage `κ` of the chain have the order type `κ`. -/
theorem ot_hullChain : ot (hullChain Λ g c X κ U κ ∩ κ) = κ := by
  have hκc := h.meas.card
  have hκ := hκc.1
  have hκκ := Subset.refl κ
  have hYo : ∀ a, a ∈ hullChain Λ g c X κ U κ ∩ κ → IsOrd a := fun a ha =>
    hκ.mem (mem_inter.1 ha).2
  refine Subset.antisymm (fun a ha => ?_) (hκc.subset_of_leC (isOrd_ot hYo)
    ((h.leC_hullChain hκκ hκ).trans (leC_ot hYo)))
  -- a proper initial segment is contained in an earlier stage of the chain
  obtain ⟨b, hb, rfl⟩ := (mem_ot_iff hYo).1 ha
  obtain ⟨hbY, hbκ⟩ := mem_inter.1 hb
  obtain ⟨η, hη, hbη⟩ := (mem_hullChain_lim h.meas.isLim).1 hbY
  have h1 : hullChain Λ g c X κ U κ ∩ κ ∩ b ⊆ hullChain Λ g c X κ U η := fun z hz => by
    obtain ⟨hz, hzb⟩ := mem_inter.1 hz
    have hzo := hκ.trans hzb hbκ
    refine ((h.hullChain_endExt hκκ hκ hη).mem_iff ?_).2 (mem_inter.1 hz).1
    rw [mem_Vs (isOrd_dl hκ _), rk_ord (hκ.mem hzo)]
    exact mem_sUnion.2 ⟨b, mem_inter.2 ⟨hbη, hbκ⟩, hzb⟩
  have hSo : ∀ a, a ∈ hullChain Λ g c X κ U κ ∩ κ ∩ b → IsOrd a := fun a ha =>
    hYo a (mem_inter.1 ha).1
  obtain ⟨ν, hν, h2⟩ := (h.hullChain_of_mem hη).small
  exact (hκc.mem_iff (isOrd_ot hSo)).2 fun h3 => hκc.2 ν hν
    (h3.trans ((ot_leC hSo).trans ((leC_of_subset h1).trans h2)))

end IsExtendable

/-- Each set belongs to a countable elementary submodel of some `V_Λ`, for a regular cardinal `Λ`,
that is extendable below the measurable cardinal `κ`. -/
theorem IsMeasOn.exists_isExtendable (hU : IsMeasOn U κ) (a : V) :
    ∃ Λ g c X, IsReg Λ ∧ IsExtendable Λ g c κ U X ∧ a ∈ X ∧ X ≼ᶜ omega := by
  let c : V := opair U a
  let x : V := rk c ∪ omega
  have hx : omega ≼ᶜ x := leC_of_subset fun z hz => mem_union.2 (.inr hz)
  have hΛr : IsReg (csucc x) := isReg_csucc hx
  have hΛ := hΛr.1
  have hc : c ∈ Vs (csucc x) := (mem_Vs hΛ.1).2 (mem_csucc.2 ⟨isOrd_rk c, leC_of_subset fun z hz =>
    mem_union.2 (.inl hz)⟩)
  obtain ⟨g, hg⟩ := exists_isAlg hΛ
  have hB := hg c hc
  obtain ⟨ω₁, h1⟩ := exists_omega1 (V := V)
  have hX := isElem_Hull hB (S := upair c c) (fun z hz => by
    rw [mem_upair, or_self] at hz; exact hz ▸ hc) ⟨c, by simp⟩
  have h2 := h1.sizeLt_iff.1 (sizeLt_Hull (B := Vs (csucc x)) (g := g) (c := c) h1.smallCard
    (h1.smallCard.singleton c))
  have h3 := hX.const_mem
  refine ⟨csucc x, g, c, _, hΛr, ⟨hΛ, hB, hX, hU, ?_, omega, hU.omega_mem, h2⟩, ?_, h2⟩
  · simpa [c] using hX.pfst_mem hB h3
  · simpa [c] using hX.psnd_mem hB h3

/-- The transitive collapse of the trace of `Y` on a transitive set `W ∈ Y` is the value of the
collapse of `Y` at `W`. -/
theorem ot_inter_of_isTrans {Y W : V} (hW : IsTrans W) : ot (Y ∩ W) = col Y W := by
  have h1 : ∀ y, y ∈ Y ∩ W → col Y y = col (Y ∩ W) y := fun y hy =>
    col_congr (T := W) (fun w hw _ z hz _ => hW w hw z hz)
      (fun z hz => by rw [mem_inter]; exact ⟨fun h => ⟨h, hz⟩, fun h => h.1⟩)
      (fun w hw _ z hz _ => hW w hw z hz) (mem_inter.1 hy).2 (mem_inter.1 hy).1
  refine ext fun z => ?_
  rw [mem_ot, mem_col]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y, (mem_inter.1 hy).2, (mem_inter.1 hy).1, (h1 y hy).symm⟩
  · rintro ⟨y, hyW, hyY, rfl⟩
    exact ⟨y, mem_inter.2 ⟨hyY, hyW⟩, h1 y (mem_inter.2 ⟨hyY, hyW⟩)⟩

/-- Let `κ` be a measurable cardinal, and let `f` be a function on the finite sequences of elements
of `V_κ`. Some subset `A` of `V_κ` is closed under `f`, `A ∩ κ` has the order type `κ`, and the
transitive collapse of `A` is constructible from a real. -/
theorem exists_closedSeq_inL {f : V} (hκ : IsMeasurable κ)
    (hf : IsFunc f (FinSeq (Vs κ)) (Vs κ)) :
    ∃ A, A ⊆ Vs κ ∧ ClosedSeq f A ∧ ot (A ∩ κ) = κ ∧ ∃ r, r ∈ Rl V ∧ InL r (ot A) := by
  obtain ⟨U, hU⟩ := isMeasurable_iff.1 hκ
  obtain ⟨Λ, g, c, X, hΛ, h, hfX, hX⟩ := hU.exists_isExtendable f
  have hκo := hU.card.1
  obtain ⟨r, hr, h1⟩ := exists_real_inL_clp hX
  have hY := h.isElem_hullChain (Subset.refl κ) hκo
  have hsub := subset_hullChain (Λ := Λ) (g := g) (c := c) (X := X) (κ := κ) (U := U) κ
  refine ⟨hullChain Λ g c X κ U κ ∩ Vs κ, fun z hz => (mem_inter.1 hz).2,
    hY.closedSeq_inter h.lim h.alg hf (hsub f hfX), ?_, r, hr, ?_⟩
  · rw [show hullChain Λ g c X κ U κ ∩ Vs κ ∩ κ = hullChain Λ g c X κ U κ ∩ κ from ext fun z => by
      simp only [mem_inter]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, ord_mem_Vs hU.isLim h.2⟩, h.2⟩⟩]
    exact h.ot_hullChain
  · rw [ot_inter_of_isTrans (isTrans_Vs hκo)]
    exact (h1.trans (h.inL_clp_hullChain hΛ (Subset.refl κ) hκo)).mem (mem_clp.2 ⟨_, hY.Vs_mem h.lim
      h.alg hκo (hU.mem_of_mem h.lim h.alg hY (hsub U h.mem)), rfl⟩)

end Larson2012
