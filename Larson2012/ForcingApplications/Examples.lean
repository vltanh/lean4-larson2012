module

public import Larson2012.Basic.SetTheory.StationaryOrdinals
public import Larson2012.ForcingApplications.Factors
public import Larson2012.Wellfoundedness.CollapseMap
public import SetModel.Suslin.TreeTypes

/-!
# Applications below a Woodin cardinal (Section 4, 4.5 to 4.7)

Theories are sets of codes of sentences, in the coding of `SetModel.SetTheory.Satisfaction`: the
sentence with the code `c` is true in `(M, ∈)` if and only if `∅ ∈ Sat M c`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

variable {V : Type u} [L.Structure V] [IsZFC V]

/-- `(M, ∈) ⊨ T`, for a set `T` of codes of sentences. -/
def ModelsTh (M T : V) : Prop := ∀ c, c ∈ T → ∅ ∈ Sat M c

/-- **Theorem 4.5** (`thm:4.5`). Suppose that `δ` is a Woodin cardinal, `α < δ`, `ℙ` and `ℚ` are
partial orders in `V_δ`, and `ℙ` forces that `V_α ⊨ T`, for some theory `T`. Then there is a
`ℚ`-name `τ` for a partial order such that in the `ℚ ∗ τ`-extension there is an ordinal `β` with
`V_β ⊨ T`. -/
theorem theorem4_5 [Countable V] {δ α T : V} (hδ : IsWoodin δ) (hα : α ∈ δ) {ℙ ℚ : ForcingNotion V}
    (hP : ℙ.P ∈ Vs δ) (hQ : ℚ.P ∈ Vs δ) (hT : T ⊆ Vs omega)
    (hf : ∀ H : Generic ℙ, ModelsTh (Vs (H.chkEmb α)) (H.chkEmb T)) :
    ∃ A R h, ∀ K : Generic (iterF ℚ A R h), ∃ β, IsOrd β ∧ ModelsTh (Vs β) (K.chkEmb T) := by
  sorry

/-- The condition `b` of Example 4.6: the set of the ordinals `ξ < λ` of cofinality `γ`. -/
noncomputable def cofPts (l γ : V) : V := sep l fun ξ => cof ξ = γ

theorem mem_cofPts {l γ ξ : V} : ξ ∈ cofPts l γ ↔ ξ ∈ l ∧ cof ξ = γ := mem_sep

section

variable {γ l κ : V}

@[defnu] protected theorem _root_.SetModel.UT.cof {n : ℕ} {f : ∀ A : ZModel.{u}, (Fin n → A) → A}
    (hf : UT f) : UT fun A c => cof (f A c) := by
  unfold SetModel.cof; prove_up

theorem omega_mem_of_isReg_mem (hl : IsReg l) (hγ : IsReg γ) (hγl : γ ∈ l) : omega ∈ l :=
  isOrd_omega.mem_of_subset_of_mem hl.1.1 (omega_subset_of_isLim hγ.1) hγl

/-- The ordinals of cofinality `γ` are unbounded in `λ`. -/
theorem sUnion_cofPts (hl : IsReg l) (hγ : IsReg γ) (hγl : γ ∈ l) :
    sUnion (cofPts l γ) = l := ext fun z => by
  rw [mem_sUnion]
  refine ⟨fun ⟨β, hβ, hz⟩ => hl.1.1.trans hz (mem_cofPts.1 hβ).1, fun hz => ?_⟩
  have hS := hl.smallCard (omega_mem_of_isReg_mem hl hγ hγl)
  obtain ⟨α, h1, -, ⟨β, hβ⟩, h2⟩ := statO_cof_eq hS hγ hγl (lam l fun _ => z) ((isFn_lam _).isFunc
    fun x hx => by rwa [app_lam hx])
  have h3 := h2 β hβ
  rw [app_lam (hl.1.1.trans hβ (mem_cofPts.1 h1).1)] at h3
  exact ⟨α, h1, h3⟩

/-- For regular cardinals `γ < λ`, the set of the ordinals `ξ < λ` of cofinality `γ` is a stationary
subset of `P(λ)`: if `g(β) > β` is closed under `f : λ^{<ω} → λ` for all `β < λ`, then every closure
point of `g` is closed under `f`. -/
theorem stat_cofPts (hl : IsReg l) (hγ : IsReg γ) (hγl : γ ∈ l) : Stat (cofPts l γ) := by
  have hO := hl.1
  have hω := omega_mem_of_isReg_mem hl hγ hγl
  rw [stat_iff, sUnion_cofPts hl hγ hγl]
  refine ⟨nonempty_iff.2 ⟨_, hγl⟩, fun f hf => ?_⟩
  obtain ⟨g, hg, h1⟩ := exists_fn (R := fun β α => α ∈ l ∧ succ β ⊆ α ∧ ClosedSeq f α) l
    fun β hβ => exists_closedSeq_ord hl hω hf (hO.2.2 β hβ)
  obtain ⟨α, h2, h3, h4, h5⟩ := statO_cof_eq (hl.smallCard hω) hγ hγl g
    (hg.isFunc fun β hβ => (h1 β hβ).1)
  refine ⟨α, h2, fun s hs => ?_⟩
  have hαO := hO.1.mem h3
  have h6 : ∀ {β}, β ∈ α → succ β ⊆ app g β ∧ ClosedSeq f (app g β) := fun hβ =>
    (h1 _ (hO.1.trans hβ h3)).2
  have hL : IsLim α := ⟨hαO, h4, fun β hβ =>
    (hαO.mem hβ).succ.mem_of_subset_of_mem hαO (h6 hβ).1 (h5 β hβ)⟩
  obtain ⟨β, hβ, h7⟩ := hL.exists_mem_FinSeq hs
  exact hαO.trans ((h6 hβ).2 s (FinSeq_subset
    (fun z hz => (h6 hβ).1 z (mem_succ.2 (.inl hz))) s h7)) (h5 β hβ)

/-- The condition `b` belongs to `ℙ_{<κ}`. -/
theorem cofPts_mem_tow (hl : IsReg l) (hγ : IsReg γ) (hγl : γ ∈ l) (hκ : IsLim κ) (hlκ : l ∈ κ) :
    cofPts l γ ∈ tow none κ :=
  mem_tow_none.2 ⟨isTrans_mem_Vs hκ (fun _ h => (mem_cofPts.1 h).1) (ord_mem_Vs hκ hlκ),
    stat_cofPts hl hγ hγl⟩

section

variable {h : Suits none κ} {G : Generic (towF none κ h)} (hl : IsReg l) (hγ : IsReg γ)
  (hγl : γ ∈ l) (hlκ : l ∈ κ) (hG : cofPts l γ ∈ G)
include hl hγ hγl hlκ hG

/-- For `b ∈ G`, the set `j[λ]` belongs to `j(b)`, by Lemma 1.11(3). -/
theorem im_mem_j_cofPts : im G l ∈ (uf G).j (cofPts l γ) := by
  have h1 := (lemma1_11_3 G (cofPts_mem_tow hl hγ hγl h.lim hlκ)).1 hG
  rwa [sUnion_cofPts hl hγ hγl] at h1

/-- In the ultrapower, `j[λ]` is an ordinal of cofinality `j(γ)`. -/
theorem cof_im_of_cofPts : cof (im G l) = (uf G).j γ :=
  (up_j_iff (P := fun _ c => ∀ ξ, ξ ∈ c 0 → cof ξ = c 1) (by prove_up) (uf G) ![cofPts l γ, γ]).2
    (fun _ hξ => (mem_cofPts.1 hξ).2) _ (im_mem_j_cofPts hl hγ hγl hlκ hG)

theorem im_mem_j_of_cofPts : im G l ∈ (uf G).j l :=
  j_subset_j_iff.2 (fun _ hξ => (mem_cofPts.1 hξ).1) _ (im_mem_j_cofPts hl hγ hγl hlκ hG)

/-- The set `j[λ]` is an ordinal below `j(λ)`, so that `λ` is the critical point of `j`. -/
theorem isCritOf_cofPts : IsCritOf (uf G).j l := by
  have hV := ord_mem_Vs h.lim hlκ
  have h1 := im_mem_j_of_cofPts hl hγ hγl hlκ hG
  have h2 : IsOrd ((uf G).j l) :=
    (up_j_iff (P := fun _ c => IsOrd (c 0)) (by prove_up) (uf G) ![l]).2 hl.1.1
  refine ⟨hl.1.1, fun β hβ z hz => ?_, _, h1, fun β hβ h3 => ?_⟩
  · obtain ⟨x, -, rfl⟩ := (mem_im hV).1 ((h2.mem h1).trans hz ((j_mem_im hV).2 hβ))
    exact ⟨x, j_mem_j_iff.1 hz, rfl⟩
  · exact mem_irrefl _ (h3 ▸ (j_mem_im hV).2 hβ)

/-- In the ultrapower, `λ` is the ordinal `j[λ]`. -/
theorem im_eq_wf_of_cofPts : im G l = wf G l := by
  have h2 : IsOrd ((uf G).j l) :=
    (up_j_iff (P := fun _ c => IsOrd (c 0)) (by prove_up) (uf G) ![l]).2 hl.1.1
  rw [← ot_im_of_isTrans (ord_mem_Vs h.lim hlκ) hl.1.1.1,
    ot_eq_self (h2.mem (im_mem_j_of_cofPts hl hγ hγl hlκ hG)).1]

end

/-- Below the critical point, the embedding is the identity on ordinals and on their subsets. -/
theorem IsCritOf.im_eq {h : Suits none κ} {G : Generic (towF none κ h)} (hc : IsCritOf (uf G).j l)
    (hlκ : l ∈ κ) {β : V} (hβ : β ∈ l) : im G β = (uf G).j β :=
  (im_eq_j_iff (ord_mem_Vs h.lim (h.lim.1.trans hβ hlκ))).2 (hc.2.1 β hβ)

/-- If `2^ξ` is below the critical point, then every subset of `ξ` in the ultrapower is in the
ground model. -/
theorem IsCritOf.exists_eq_wf {h : Suits none κ} {G : Generic (towF none κ h)}
    (hc : IsCritOf (uf G).j l) (hlκ : l ∈ κ) {ξ : V} (hξ : ξ ∈ l) (h2 : SizeLt (power ξ) l)
    {u : (uf G).Ult} (hu : u ⊆ wf G ξ) : ∃ x, x ⊆ ξ ∧ u = wf G x := by
  have hV : ∀ {β}, β ∈ l → β ∈ Vs κ := fun hβ => ord_mem_Vs h.lim (h.lim.1.trans hβ hlκ)
  have hξt := (hc.1.mem hξ).1
  obtain ⟨θ, hθ, h3⟩ := h2
  have h4 := im_eq_j_of_leC (power_mem_Vs h.lim (hV hξ)) (hV hθ) (hc.im_eq hlκ hθ) h3
  have h5 : (uf G).j (power ξ) = power ((uf G).j ξ) :=
    (up_j_iff (P := fun _ c => c 0 = power (c 1)) (by prove_up) (uf G) ![power ξ, ξ]).2 rfl
  have h6 := fun {x} => j_eq_wf_of_subset (x := x) (hV hξ) hξt (hc.im_eq hlκ hξ)
  rw [← h6 (Subset.refl _), ← mem_power, ← h5, ← h4, mem_im (power_mem_Vs h.lim (hV hξ))] at hu
  obtain ⟨x, hx, rfl⟩ := hu
  exact ⟨x, mem_power.1 hx, h6 (mem_power.1 hx)⟩

end

/-- **Example 4.6** (`ex:4.6`). Suppose that `γ < λ < κ` are infinite regular cardinals and `κ` is a
Woodin cardinal. Below the condition `b = {ξ < λ : cof(ξ) = γ}` of `ℙ_{<κ}`, the critical point of
`j` is `λ`, and `λ` has cofinality `γ` in `M = Ult(V, G)`. If `2^ξ < λ`, then all subsets of `ξ` in
`M` are in `V`. The paper prints "below a Woodin cardinal `κ`" for the last cardinal itself. -/
theorem example4_6 {γ l κ : V} (hγ : IsReg γ) (hl : IsReg l) (hγl : γ ∈ l) (hlκ : l ∈ κ)
    (hκ : IsWoodin κ) {h : Suits none κ} : cofPts l γ ∈ tow none κ ∧
    ∀ G : Generic (towF none κ h), cofPts l γ ∈ G →
      im G l ∈ (uf G).j (cofPts l γ) ∧ IsCritOf (uf G).j l ∧ cof (wf G l) = wf G γ ∧
      ∀ ξ, ξ ∈ l → SizeLt (power ξ) l → ∀ u, u ⊆ wf G ξ → ∃ x, u = wf G x := by
  refine ⟨cofPts_mem_tow hl hγ hγl hκ.1.1.1 hlκ, fun G hG => ?_⟩
  have hc := isCritOf_cofPts hl hγ hγl hlκ hG
  refine ⟨im_mem_j_cofPts hl hγ hγl hlκ hG, hc, ?_, fun ξ hξ h1 u hu =>
    (hc.exists_eq_wf hlκ hξ h1 hu).imp fun _ h => h.2⟩
  rw [← im_eq_wf_of_cofPts hl hγ hγl hlκ hG, cof_im_of_cofPts hl hγ hγl hlκ hG]
  exact j_eq_wf_of_subset (ord_mem_Vs h.lim (h.lim.1.trans hγl hlκ)) hγ.1.1.1
    (hc.im_eq hlκ hγl) (Subset.refl _)

/-- **Example 4.6** (`ex:4.6-extension`). These facts hold in `V[G]` also. -/
theorem example4_6_extension {γ l κ : V} (hγ : IsReg γ) (hl : IsReg l) (hγl : γ ∈ l) (hlκ : l ∈ κ)
    (hκ : IsWoodin κ) {h : Suits none κ} (G : Generic (towF none κ h)) (hG : cofPts l γ ∈ G) :
    cof (G.chkEmb l) = G.chkEmb γ ∧
    ∀ ξ, ξ ∈ l → SizeLt (power ξ) l → ∀ u, u ⊆ G.chkEmb ξ → ∃ x, u = G.chkEmb x := by
  obtain ⟨-, π, hπ, h1, -, h2⟩ := corollary3_11 hκ G
  obtain ⟨-, h3⟩ := example4_6 hγ hl hγl hlκ hκ (h := h)
  obtain ⟨-, hc, h4, -⟩ := h3 G hG
  have hL : IsLim (G.chkEmb κ) := G.chkEmb.isLim_iff.2 h.lim
  have hV : ∀ {β}, β ∈ κ → G.chkEmb β ∈ Vs (G.chkEmb κ) := fun hβ =>
    ord_mem_Vs hL (G.chkEmb.mem_iff.2 hβ)
  have hO : ∀ {β}, β ∈ κ → π (wf G β) = G.chkEmb β := fun hβ => hπ.map_wf (ord_mem_Vs h.lim hβ)
  have hγκ := h.lim.1.trans hγl hlκ
  constructor
  · have h5 := hπ.emb.map_cof (isOrd_wf hl.1.1).1 fun β hβ f hf => by
      rw [h4] at hβ
      obtain ⟨ξ, hξ, rfl⟩ := (mem_wf (ord_mem_Vs h.lim hγκ)).1 hβ
      have hξκ := h.lim.1.trans hξ hγκ
      rw [hπ.emb_apply, hπ.emb_apply, hO hξκ, hO hlκ] at hf
      obtain ⟨u, -, h6⟩ := (h2 f).1 (isTrans_mem_Vs hL hf.1 (prod_mem_Vs hL (hV hξκ) (hV hlκ)))
      exact ⟨u, h6⟩
    rwa [h4, hπ.emb_apply, hπ.emb_apply, hO hlκ, hO hγκ] at h5
  · intro ξ hξ h5 u hu
    have hξκ := h.lim.1.trans hξ hlκ
    obtain ⟨v, -, rfl⟩ := (h2 u).1 (isTrans_mem_Vs hL hu (hV hξκ))
    rw [← hO hξκ, ← hπ.emb_apply, ← hπ.emb_apply, hπ.emb.subset_iff] at hu
    obtain ⟨x, hx, rfl⟩ := hc.exists_eq_wf hlκ hξ h5 hu
    exact ⟨x, hπ.map_wf (isTrans_mem_Vs h.lim hx (ord_mem_Vs h.lim hξκ))⟩

/-- The condition `a` of Example 4.7: the set of the `X ≺ V_κ` such that `ot(X ∩ κ) = κ` and the
transitive collapse of `X` is constructible from a real. The paper prints "`ot(X ∩ κ)`" without
"`= κ`". -/
noncomputable def realColl (κ : V) : V :=
  sep (power (Vs κ)) fun X => IsElemSub X (Vs κ) ∧ ot (X ∩ κ) = κ ∧ ∃ r, r ∈ Rl V ∧ InL r (ot X)

/-- **Example 4.7** (`ex:4.7`). If `κ` is a measurable cardinal, then the set `a` of the `X ≺ V_κ`
such that `ot(X ∩ κ) = κ` and the transitive collapse of `X` is constructible from a real is
stationary. -/
theorem example4_7 {κ : V} (hκ : IsMeasurable κ) :
    IsStatIn (power (Vs κ)) (Vs κ) (realColl κ) := by
  sorry

/-- **Example 4.7** (`ex:4.7-extension`). If `δ > κ` is a Woodin cardinal, then forcing with
`ℙ_{<δ}` below `a` adds a real from which `V_κ` is constructible. The associated embedding maps `κ`
to `κ`, and `κ` is still measurable in `M` and in `V[G]`. -/
theorem example4_7_extension {κ δ : V} (hκ : IsMeasurable κ) (hδ : IsWoodin δ) (hκδ : κ ∈ δ)
    {h : Suits none δ} (G : Generic (towF none δ h)) (hG : realColl κ ∈ G) :
    (∃ r, r ∈ Rl G.Ext ∧ InL r (G.chkEmb (Vs κ))) ∧ (uf G).j κ = wf G κ ∧
      IsMeasurable (wf G κ) ∧ IsMeasurable (G.chkEmb κ) := by
  sorry

end Larson2012
