module

public import Larson2012.Basic.SetTheory.DefinableCollapse
public import Larson2012.Basic.SetTheory.InaccessibleLevels
public import Larson2012.CompletelyJonsson.CollapsedSubmodels
public import SetModel.HODWoodin.BoundedWoodin
public import SetModel.SetTheory.LevyLevels
public import SetModel.SetTheory.RankAlgebra

/-!
# `Σ₁` statements in `V_κ` for an inaccessible cardinal `κ`

* `S1.holds_Vs`: a `Σ₁` statement with parameters in `V_κ` that is true in `V` is true in `V_κ`, by
  the transitive collapse of an elementary submodel of a level of `V` that contains a witness.
* `IsInacc.mem_Lv_of_inL`: thus an element of `V_κ` that belongs to `L(A)`, for some `A ∈ V_κ`,
  belongs to `L_κ(A)`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language Larson2012

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] {κ : V}

/-- **Reflection of `Σ₁` statements.** For an inaccessible cardinal `κ` a `Σ₁` statement with
parameters in `V_κ` that is true in `V` is true in `V_κ`. -/
theorem S1.holds_Vs {n : ℕ} {P : ∀ A : ZModel.{u}, (Fin n → A) → Prop} (h : S1 P)
    (hκ : IsInacc κ) [IsZF (setSub (Vs κ))] (c : Fin n → setSub (Vs κ))
    (hP : P ⟨V⟩ fun i => (c i : V)) : P ⟨setSub (Vs κ)⟩ c := by
  have hL : IsLim κ := hκ.1.1
  obtain ⟨φ, -, -, h1, h2⟩ := h.exists_rIn
  obtain ⟨t, ht⟩ := h2 ⟨V⟩ _ hP
  -- a level of `V_κ` that contains the parameters
  have hsq : SetModel.sq (fun i => (c i : V)) ∈ FinSeq (Vs κ) :=
    sq_mem_FinSeq fun i => (c i).property
  obtain ⟨γ, hγ, h3⟩ := exists_Vs_of_FinSeq hL hsq
  have hc : ∀ i, (c i : V) ∈ Vs γ := fun i => by
    obtain ⟨k, -, h4⟩ := mem_FinSeq.1 h3
    have h5 := isFunc_sq (M := Vs κ) fun i => (c i).property
    obtain rfl : k = num n := h4.dom_eq.symm.trans h5.dom_eq
    rw [← app_sq (M := Vs κ) (fun i => (c i).property) i]
    exact h4.app_mem (num_mem_num i.2)
  -- an elementary submodel that contains this level and a witness
  obtain ⟨l, g, hl, h4, hB⟩ := exists_isAlg_mem (upair (Vs γ) t)
  have hT := isTrans_Vs hl.1
  have hs := hκ.smallCard
  obtain ⟨H, hH⟩ : ∃ H, H = Hull (Vs l) g (upair (Vs γ) t) (Vs γ ∪ upair t t) := ⟨_, rfl⟩
  have hS : Vs γ ∪ upair t t ⊆ H := hH ▸ subset_Hull
  have hE : IsElemSub H (Vs l) := hH ▸ IsElem.isElemSub hl hB (isElem_Hull hB (fun z hz =>
    (mem_union.1 hz).elim (hT _ (hT _ h4 _ (by simp)) z) fun hz => by
      obtain rfl : z = t := by simpa using hz
      exact hT _ h4 _ (by simp)) ⟨t, by simp⟩)
  have hsz : SizeLt H κ := hH ▸ sizeLt_Hull hs (hs.union (hκ.sizeLt_Vs hγ) (hs.singleton t))
  have hcH : ∀ i, (c i : V) ∈ H := fun i => hS _ (mem_union.2 (.inl (hc i)))
  have htH : t ∈ H := hS _ (by simp)
  have h5 : RIn (ot H) φ fun i => (c i : V) := by
    have h6 := (rIn_ot (hE.isExt hT) φ hcH).2 ((hE.rIn_iff φ hcH).2
      (ht (Vs l) hT (fun i => hE.1 _ (hcH i)) (hE.1 _ htH)))
    rwa [show (fun i => col H (c i : V)) = fun i => (c i : V) from funext fun i =>
      col_eq_self (isTrans_Vs (hL.1.mem hγ)) (fun z hz => hS _ (mem_union.2 (.inl hz)))
        (isTrans_Vs (hL.1.mem hγ) _ (hc i))] at h6
  -- the collapse belongs to `V_κ`
  have hN : ot H ∈ Vs κ := hκ.mem_Vs_of_isTrans (isTrans_ot H) (SizeLt.mono
    (leC_of_surj (F := col H) fun y hy => by
      obtain ⟨x, hx, h6⟩ := mem_ot.1 hy; exact ⟨x, hx, h6.symm⟩) hsz)
  let e := setEmb (isTrans_Vs hL.1)
  refine h1 ⟨setSub (Vs κ)⟩ ⟨ot H, hN⟩ c (e.isTrans_iff.1 (isTrans_ot H)) (fun i => ?_)
    ((e.rIn_iff φ c).1 h5)
  have h7 := col_mem_ot (hcH i)
  rw [col_eq_self (isTrans_Vs (hL.1.mem hγ)) (fun z hz => hS _ (mem_union.2 (.inl hz)))
    (isTrans_Vs (hL.1.mem hγ) _ (hc i))] at h7
  exact (SetModel.coe_mem_coe (x := c i) (y := ⟨ot H, hN⟩)).1 h7

/-- For an inaccessible cardinal `κ` and `A ∈ V_κ`, the elements of `V_κ` that belong to `L(A)`
belong to `L_κ(A)`. -/
theorem IsInacc.mem_Lv_of_inL (hκ : IsInacc κ) {A x : V} (hA : A ∈ Vs κ) (hx : x ∈ Vs κ)
    (h : InL A x) : x ∈ Lv A κ := by
  have := hκ.isZFC_Vs
  have h0 : D1 fun (A : ZModel.{u}) (c : Fin 3 → A) => IsOrd (c 2) ∧ c 1 ∈ Lv (c 0) (c 2) := by
    prove_s1
  have h1 : S1 fun (A : ZModel.{u}) (c : Fin 2 → A) => InL (c 0) (c 1) :=
    (S1.ex (P := fun A c α => IsOrd α ∧ c 1 ∈ Lv (c 0) α) h0.pos).congr fun _ _ => Iff.rfl
  obtain ⟨α, hα, h2⟩ : InL (⟨A, hA⟩ : setSub (Vs κ)) ⟨x, hx⟩ :=
    h1.holds_Vs hκ ![⟨A, hA⟩, ⟨x, hx⟩] h
  let e := setEmb (isTrans_Vs hκ.1.1.1)
  have h3 : x ∈ Lv A (α : V) := by
    have h4 := e.mem_iff.2 h2
    rwa [e.map_Lv] at h4
  have h4 := (mem_Vs hκ.1.1.1).1 α.property
  rw [rk_ord (show IsOrd (α : V) from e.isOrd_iff.2 hα)] at h4
  exact Lv_mono (hκ.1.1.1.1 _ h4) _ h3

end SetModel
