module

public import Larson2012.Basic.SetTheory.BoundedSequences
public import Larson2012.Basic.SetTheory.CodeDerivations
public import SetModel.Determinacy.RealCodes

/-!
# Recursion and digits of reals in predicates with quantifiers over the hereditarily finite sets

A computation by recursion on the natural numbers has a finite table, which is an element of `V_ω`.
So the graph of a function that is defined by recursion from a function on the natural numbers is
given by a `Δ₀` formula with the parameter `V_ω` (`HP.natRec`).

The rows of a real `x` in the sense of `SetModel.row` have digits that are digits of `x`. The places
are given by the function `pos`: the digit `k` of `od x i` is the digit `pos i k` of `x` (`app_od`),
and the graph of `pos` is given by a `Δ₀` formula with the parameter `V_ω` (`HP.pos`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

/-! ### Recursion -/

/-- **Recursion.** The table of the values up to `i` is hereditarily finite. -/
theorem HP.natRec {n : ℕ} {G : ∀ A : ZModel.{u}, (Fin n → A) → Prop} [IsCx G]
    {H : ∀ A : ZModel.{u}, A → A} (hd : ∀ A : ZModel.{u}, DT fun c : Fin 2 → A => H A (c 1))
    (hω : ∀ (A : ZModel.{u}) (x : A), x ∈ (omega : A) → H A x ∈ (omega : A))
    (hH : HP (CxH (CxH CxB)) fun A c => c 1 ∈ (omega : A) ∧ c 2 = H A (c 1))
    {a i y : ∀ A : ZModel.{u}, (Fin n → A) → A} (ha : HT G a) (hi : HT G i) (hy : HT G y) :
    HP G fun A c => (a A c ∈ (omega : A) ∧ i A c ∈ (omega : A)) ∧
      y A c = natRec (a A c) (fun _ r => H A r) (i A c) := by
  refine HP.comp₃ (R := fun A a i y => (a ∈ (omega : A) ∧ i ∈ (omega : A)) ∧
    y = SetModel.natRec a (fun _ r => H A r) i) ?_ ha hi hy
  have h1 : HP (CxH (CxH (CxH CxB))) fun A c => (c 1 ∈ (omega : A) ∧ c 2 ∈ (omega : A)) ∧
      ∃ t, t ∈ Vs (omega : A) ∧ app t ∅ = c 1 ∧ (∀ j, j ∈ c 2 →
        app t j ∈ (omega : A) ∧ app t (succ j) = H A (app t j)) ∧ c 3 = app t (c 2) := by
    have h2 : HP (CxH (CxH (CxH (CxH (CxH CxB))))) fun A c =>
        app (c 4) (c 5) ∈ (omega : A) ∧ app (c 4) (succ (c 5)) = H A (app (c 4) (c 5)) :=
      HP.comp₂ (R := fun A x y => x ∈ (omega : A) ∧ y = H A x) hH (by prove_ht) (by prove_ht)
    refine .and (by prove_hp) (.bex (.and ?_ (.and (.ballT ?_ h2) ?_)))
    · prove_hp
    · prove_ht
    · prove_hp
  refine h1.congr fun A c hc => and_congr_right fun ⟨ha, hi⟩ => ?_
  have hHA : ∀ {n : ℕ} {f : (Fin n → A) → A}, DT f → DT fun c => H A (f c) := fun hf =>
    (hd A).subst (t := fun _ => _) fun _ => hf
  have hr : DT fun c : Fin 2 → A => H A (c 1) := hd A
  have h3 : ∀ j, j ∈ (omega : A) → SetModel.natRec (c 1) (fun _ r => H A r) j ∈ (omega : A) :=
    fun j hj => omega_induction (P := fun j => SetModel.natRec (c 1) (fun _ r => H A r) j ∈
      (omega : A)) (by prove_def) (by rwa [natRec_empty hr])
        (fun j hj ih => by rw [natRec_succ hr hj]; exact hω A _ ih) hj
  have hsi : ∀ {j}, j ∈ succ (c 2) → j ∈ (omega : A) := fun hj =>
    mem_omega_subset (succ_mem_omega hi) _ hj
  constructor
  · intro h4
    obtain ⟨t, ht⟩ : ∃ t, t = lam (succ (c 2)) fun j =>
      SetModel.natRec (c 1) (fun _ r => H A r) j := ⟨_, rfl⟩
    have h5 : ∀ j, j ∈ succ (c 2) → app t j = SetModel.natRec (c 1) (fun _ r => H A r) j :=
      fun j hj => ht ▸ app_lam hj
    have h6 : IsFunc t (succ (c 2)) omega := (ht ▸ isFn_lam _ : IsFn t (succ (c 2))).isFunc
      fun j hj => by rw [h5 j hj]; exact h3 j (hsi hj)
    refine ⟨t, h6.mem_Vs_omega (succ_mem_omega hi) omega_subset_Vs_omega, ?_, fun j hj => ?_, ?_⟩
    · rw [h5 ∅ (empty_mem_succ hi), natRec_empty hr]
    · have hj' : succ j ∈ succ (c 2) := succ_mem_succ_of_mem (isOrd_of_mem_omega hi) hj
      rw [h5 _ (mem_succ.2 (.inl hj)), h5 _ hj', natRec_succ hr (mem_omega_subset hi _ hj)]
      exact ⟨h3 j (mem_omega_subset hi _ hj), rfl⟩
    · rw [h5 _ (mem_succ.2 (.inr rfl)), h4]
  · rintro ⟨t, -, h4, h5, h6⟩
    have h7 : ∀ j, j ∈ (omega : A) → j ∈ succ (c 2) →
        app t j = SetModel.natRec (c 1) (fun _ r => H A r) j := fun j hj =>
      omega_induction (P := fun j => j ∈ succ (c 2) →
        app t j = SetModel.natRec (c 1) (fun _ r => H A r) j) (by prove_def)
        (fun _ => by rw [h4, natRec_empty hr]) (fun j hj ih h8 => by
          have h9 := mem_of_succ_mem_succ (isOrd_of_mem_omega hi) h8
          rw [(h5 j h9).2, ih (mem_succ.2 (.inl h9)), natRec_succ hr hj]) hj
    rw [h6, h7 _ hi (mem_succ.2 (.inr rfl))]

/-! ### Digits -/

/-- The place in `x` of the digit `k` of the real `od x i`. -/
noncomputable def pos {V : Type u} [L.Structure V] [IsZF V] (i k : V) : V :=
  natRec k (fun _ r => succ (dbl r)) i

section

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ} {i k x : V}

@[defn] protected theorem DT.pos {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DT fun c => pos (f c) (g c) := by unfold SetModel.pos; prove_def

theorem pos_empty (k : V) : pos ∅ k = k := natRec_empty (by prove_def)

theorem pos_succ (hi : i ∈ (omega : V)) (k : V) : pos (succ i) k = succ (dbl (pos i k)) :=
  natRec_succ (H := fun _ r => succ (dbl r)) (by prove_def) hi

theorem pos_mem (hi : i ∈ (omega : V)) (hk : k ∈ (omega : V)) : pos i k ∈ (omega : V) :=
  omega_induction (P := fun i => pos i k ∈ (omega : V)) (by prove_def) (by rwa [pos_empty])
    (fun i hi ih => by rw [pos_succ hi]; exact succ_mem_omega (dbl_mem ih)) hi

/-- The digits of the real that remains after the odd half of `x` is taken `i` times. -/
theorem app_od (hi : i ∈ (omega : V)) (hk : k ∈ (omega : V)) : app (od x i) k = app x (pos i k) :=
  omega_induction (P := fun i => ∀ x, app (od x i) k = app x (pos i k)) (by prove_def)
    (fun x => by rw [od_empty, pos_empty]) (fun i hi ih x => by
      rw [← od_odd x hi, ih, app_odd (pos_mem hi hk), pos_succ hi]) hi x

end

section

variable {n : ℕ} {G : ∀ A : ZModel.{u}, (Fin n → A) → Prop} [IsCx G]
  {i k y : ∀ A : ZModel.{u}, (Fin n → A) → A}

theorem HP.dbl (hk : HT G k) (hy : HT G y) :
    HP G fun A c => k A c ∈ (omega : A) ∧ y A c = dbl (k A c) :=
  (HP.natRec (H := fun _ x => succ (succ x)) (fun A => by prove_def)
    (fun A x hx => succ_mem_omega (succ_mem_omega hx)) (by prove_hp) .empty hk hy).congr
      fun A c _ => and_congr_left' (and_iff_right empty_mem_omega).symm

theorem HP.pos (hi : HT G i) (hk : HT G k) (hy : HT G y) :
    HP G fun A c => (k A c ∈ (omega : A) ∧ i A c ∈ (omega : A)) ∧ y A c = pos (i A c) (k A c) :=
  HP.natRec (H := fun _ x => succ (SetModel.dbl x)) (fun A => by prove_def)
    (fun A x hx => succ_mem_omega (dbl_mem hx)) ((HP.bex (P := fun A c m =>
      (c 1 ∈ (omega : A) ∧ m = SetModel.dbl (c 1)) ∧ c 2 = succ m)
        (.and (.dbl (by prove_ht) (by prove_ht)) (by prove_hp))).congr fun A c hc =>
          ⟨fun h => ⟨_, omega_subset_Vs_omega _ (dbl_mem h.1), ⟨h.1, rfl⟩, h.2⟩,
            by rintro ⟨_, -, ⟨h1, rfl⟩, h2⟩; exact ⟨h1, h2⟩⟩) hk hi hy

end

end SetModel
