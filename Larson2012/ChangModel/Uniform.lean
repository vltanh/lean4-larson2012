module

public import Larson2012.ChangModel.Definability
public import SetModel.Forcing.UniformRelation
public import SetModel.SetTheory.ModelsOfZFC
public import SetModel.SetTheory.ReflectingExtension
public import SetModel.StationaryTower.HullPair
public import SetModel.UniversallyBaire.CollapseReduction
public import SetModel.UniversallyBaire.RealQuantifiers

/-!
# Uniform definitions for the Chang model and the regularity properties

The notions of `Larson2012.ChangModel.Defs` are given by the same formulas in all models of ZF, and
so is the truth of a uniformly definable notion in the Chang model (`UP.relP_Chang`).

`exists_countable_ext` transfers a uniformly definable statement that is true in an extension by
`Col(ω, <κ)`, for an inaccessible cardinal `κ`, to such an extension of a countable model of ZFC.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

section Uniform

variable {n : ℕ} {f g h : ∀ A : ZModel.{u}, (Fin n → A) → A}

@[defnu] protected theorem UP.inChang (hf : UT f) : UP fun A c => InChang (f A c) := by
  unfold Larson2012.InChang; prove_up

@[defnu] protected theorem UP.isPerfTree (hf : UT f) : UP fun A c => IsPerfTree (f A c) := by
  unfold Larson2012.IsPerfTree; prove_up

@[defnu] protected theorem UT.branches (hf : UT f) : UT fun A c => branches (f A c) := by
  unfold Larson2012.branches; prove_up

@[defnu] protected theorem UP.hasPSP (hf : UT f) : UP fun A c => HasPSP (f A c) := by
  unfold Larson2012.HasPSP; prove_up

@[defnu] protected theorem UT.openR : UT fun A (_ : Fin n → A) => openR A := by
  unfold Larson2012.openR IsOpenR; prove_up

@[defnu] protected theorem UT.cantor : UT fun A (_ : Fin n → A) => cantor A := by
  unfold Larson2012.cantor; prove_up

@[defnu] protected theorem UT.clopen (hf : UT f) (hg : UT g) :
    UT fun A c => clopen (f A c) (g A c) := by unfold Larson2012.clopen; prove_up

@[defnu] protected theorem UP.outLe (hf : UT f) (hg : UT g) :
    UP fun A c => OutLe (f A c) (g A c) := by unfold Larson2012.OutLe; prove_up

@[defnu] protected theorem UP.lebMeas (hf : UT f) : UP fun A c => LebMeas (f A c) := by
  unfold Larson2012.LebMeas; prove_up

@[defnu] protected theorem UP.hasBP' (hf : UT f) (hg : UT g) (hh : UT h) :
    UP fun A c => HasBP (f A c) (g A c) (h A c) := by unfold HasBP IsNwd; prove_up

@[defnu] protected theorem UP.isInacc' (hf : UT f) : UP fun A c => IsInacc (f A c) := by
  unfold IsInacc; prove_up

/-- Over ZF the theory ZFC is one sentence. -/
@[defnu] protected theorem UP.isZFC : UP fun M (_ : Fin n → M) => IsZFC M := by
  have h : UP fun M (_ : Fin n → M) => ∀ x : M, (∀ w, w ∈ x → ∃ y, y ∈ w) →
      (∀ w w', w ∈ x → w' ∈ x → (∃ z, z ∈ w ∧ z ∈ w') → w = w') →
        ∃ c : M, ∀ w, w ∈ x → ∃ y, ∀ z, z ∈ c ∧ z ∈ w ↔ z = y := by prove_up
  exact h.congr fun M _ => ⟨fun h => h.choice, fun h => { choice := h }⟩

end Uniform

section Rel

variable {n k : ℕ} {Φ : ∀ A : ZModel.{u}, (Fin k → A) → Prop}

/-- The truth of a uniformly definable notion in the Chang model is uniformly definable. -/
@[defnu] theorem UP.relP_Chang {w : ∀ A : ZModel.{u}, (Fin n → A) → Fin k → A} (hΦ : UP Φ)
    (hw : ∀ i, UT fun A c => w A c i) : UP fun A c => relP (InChang (V := A)) Φ (w A c) :=
  haveI : ∀ (A : ZModel.{u}) (_ : A), IsZF (classSub (InChang (V := A))) := fun _ _ => isZF_chang
  SetModel.UP.relP (N := fun _ _ x => InChang x) (by prove_up) hΦ (p := fun _ _ => ∅) (by prove_up)
    (w := fun i A c => w A c i) hw

@[defn] theorem DP.relP_Chang {V : Type u} [L.Structure V] [IsZF V]
    {w : (Fin n → V) → Fin k → V} (hΦ : UP Φ) (hw : ∀ i, DT fun c => w c i) :
    DP fun c => relP (InChang (V := V)) Φ (w c) :=
  ((Larson2012.UP.relP_Chang (w := fun _ (c : Fin k → _) i => c i) hΦ fun i => .var i).dp
    ⟨V⟩).subst (t := fun i c => w c i) hw

end Rel

/-- **Reduction to countable models.** If a uniformly definable statement is true in an extension of
`V` by `Col(ω, <κ)`, for an inaccessible cardinal `κ`, then it is true in an extension of the same
kind of a countable model of ZFC. -/
theorem exists_countable_ext {V : Type u} [L.Structure V] [IsZFC V] {κ : V} (hκ : IsInacc κ)
    (G : Generic (levyCol κ)) {n : ℕ} {Q : ∀ M : ZModel.{u}, (Fin n → M) → Prop} (hQ : UP Q)
    (a : Fin n → G.Ext) (h : Q ⟨G.Ext⟩ a) :
    ∃ (W : Type u) (_ : L.Structure W) (_ : IsZFC W) (_ : Countable W) (κ' : W) (_ : IsInacc κ')
      (G' : Generic (levyCol κ')) (a' : Fin n → G'.Ext), Q ⟨G'.Ext⟩ a' := by
  choose v hv using fun i => G.val_surjective (a i)
  obtain rfl : (fun i => G.val (v i)) = a := funext hv
  obtain ⟨φ, hφ⟩ := hQ
  obtain ⟨p, -, h1⟩ := (G.realize_iff φ v).1 ((hφ ⟨G.Ext⟩ _).1 h)
  have hinf : Infinite V := infinite_of_isZF
  obtain ⟨S, hS, hc⟩ := Language.exists_elementarySubstructure_card_eq L
    (insert κ (insert p (Set.range v))) Cardinal.aleph0.{u} le_rfl
    (by simp)
    (by simpa using card_L_le) (by simp)
  have hc : Countable S := Cardinal.mk_le_aleph0_iff.1 (by simpa using hc.le)
  have hκS : κ ∈ S := hS (.inl rfl)
  have hpS : p ∈ S := hS (.inr (.inl rfl))
  have hvS : ∀ i, v i ∈ S := fun i => hS (.inr (.inr ⟨i, rfl⟩))
  let e : S ↪ₑ[L] V := Sub.inc S
  let κ' : S := ⟨κ, hκS⟩
  have hκ' : IsInacc κ' :=
    (UP.map_iff (P := fun _ c => IsInacc (c 0)) (by prove_up) e ![κ']).1 hκ
  have h2 : e (colP κ') = colP κ :=
    UT.map_eq (f := fun _ c => colP (c 0)) (by prove_up) e ![κ']
  have h3 : e (colR κ') = colR κ :=
    UT.map_eq (f := fun _ c => colR (c 0)) (by prove_up) e ![κ']
  have h4 : Forces (colP κ') (colR κ') φ ⟨p, hpS⟩ fun i => (⟨v i, hvS i⟩ : S) := by
    rw [← forces_map e, h2, h3]; exact h1
  obtain ⟨G', hG'⟩ := exists_generic (levyCol κ') h4.mem
  exact ⟨S, inferInstance, inferInstance, hc, κ', hκ', G', _,
    (hφ ⟨G'.Ext⟩ _).2 ((G'.realize_iff φ _).2 ⟨_, hG', h4⟩)⟩

end Larson2012
