module

public import Larson2012.Sharps.TheoryConditions
public import Larson2012.Basic.SetTheory.BoundedSequences

/-!
# The conditions on `A^#` are given by a `Δ₀` formula (Section 7)

One `Δ₀` formula says of `V_ω`, the set `S = FinSeq (A ∪ ω)` and the theory `B` that `IsThy S B`
holds (`exists_delta0_isThy`). The definitions of the relations between terms have only quantifiers
over `V_ω` and `S`. The same is true if `B` is not a parameter, but a set that is defined from the
parameters (`BddPairs`, `hp_isThy`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

variable {n : ℕ} {G : ∀ A : ZModel.{u}, (Fin n → A) → Prop} [IsCx G]

theorem ht_cTop : HT G fun _ _ => cTop := by unfold cTop; prove_ht

theorem ht_cVar : HT G fun _ _ => cVar := by unfold cVar; prove_ht

theorem ht_cEmp : HT G fun _ _ => cEmp := by unfold cEmp; prove_ht

macro_rules
  | `(tactic| ht_step) => `(tactic| first
    | with_reducible exact ht_cTop
    | with_reducible exact ht_cVar
    | with_reducible exact ht_cEmp)

/-! ### The theory

The conditions on the theory `B` use `B` only in statements `(y, q) ∈ B` for `y ∈ V_ω`. So `B` can
be a set that is defined from the parameters, if a `Δ₀` formula defines these statements. -/

/-- One `Δ₀` formula says of `V_ω`, `y ∈ V_ω`, `q` and `b₁`, `b₂`, `b₃` that `(y, q)` is an element
of the set `β(b₁, b₂, b₃)`. -/
class BddPairs (β : ∀ A : ZModel.{u}, A → A → A → A) : Prop where
  hp : HP (CxV (CxV (CxV (CxV (CxH CxB))))) fun A c =>
    opair (c 1) (c 2) ∈ β A (c 3) (c 4) (c 5)

/-- The set `B` is `β(b₁, b₂, b₃)` for some variables, where `β` is as in `BddPairs`. -/
def VrT (B : ∀ A : ZModel.{u}, (Fin n → A) → A) : Prop :=
  ∃ β b₁ b₂ b₃, B = (fun A c => β A (b₁ A c) (b₂ A c) (b₃ A c)) ∧ BddPairs β ∧
    Vr b₁ ∧ Vr b₂ ∧ Vr b₃

/-- A variable is an example. -/
instance : BddPairs.{u} fun _ b _ _ => b := ⟨by prove_hp⟩

theorem hp_opairMemT {B y q : ∀ A : ZModel.{u}, (Fin n → A) → A} (hy : HT G y) (hq : Vr q)
    (hB : VrT B) : HP G fun A c => opair (y A c) (q A c) ∈ B A c := by
  obtain ⟨β, b₁, b₂, b₃, rfl, hβ, h₁, h₂, h₃⟩ := hB
  exact HP.compM (k := 1) (l := 4) (R := fun A x z => opair (x 0) (z 0) ∈ β A (z 1) (z 2) (z 3))
    (hβ.hp.mono fun _ _ h => ⟨h.1, h.2 0⟩) (f := ![y]) (g := ![q, b₁, b₂, b₃])
    (fun i => by fin_cases i; assumption) fun i => by fin_cases i <;> assumption

macro_rules
  | `(tactic| hp_args) => `(tactic| first
    | exact ⟨_, _, _, _, rfl, inferInstance, ⟨_, fun _ _ => rfl⟩, ⟨_, fun _ _ => rfl⟩,
        ⟨_, fun _ _ => rfl⟩⟩
    | fail)

macro_rules
  | `(tactic| hp_step) => `(tactic| first
    | (with_reducible refine hp_opairMemT ?_ ?_ ?_) <;> hp_args
    | fail)

/-! ### The relations between terms -/

section Relations

variable {S B d e C F q q' i c c' c'' s s' s'' w C' F' : ∀ A : ZModel.{u}, (Fin n → A) → A}

theorem hp_tr (hB : VrT B) (hd : HT G d) (hC : HT G C) (hF : HT G F) (hq : Vr q) :
    HP G fun A x => Tr (B A x) (d A x) (C A x) (F A x) (q A x) := by
  obtain ⟨β, b₁, b₂, b₃, rfl, hβ, h₁, h₂, h₃⟩ := hB
  have h : HP (CxV (CxV (CxV (CxV (CxH (CxH (CxH CxB))))))) fun A x =>
      Tr (β A (x 4) (x 5) (x 6)) (x 1) (x 2) (x 3) (x 7) := by unfold Tr; prove_hp
  exact HP.compM (k := 3) (l := 4)
    (R := fun A x z => Tr (β A (z 0) (z 1) (z 2)) (x 0) (x 1) (x 2) (z 3))
    (h.mono fun _ _ h => ⟨⟨⟨h.1, h.2 0⟩, h.2 1⟩, h.2 2⟩)
    (f := ![d, C, F]) (g := ![b₁, b₂, b₃, q]) (fun i => by fin_cases i <;> assumption)
    fun i => by fin_cases i <;> assumption

macro_rules
  | `(tactic| hp_step) => `(tactic| first
    | (with_reducible refine hp_tr ?_ ?_ ?_ ?_ ?_) <;> hp_args
    | fail)

theorem hp_isTm (hC : HT G C) (hF : HT G F) (hq : Vr q) (hi : HT G i) (hc : HT G c) (hs : Vr s) :
    HP G fun A x => IsTm (C A x) (F A x) (q A x) (i A x) (c A x) (s A x) :=
  HP.compM (k := 4) (l := 2) (R := fun _ x z => IsTm (x 0) (x 1) (z 0) (x 2) (x 3) (z 1))
    ((show HP (CxV (CxV (CxH (CxH (CxH (CxH CxB)))))) fun _ x =>
      IsTm (x 1) (x 2) (x 5) (x 3) (x 4) (x 6) by
        unfold IsTm; prove_hp).mono fun _ _ h => ⟨⟨⟨⟨h.1, h.2 0⟩, h.2 1⟩, h.2 2⟩, h.2 3⟩)
    (f := ![C, F, i, c]) (g := ![q, s]) (fun i => by fin_cases i <;> assumption)
    fun i => by fin_cases i <;> assumption

macro_rules
  | `(tactic| hp_step) => `(tactic| first
    | (with_reducible refine hp_isTm ?_ ?_ ?_ ?_ ?_ ?_) <;> hp_args
    | fail)

theorem hp_tr₁ (hS : Vr S) (hB : VrT B) (he : HT G e) (hc : HT G c) (hs : Vr s) :
    HP G fun A x => Tr₁ (S A x) (B A x) (e A x) (c A x) (s A x) := by
  obtain ⟨β, b₁, b₂, b₃, rfl, hβ, h₁, h₂, h₃⟩ := hB
  have h : HP (CxV (CxV (CxV (CxV (CxV (CxH (CxH CxB))))))) fun A x =>
      Tr₁ (x 3) (β A (x 4) (x 5) (x 6)) (x 1) (x 2) (x 7) := by unfold Tr₁; prove_hp
  exact HP.compM (k := 2) (l := 5)
    (R := fun A x z => Tr₁ (z 0) (β A (z 1) (z 2) (z 3)) (x 0) (x 1) (z 4))
    (h.mono fun _ _ h => ⟨⟨h.1, h.2 0⟩, h.2 1⟩)
    (f := ![e, c]) (g := ![S, b₁, b₂, b₃, s]) (fun i => by fin_cases i <;> assumption)
    fun i => by fin_cases i <;> assumption

macro_rules
  | `(tactic| hp_step) => `(tactic| first
    | (with_reducible refine hp_tr₁ ?_ ?_ ?_ ?_ ?_) <;> hp_args
    | fail)

theorem hp_tr₂ (hS : Vr S) (hB : VrT B) (he : HT G e) (hc : HT G c) (hs : Vr s) (hc' : HT G c')
    (hs' : Vr s') : HP G fun A x =>
      Tr₂ (S A x) (B A x) (e A x) (c A x) (s A x) (c' A x) (s' A x) := by
  obtain ⟨β, b₁, b₂, b₃, rfl, hβ, h₁, h₂, h₃⟩ := hB
  have h : HP (CxV (CxV (CxV (CxV (CxV (CxV (CxH (CxH (CxH CxB))))))))) fun A x =>
      Tr₂ (x 4) (β A (x 5) (x 6) (x 7)) (x 1) (x 2) (x 8) (x 3) (x 9) := by unfold Tr₂; prove_hp
  exact HP.compM (k := 3) (l := 6)
    (R := fun A x z => Tr₂ (z 0) (β A (z 1) (z 2) (z 3)) (x 0) (x 1) (z 4) (x 2) (z 5))
    (h.mono fun _ _ h => ⟨⟨⟨h.1, h.2 0⟩, h.2 1⟩, h.2 2⟩)
    (f := ![e, c, c']) (g := ![S, b₁, b₂, b₃, s, s']) (fun i => by fin_cases i <;> assumption)
    fun i => by fin_cases i <;> assumption

macro_rules
  | `(tactic| hp_step) => `(tactic| first
    | (with_reducible refine hp_tr₂ ?_ ?_ ?_ ?_ ?_ ?_ ?_) <;> hp_args
    | fail)

theorem hp_tr₃ (hS : Vr S) (hB : VrT B) (he : HT G e) (hc : HT G c) (hs : Vr s) (hc' : HT G c')
    (hs' : Vr s') (hc'' : HT G c'') (hs'' : Vr s'') : HP G fun A x =>
      Tr₃ (S A x) (B A x) (e A x) (c A x) (s A x) (c' A x) (s' A x) (c'' A x) (s'' A x) := by
  obtain ⟨β, b₁, b₂, b₃, rfl, hβ, h₁, h₂, h₃⟩ := hB
  have h : HP (CxV (CxV (CxV (CxV (CxV (CxV (CxV (CxH (CxH (CxH (CxH CxB))))))))))) fun A x =>
      Tr₃ (x 5) (β A (x 6) (x 7) (x 8)) (x 1) (x 2) (x 9) (x 3) (x 10) (x 4) (x 11) := by
    unfold Tr₃; prove_hp
  exact HP.compM (k := 4) (l := 7)
    (R := fun A x z => Tr₃ (z 0) (β A (z 1) (z 2) (z 3)) (x 0) (x 1) (z 4) (x 2) (z 5) (x 3) (z 6))
    (h.mono fun _ _ h => ⟨⟨⟨⟨h.1, h.2 0⟩, h.2 1⟩, h.2 2⟩, h.2 3⟩)
    (f := ![e, c, c', c'']) (g := ![S, b₁, b₂, b₃, s, s', s''])
    (fun i => by fin_cases i <;> assumption)
    fun i => by fin_cases i <;> assumption

macro_rules
  | `(tactic| hp_step) => `(tactic| first
    | (with_reducible refine hp_tr₃ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) <;> hp_args
    | fail)

theorem hp_gd (hS : Vr S) (hB : VrT B) (hc : HT G c) (hs : Vr s) :
    HP G fun A x => Gd (S A x) (B A x) (c A x) (s A x) := hp_tr₁ hS hB ht_cTop hc hs

theorem hp_eqv (hS : Vr S) (hB : VrT B) (hc : HT G c) (hs : Vr s) (hc' : HT G c') (hs' : Vr s') :
    HP G fun A x => Eqv (S A x) (B A x) (c A x) (s A x) (c' A x) (s' A x) :=
  hp_tr₂ hS hB (by prove_ht) hc hs hc' hs'

theorem hp_mem (hS : Vr S) (hB : VrT B) (hc : HT G c) (hs : Vr s) (hc' : HT G c') (hs' : Vr s') :
    HP G fun A x => Mem (S A x) (B A x) (c A x) (s A x) (c' A x) (s' A x) :=
  hp_tr₂ hS hB (by prove_ht) hc hs hc' hs'

macro_rules
  | `(tactic| hp_step) => `(tactic| first
    | (with_reducible refine hp_gd ?_ ?_ ?_ ?_) <;> hp_args
    | (with_reducible refine hp_eqv ?_ ?_ ?_ ?_ ?_ ?_) <;> hp_args
    | (with_reducible refine hp_mem ?_ ?_ ?_ ?_ ?_ ?_) <;> hp_args
    | fail)

theorem hp_trE (hS : Vr S) (hB : VrT B) (hd : HT G d) (hC : HT G C) (hF : HT G F) (hq : Vr q)
    (hc : HT G c) (hs : Vr s) : HP G fun A x =>
      TrE (S A x) (B A x) (d A x) (C A x) (F A x) (q A x) (c A x) (s A x) := by
  obtain ⟨β, b₁, b₂, b₃, rfl, hβ, h₁, h₂, h₃⟩ := hB
  have h : HP (CxV (CxV (CxV (CxV (CxV (CxV (CxH (CxH (CxH (CxH CxB)))))))))) fun A x =>
      TrE (x 5) (β A (x 6) (x 7) (x 8)) (x 1) (x 2) (x 3) (x 9) (x 4) (x 10) := by
    unfold TrE Ext; prove_hp
  exact HP.compM (k := 4) (l := 6)
    (R := fun A x z => TrE (z 0) (β A (z 1) (z 2) (z 3)) (x 0) (x 1) (x 2) (z 4) (x 3) (z 5))
    (h.mono fun _ _ h => ⟨⟨⟨⟨h.1, h.2 0⟩, h.2 1⟩, h.2 2⟩, h.2 3⟩)
    (f := ![d, C, F, c]) (g := ![S, b₁, b₂, b₃, q, s]) (fun i => by fin_cases i <;> assumption)
    fun i => by fin_cases i <;> assumption

theorem hp_sel (hC : HT G C) (hF : HT G F) (hq : Vr q) (hi : HT G i) (hc : HT G c) (hs : Vr s) :
    HP G fun A x => Sel (C A x) (F A x) (q A x) (i A x) (c A x) (s A x) :=
  HP.compM (k := 4) (l := 2) (R := fun _ x z => Sel (x 0) (x 1) (z 0) (x 2) (x 3) (z 1))
    ((show HP (CxV (CxV (CxH (CxH (CxH (CxH CxB)))))) fun _ x =>
      Sel (x 1) (x 2) (x 5) (x 3) (x 4) (x 6) by
        unfold Sel; prove_hp).mono fun _ _ h => ⟨⟨⟨⟨h.1, h.2 0⟩, h.2 1⟩, h.2 2⟩, h.2 3⟩)
    (f := ![C, F, i, c]) (g := ![q, s]) (fun i => by fin_cases i <;> assumption)
    fun i => by fin_cases i <;> assumption

theorem hp_hFTerm (hS : Vr S) (hB : VrT B) (hw : HT G w) (hc : HT G c) :
    HP G fun A x => HFTerm (S A x) (B A x) (w A x) (c A x) := by
  obtain ⟨β, b₁, b₂, b₃, rfl, hβ, h₁, h₂, h₃⟩ := hB
  have h : HP (CxV (CxV (CxV (CxV (CxH (CxH CxB)))))) fun A x =>
      HFTerm (x 3) (β A (x 4) (x 5) (x 6)) (x 1) (x 2) := by unfold HFTerm; prove_hp
  exact HP.compM (k := 2) (l := 4)
    (R := fun A x z => HFTerm (z 0) (β A (z 1) (z 2) (z 3)) (x 0) (x 1))
    (h.mono fun _ _ h => ⟨⟨h.1, h.2 0⟩, h.2 1⟩)
    (f := ![w, c]) (g := ![S, b₁, b₂, b₃]) (fun i => by fin_cases i <;> assumption)
    fun i => by fin_cases i <;> assumption

theorem hp_sim (hq : Vr q) (hq' : Vr q') : HP G fun A x => Sim (q A x) (q' A x) :=
  HP.compM (k := 0) (l := 2) (R := fun _ _ z => Sim (z 0) (z 1))
    ((show HP (CxV (CxV CxB)) fun _ x => Sim (x 1) (x 2) by unfold Sim; prove_hp).mono
      fun _ _ h => h.1) (f := ![]) (g := ![q, q']) (fun i => i.elim0)
    fun i => by fin_cases i <;> assumption

end Relations

macro_rules
  | `(tactic| hp_step) => `(tactic| first
    | (with_reducible refine hp_trE ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) <;> hp_args
    | (with_reducible refine hp_sel ?_ ?_ ?_ ?_ ?_ ?_) <;> hp_args
    | (with_reducible refine hp_hFTerm ?_ ?_ ?_ ?_) <;> hp_args
    | (with_reducible refine hp_sim ?_ ?_) <;> hp_args
    | fail)

theorem hp_isThy {β : ∀ A : ZModel.{u}, A → A → A → A} [BddPairs β] :
    HP (CxV (CxV (CxV (CxV CxB)))) fun A x => IsThy (x 1) (β A (x 2) (x 3) (x 4)) := by
  simp only [isThy_iff]
  prove_hp

/-- **The conditions are given by a formula.** One `Δ₀` formula says of `V_ω`, `S` and `B` that
`IsThy S B` holds. -/
theorem exists_delta0_isThy : ∃ φ : L.BoundedFormula Empty 3, IsDelta0 φ ∧
    ∀ {V : Type u} [L.Structure V] [IsZF V] (S B : V),
      IsThy S B ↔ φ.Realize Empty.elim ![Vs omega, S, B] := by
  obtain ⟨Q, ⟨φ, hφ, h1⟩, h2⟩ := (hp_isThy (β := fun _ b _ _ => b)).rename
    (G' := CxV (CxV CxB.{u})) ![0, 1, 2, 2, 2] fun _ _ h => h
  exact ⟨φ, hφ, fun {V} _ _ S B => (h2 ⟨V⟩ ![Vs omega, S, B] rfl).trans (h1 ⟨V⟩ _)⟩

end Larson2012
