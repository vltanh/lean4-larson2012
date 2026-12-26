module

public import Larson2012.Sharps.TheoryConditions

/-!
# The conditions on `A^#` are given by a `Δ₀` formula (Section 7)

One `Δ₀` formula says of `V_ω`, the set `S = FinSeq (A ∪ ω)` and the theory `B` that `IsThy S B`
holds (`exists_delta0_isThy`). The definitions of the relations between terms have only quantifiers
over `V_ω` and `S`.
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

section Relations

variable {S B d e C F q q' i c c' c'' s s' s'' w C' F' : ∀ A : ZModel.{u}, (Fin n → A) → A}

theorem hp_tr (hB : Vr B) (hd : HT G d) (hC : HT G C) (hF : HT G F) (hq : Vr q) :
    HP G fun A x => Tr (B A x) (d A x) (C A x) (F A x) (q A x) :=
  HP.compM (k := 3) (l := 2) (R := fun _ x z => Tr (z 0) (x 0) (x 1) (x 2) (z 1))
    ((show HP (CxV (CxV (CxH (CxH (CxH CxB))))) fun _ x => Tr (x 4) (x 1) (x 2) (x 3) (x 5) by
      unfold Tr; prove_hp).mono fun _ _ h => ⟨⟨⟨h.1, h.2 0⟩, h.2 1⟩, h.2 2⟩)
    (f := ![d, C, F]) (g := ![B, q]) (fun i => by fin_cases i <;> assumption)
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

theorem hp_tr₁ (hS : Vr S) (hB : Vr B) (he : HT G e) (hc : HT G c) (hs : Vr s) :
    HP G fun A x => Tr₁ (S A x) (B A x) (e A x) (c A x) (s A x) :=
  HP.compM (k := 2) (l := 3) (R := fun _ x z => Tr₁ (z 0) (z 1) (x 0) (x 1) (z 2))
    ((show HP (CxV (CxV (CxV (CxH (CxH CxB))))) fun _ x => Tr₁ (x 3) (x 4) (x 1) (x 2) (x 5) by
      unfold Tr₁; prove_hp).mono fun _ _ h => ⟨⟨h.1, h.2 0⟩, h.2 1⟩)
    (f := ![e, c]) (g := ![S, B, s]) (fun i => by fin_cases i <;> assumption)
    fun i => by fin_cases i <;> assumption

macro_rules
  | `(tactic| hp_step) => `(tactic| first
    | (with_reducible refine hp_tr₁ ?_ ?_ ?_ ?_ ?_) <;> hp_args
    | fail)

theorem hp_tr₂ (hS : Vr S) (hB : Vr B) (he : HT G e) (hc : HT G c) (hs : Vr s) (hc' : HT G c')
    (hs' : Vr s') : HP G fun A x =>
      Tr₂ (S A x) (B A x) (e A x) (c A x) (s A x) (c' A x) (s' A x) :=
  HP.compM (k := 3) (l := 4) (R := fun _ x z => Tr₂ (z 0) (z 1) (x 0) (x 1) (z 2) (x 2) (z 3))
    ((show HP (CxV (CxV (CxV (CxV (CxH (CxH (CxH CxB))))))) fun _ x =>
      Tr₂ (x 4) (x 5) (x 1) (x 2) (x 6) (x 3) (x 7) by
        unfold Tr₂; prove_hp).mono fun _ _ h => ⟨⟨⟨h.1, h.2 0⟩, h.2 1⟩, h.2 2⟩)
    (f := ![e, c, c']) (g := ![S, B, s, s']) (fun i => by fin_cases i <;> assumption)
    fun i => by fin_cases i <;> assumption

macro_rules
  | `(tactic| hp_step) => `(tactic| first
    | (with_reducible refine hp_tr₂ ?_ ?_ ?_ ?_ ?_ ?_ ?_) <;> hp_args
    | fail)

theorem hp_tr₃ (hS : Vr S) (hB : Vr B) (he : HT G e) (hc : HT G c) (hs : Vr s) (hc' : HT G c')
    (hs' : Vr s') (hc'' : HT G c'') (hs'' : Vr s'') : HP G fun A x =>
      Tr₃ (S A x) (B A x) (e A x) (c A x) (s A x) (c' A x) (s' A x) (c'' A x) (s'' A x) :=
  HP.compM (k := 4) (l := 5) (R := fun _ x z =>
      Tr₃ (z 0) (z 1) (x 0) (x 1) (z 2) (x 2) (z 3) (x 3) (z 4))
    ((show HP (CxV (CxV (CxV (CxV (CxV (CxH (CxH (CxH (CxH CxB))))))))) fun _ x =>
      Tr₃ (x 5) (x 6) (x 1) (x 2) (x 7) (x 3) (x 8) (x 4) (x 9) by
        unfold Tr₃; prove_hp).mono fun _ _ h => ⟨⟨⟨⟨h.1, h.2 0⟩, h.2 1⟩, h.2 2⟩, h.2 3⟩)
    (f := ![e, c, c', c'']) (g := ![S, B, s, s', s'']) (fun i => by fin_cases i <;> assumption)
    fun i => by fin_cases i <;> assumption

macro_rules
  | `(tactic| hp_step) => `(tactic| first
    | (with_reducible refine hp_tr₃ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) <;> hp_args
    | fail)

theorem hp_gd (hS : Vr S) (hB : Vr B) (hc : HT G c) (hs : Vr s) :
    HP G fun A x => Gd (S A x) (B A x) (c A x) (s A x) := hp_tr₁ hS hB ht_cTop hc hs

theorem hp_eqv (hS : Vr S) (hB : Vr B) (hc : HT G c) (hs : Vr s) (hc' : HT G c') (hs' : Vr s') :
    HP G fun A x => Eqv (S A x) (B A x) (c A x) (s A x) (c' A x) (s' A x) :=
  hp_tr₂ hS hB (by prove_ht) hc hs hc' hs'

theorem hp_mem (hS : Vr S) (hB : Vr B) (hc : HT G c) (hs : Vr s) (hc' : HT G c') (hs' : Vr s') :
    HP G fun A x => Mem (S A x) (B A x) (c A x) (s A x) (c' A x) (s' A x) :=
  hp_tr₂ hS hB (by prove_ht) hc hs hc' hs'

macro_rules
  | `(tactic| hp_step) => `(tactic| first
    | (with_reducible refine hp_gd ?_ ?_ ?_ ?_) <;> hp_args
    | (with_reducible refine hp_eqv ?_ ?_ ?_ ?_ ?_ ?_) <;> hp_args
    | (with_reducible refine hp_mem ?_ ?_ ?_ ?_ ?_ ?_) <;> hp_args
    | fail)

theorem hp_trE (hS : Vr S) (hB : Vr B) (hd : HT G d) (hC : HT G C) (hF : HT G F) (hq : Vr q)
    (hc : HT G c) (hs : Vr s) : HP G fun A x =>
      TrE (S A x) (B A x) (d A x) (C A x) (F A x) (q A x) (c A x) (s A x) :=
  HP.compM (k := 4) (l := 4) (R := fun _ x z =>
      TrE (z 0) (z 1) (x 0) (x 1) (x 2) (z 2) (x 3) (z 3))
    ((show HP (CxV (CxV (CxV (CxV (CxH (CxH (CxH (CxH CxB)))))))) fun _ x =>
      TrE (x 5) (x 6) (x 1) (x 2) (x 3) (x 7) (x 4) (x 8) by
        unfold TrE Ext; prove_hp).mono fun _ _ h => ⟨⟨⟨⟨h.1, h.2 0⟩, h.2 1⟩, h.2 2⟩, h.2 3⟩)
    (f := ![d, C, F, c]) (g := ![S, B, q, s]) (fun i => by fin_cases i <;> assumption)
    fun i => by fin_cases i <;> assumption

theorem hp_sel (hC : HT G C) (hF : HT G F) (hq : Vr q) (hi : HT G i) (hc : HT G c) (hs : Vr s) :
    HP G fun A x => Sel (C A x) (F A x) (q A x) (i A x) (c A x) (s A x) :=
  HP.compM (k := 4) (l := 2) (R := fun _ x z => Sel (x 0) (x 1) (z 0) (x 2) (x 3) (z 1))
    ((show HP (CxV (CxV (CxH (CxH (CxH (CxH CxB)))))) fun _ x =>
      Sel (x 1) (x 2) (x 5) (x 3) (x 4) (x 6) by
        unfold Sel; prove_hp).mono fun _ _ h => ⟨⟨⟨⟨h.1, h.2 0⟩, h.2 1⟩, h.2 2⟩, h.2 3⟩)
    (f := ![C, F, i, c]) (g := ![q, s]) (fun i => by fin_cases i <;> assumption)
    fun i => by fin_cases i <;> assumption

theorem hp_hFTerm (hS : Vr S) (hB : Vr B) (hw : HT G w) (hc : HT G c) :
    HP G fun A x => HFTerm (S A x) (B A x) (w A x) (c A x) :=
  HP.compM (k := 2) (l := 2) (R := fun _ x z => HFTerm (z 0) (z 1) (x 0) (x 1))
    ((show HP (CxV (CxV (CxH (CxH CxB)))) fun _ x => HFTerm (x 3) (x 4) (x 1) (x 2) by
      unfold HFTerm; prove_hp).mono fun _ _ h => ⟨⟨h.1, h.2 0⟩, h.2 1⟩)
    (f := ![w, c]) (g := ![S, B]) (fun i => by fin_cases i <;> assumption)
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

theorem hp_isThy : HP (CxV (CxV CxB.{u})) fun _ x => IsThy (x 1) (x 2) := by
  simp only [isThy_iff]
  prove_hp

/-- **The conditions are given by a formula.** One `Δ₀` formula says of `V_ω`, `S` and `B` that
`IsThy S B` holds. -/
theorem exists_delta0_isThy : ∃ φ : L.BoundedFormula Empty 3, IsDelta0 φ ∧
    ∀ {V : Type u} [L.Structure V] [IsZF V] (S B : V),
      IsThy S B ↔ φ.Realize Empty.elim ![Vs omega, S, B] := by
  obtain ⟨Q, ⟨φ, hφ, h1⟩, h2⟩ := hp_isThy.{u}
  exact ⟨φ, hφ, fun {V} _ _ S B => (h2 ⟨V⟩ ![Vs omega, S, B] rfl).trans (h1 ⟨V⟩ _)⟩

end Larson2012
