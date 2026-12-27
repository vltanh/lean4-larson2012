module

public import Larson2012.Basic.SetTheory.CardinalArithmetic

/-!
# Complete ultrafilters and measurable cardinals

* `IsComplUF U κ S`: `U` is a `κ`-complete ultrafilter on the set `S`.
* `IsMeasurable κ`: the cardinal `κ` is measurable.

A property holds almost everywhere for an ultrafilter `U` on `S` if the set of the `s ∈ S` with this
property belongs to `U`. A `κ`-complete ultrafilter is closed under intersections of fewer than `κ`
sets (`IsComplUF.ball`), and an operation with fewer than `κ` values is constant almost everywhere
(`IsComplUF.exists_const`). A measurable cardinal is strongly inaccessible
(`IsMeasurable.isInacc`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

variable {V : Type u} [L.Structure V] {n : ℕ} [IsZF V] {U κ S : V}

/-! ### Definitions -/

/-- `U` is a `κ`-complete ultrafilter on the set `S`. -/
structure IsComplUF (U κ S : V) : Prop where
  subset : ∀ A, A ∈ U → A ⊆ S
  empty_notMem : ∅ ∉ U
  mono : ∀ A B, A ∈ U → A ⊆ B → B ⊆ S → B ∈ U
  ultra : ∀ A, A ⊆ S → A ∈ U ∨ S \ A ∈ U
  complete : ∀ γ f, γ ∈ κ → IsFunc f γ U → sep S (fun s => ∀ ξ, ξ ∈ γ → s ∈ app f ξ) ∈ U

theorem isComplUF_iff {U κ S : V} : IsComplUF U κ S ↔ (∀ A, A ∈ U → A ⊆ S) ∧ ∅ ∉ U ∧
    (∀ A, ∀ B, A ∈ U → A ⊆ B → B ⊆ S → B ∈ U) ∧ (∀ A, A ⊆ S → A ∈ U ∨ S \ A ∈ U) ∧
    ∀ γ, ∀ f, γ ∈ κ → IsFunc f γ U → sep S (fun s => ∀ ξ, ξ ∈ γ → s ∈ app f ξ) ∈ U :=
  ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5⟩, fun ⟨h1, h2, h3, h4, h5⟩ => ⟨h1, h2, h3, h4, h5⟩⟩

@[defn] protected theorem DP.isComplUF {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g)
    (hh : DT h) : DP fun c => IsComplUF (f c) (g c) (h c) := by
  simp only [isComplUF_iff]; prove_def

/-- The cardinal `κ` is **measurable**: it is uncountable and carries a `κ`-complete nonprincipal
ultrafilter. -/
def IsMeasurable (κ : V) : Prop :=
  IsCard κ ∧ omega ∈ κ ∧ ∃ U, IsComplUF U κ κ ∧ ∀ ξ, ξ ∈ κ → upair ξ ξ ∉ U

@[defn] protected theorem DP.isMeasurable {f : (Fin n → V) → V} (hf : DT f) :
    DP fun c => IsMeasurable (f c) := by unfold IsMeasurable; prove_def

/-! ### Complete ultrafilters -/

/-- Predicates that are equivalent on `S` define the same subset of `S`. -/
theorem sep_iff_congr {P Q : V → Prop} (h : ∀ s, s ∈ S → (P s ↔ Q s))
    (hP : DP fun c : Fin 1 → V => P (c 0) := by prove_def)
    (hQ : DP fun c : Fin 1 → V => Q (c 0) := by prove_def) : sep S P = sep S Q := ext fun s => by
  rw [mem_sep hP, mem_sep hQ]; exact and_congr_right (h s)

namespace IsComplUF

variable (hU : IsComplUF U κ S)

include hU

theorem univ_mem : S ∈ U := by
  rcases hU.ultra S (Subset.refl S) with h | h
  · exact h
  · exact absurd (by rwa [show S \ S = ∅ from eq_empty_iff.2 fun z hz => (mem_sdiff.1 hz).2
      (mem_sdiff.1 hz).1] at h) hU.empty_notMem

theorem nonempty_of_mem {A : V} (hA : A ∈ U) : ∃ s, s ∈ A :=
  nonempty_iff.1 fun h => hU.empty_notMem (h ▸ hA)

/-- A property that follows almost everywhere. -/
theorem ae_mono {P Q : V → Prop} (h : sep S P ∈ U) (hPQ : ∀ s, s ∈ S → P s → Q s)
    (hP : DP fun c : Fin 1 → V => P (c 0) := by prove_def)
    (hQ : DP fun c : Fin 1 → V => Q (c 0) := by prove_def) : sep S Q ∈ U :=
  hU.mono _ _ h (fun s hs => by
    rw [mem_sep hP] at hs
    exact (mem_sep hQ).2 ⟨hs.1, hPQ s hs.1 hs.2⟩) fun s hs => ((mem_sep hQ).1 hs).1

theorem ae_of_forall {P : V → Prop} (h : ∀ s, s ∈ S → P s)
    (hP : DP fun c : Fin 1 → V => P (c 0) := by prove_def) : sep S P ∈ U := by
  rw [show sep S P = S from ext fun s => by
    rw [mem_sep hP]; exact ⟨fun h => h.1, fun hs => ⟨hs, h s hs⟩⟩]
  exact hU.univ_mem

/-- Every property holds almost everywhere or fails almost everywhere. -/
theorem ae_or_not (P : V → Prop) (hP : DP fun c : Fin 1 → V => P (c 0) := by prove_def) :
    sep S P ∈ U ∨ sep S (fun s => ¬ P s) ∈ U := by
  rcases hU.ultra (sep S P) (fun s hs => ((mem_sep hP).1 hs).1) with h | h
  · exact .inl h
  · refine .inr ?_
    rwa [show S \ sep S P = sep S fun s => ¬ P s from ext fun s => by
      rw [mem_sdiff, mem_sep hP, mem_sep hP.not]; tauto] at h

/-- Fewer than `κ` properties that hold almost everywhere hold together almost everywhere. -/
theorem ball {I : V} (hI : SizeLt I κ) {R : V → V → Prop}
    (h : ∀ i, i ∈ I → sep S (R i) ∈ U)
    (hR : DP fun c : Fin 2 → V => R (c 0) (c 1) := by prove_def) :
    sep S (fun s => ∀ i, i ∈ I → R i s) ∈ U := by
  have hR' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => R (f c) (g c) :=
    fun hf hg => hR.comp₂ hf hg
  obtain ⟨γ, hγ, e, he, hinj⟩ := hI
  have h1 : ∀ i, i ∈ I → ∀ s, s ∈ app (lam γ fun ξ => sep S fun s => ∀ i, i ∈ I →
      app e i = ξ → R i s) (app e i) ↔ s ∈ S ∧ R i s := fun i hi s => by
    rw [app_lam (he.app_mem hi), mem_sep]
    refine and_congr_right fun _ => ⟨fun h => h i hi rfl, fun h j hj hij => ?_⟩
    rwa [hinj j i hj hi hij]
  refine hU.mono _ _ (hU.complete γ (lam γ fun ξ => sep S fun s => ∀ i, i ∈ I →
    app e i = ξ → R i s) hγ ((isFn_lam _).isFunc fun ξ hξ => ?_)) (fun s hs => ?_)
    fun s hs => ((mem_sep).1 hs).1
  · rw [app_lam hξ]
    by_cases h2 : ∃ i, i ∈ I ∧ app e i = ξ
    · obtain ⟨i, hi, rfl⟩ := h2
      refine hU.mono _ _ (h i hi) (fun s hs => ?_) fun s hs => ((mem_sep).1 hs).1
      rw [← app_lam (F := fun ξ => sep S fun s => ∀ i, i ∈ I → app e i = ξ → R i s)
        (he.app_mem hi), h1 i hi]
      exact (mem_sep).1 hs
    · exact hU.ae_of_forall fun s _ i hi hij => (h2 ⟨i, hi, hij⟩).elim
  · obtain ⟨hs, h2⟩ := (mem_sep).1 hs
    exact (mem_sep).2 ⟨hs, fun i hi => ((h1 i hi s).1 (h2 _ (he.app_mem hi))).2⟩

theorem ae_and (hω : omega ⊆ κ) {P Q : V → Prop} (h : sep S P ∈ U) (h' : sep S Q ∈ U)
    (hP : DP fun c : Fin 1 → V => P (c 0) := by prove_def)
    (hQ : DP fun c : Fin 1 → V => Q (c 0) := by prove_def) :
    sep S (fun s => P s ∧ Q s) ∈ U := by
  have hP' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DP fun c => P (f c) := fun hf => hP.comp₁ hf
  have hQ' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DP fun c => Q (f c) := fun hf => hQ.comp₁ hf
  have h2 : succ (succ ∅) ∈ κ :=
    hω _ (succ_mem_omega (succ_mem_omega empty_mem_omega))
  refine hU.ae_mono (hU.ball (I := succ (succ ∅)) (R := fun i s => (i = ∅ → P s) ∧ (i ≠ ∅ → Q s))
    ⟨_, h2, .refl _⟩ fun i _ => ?_) fun s _ hs => ⟨(hs ∅ (by simp)).1 rfl,
      (hs (succ ∅) (by simp)).2 (succ_ne_empty _)⟩
  by_cases hi : i = ∅
  · exact hU.ae_mono h fun s _ hs => ⟨fun _ => hs, fun h => (h hi).elim⟩
  · exact hU.ae_mono h' fun s _ hs => ⟨fun h => (hi h).elim, fun _ => hs⟩

/-- A property that holds almost everywhere holds somewhere. -/
theorem exists_of_ae {P : V → Prop} (h : sep S P ∈ U)
    (hP : DP fun c : Fin 1 → V => P (c 0) := by prove_def) : ∃ s, s ∈ S ∧ P s := by
  obtain ⟨s, hs⟩ := hU.nonempty_of_mem h
  exact ⟨s, (mem_sep hP).1 hs⟩

theorem ae_not_iff (hω : omega ⊆ κ) {P : V → Prop}
    (hP : DP fun c : Fin 1 → V => P (c 0) := by prove_def) :
    sep S (fun s => ¬ P s) ∈ U ↔ sep S P ∉ U := by
  refine ⟨fun h h' => ?_, fun h => (hU.ae_or_not P hP).resolve_left h⟩
  obtain ⟨s, -, h1, h2⟩ := hU.exists_of_ae (hU.ae_and hω h h' hP.not hP) (hP.not.and hP)
  exact h1 h2

/-- An operation with fewer than `κ` values almost everywhere is constant almost everywhere. -/
theorem exists_const (hω : omega ⊆ κ) {I : V} (hI : SizeLt I κ) {F : V → V}
    (h : sep S (fun s => F s ∈ I) ∈ U)
    (hF : DT fun c : Fin 1 → V => F (c 0) := by prove_def) :
    ∃ i, i ∈ I ∧ sep S (fun s => F s = i) ∈ U := by
  have hF' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => F (f c) := fun hf =>
    hF.subst (t := fun _ => _) fun _ => hf
  by_contra hcon
  push Not at hcon
  have h1 := hU.ball hI (R := fun i s => ¬ F s = i) fun i hi =>
    (hU.ae_or_not (fun s => F s = i)).resolve_left (hcon i hi)
  obtain ⟨s, -, h2, h3⟩ := hU.exists_of_ae (hU.ae_and hω h h1)
  exact h3 _ h2 rfl

end IsComplUF

/-- `U` is a `κ`-complete nonprincipal ultrafilter on the uncountable cardinal `κ`. -/
structure IsMeasOn (U κ : V) : Prop where
  card : IsCard κ
  omega_mem : omega ∈ κ
  compl : IsComplUF U κ κ
  nonprincipal : ∀ ξ, ξ ∈ κ → upair ξ ξ ∉ U

theorem isMeasurable_iff : IsMeasurable κ ↔ ∃ U, IsMeasOn U κ :=
  ⟨fun ⟨h1, h2, U, h3, h4⟩ => ⟨U, h1, h2, h3, h4⟩, fun ⟨U, h⟩ => ⟨h.1, h.2, U, h.3, h.4⟩⟩

theorem isMeasOn_iff : IsMeasOn U κ ↔ IsCard κ ∧ omega ∈ κ ∧ IsComplUF U κ κ ∧
    ∀ ξ, ξ ∈ κ → upair ξ ξ ∉ U :=
  ⟨fun h => ⟨h.1, h.2, h.3, h.4⟩, fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, h4⟩⟩

@[defn] protected theorem DP.isMeasOn {n : ℕ} {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DP fun c => IsMeasOn (f c) (g c) := by simp only [isMeasOn_iff]; prove_def

namespace IsMeasOn

variable (hU : IsMeasOn U κ)

include hU

theorem omega_subset : omega ⊆ κ := hU.card.1.1 _ hU.omega_mem

theorem isLim : IsLim κ := hU.card.isLim hU.omega_subset

theorem ae_ne {ξ : V} (hξ : ξ ∈ κ) : sep κ (fun s => s ≠ ξ) ∈ U := by
  refine (hU.compl.ae_or_not (fun s => s = ξ)).resolve_left fun h => hU.nonprincipal ξ hξ ?_
  rwa [show upair ξ ξ = sep κ fun s => s = ξ from ext fun s => by
    rw [mem_upair, or_self, mem_sep]; exact ⟨fun h => ⟨h ▸ hξ, h⟩, fun h => h.2⟩]

/-- The final segments of `κ` belong to a `κ`-complete nonprincipal ultrafilter on `κ`. -/
theorem ae_gt {β : V} (hβ : β ∈ κ) : sep κ (fun s => β ∈ s) ∈ U := by
  have hκ := hU.card.1
  have hs := hU.isLim.2.2 _ hβ
  refine hU.compl.ae_mono (hU.compl.ball (I := succ β) (R := fun i s => s ≠ i)
    ⟨_, hs, .refl _⟩ fun i hi => hU.ae_ne (hκ.trans hi hs)) fun s hs h => ?_
  rcases (hκ.mem hβ).trichotomy (hκ.mem hs) with h1 | h1 | h1
  · exact h1
  · exact (h s (by simp [h1]) rfl).elim
  · exact (h s (by simp [h1]) rfl).elim

theorem isReg : IsReg κ := by
  refine ⟨hU.isLim, fun α hα f hf => ?_⟩
  obtain ⟨s, hs, h⟩ := hU.compl.exists_of_ae (hU.compl.ball (I := α)
    (R := fun ξ s => app f ξ ∈ s) ⟨α, hα, .refl _⟩ fun ξ hξ => hU.ae_gt (hf.app_mem hξ))
  exact ⟨s, hs, h⟩

end IsMeasOn

/-- A measurable cardinal is strongly inaccessible. -/
theorem IsMeasOn.isInacc {V : Type u} [L.Structure V] [IsZFC V] {U κ : V} (h : IsMeasOn U κ) :
    IsInacc κ := by
  have hU := h.compl
  refine ⟨h.isReg, h.omega_mem, fun α hα => h.card.sizeLt_iff.2 ?_⟩
  rintro ⟨e, he, hinj⟩
  -- almost all sets `e s ⊆ α` are equal
  let D : V := sep α fun ξ => sep κ (fun s => ξ ∈ app e s) ∈ U
  have h1 : sep κ (fun s => ∀ ξ, ξ ∈ α → (ξ ∈ app e s ↔ ξ ∈ D)) ∈ U := by
    refine hU.ball ⟨α, hα, .refl _⟩ (R := fun ξ s => ξ ∈ app e s ↔ ξ ∈ D) fun ξ hξ => ?_
    have h2 : ξ ∈ D ↔ sep κ (fun s => ξ ∈ app e s) ∈ U := (mem_sep).trans (and_iff_right hξ)
    rcases hU.ae_or_not (fun s => ξ ∈ app e s) with h3 | h3
    · exact hU.ae_mono h3 fun s _ hs => ⟨fun _ => h2.2 h3, fun _ => hs⟩
    · exact hU.ae_mono h3 fun s _ hs => ⟨fun h6 => (hs h6).elim, fun h6 =>
        ((hU.ae_not_iff h.omega_subset).1 h3 (h2.1 h6)).elim⟩
  have h4 : ∀ s, s ∈ κ → (∀ ξ, ξ ∈ α → (ξ ∈ app e s ↔ ξ ∈ D)) → app e s = D := fun s hs h => by
    have h5 := mem_power.1 (he.app_mem hs)
    refine ext fun ξ => ⟨fun h6 => (h ξ (h5 ξ h6)).1 h6, fun h6 => (h ξ ?_).2 h6⟩
    exact ((mem_sep).1 h6).1
  obtain ⟨s, hs, h5⟩ := hU.exists_of_ae h1
  obtain ⟨t, ht, h6, h7⟩ := hU.exists_of_ae (hU.ae_and h.omega_subset h1 (h.ae_ne hs))
  exact h7 (hinj t s ht hs ((h4 t ht h6).trans (h4 s hs h5).symm))

theorem IsMeasurable.isInacc {V : Type u} [L.Structure V] [IsZFC V] {κ : V} (h : IsMeasurable κ) :
    IsInacc κ :=
  let ⟨_, hU⟩ := isMeasurable_iff.1 h
  hU.isInacc

end Larson2012
