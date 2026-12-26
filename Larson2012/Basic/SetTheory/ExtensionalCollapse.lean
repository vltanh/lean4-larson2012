module

public import SetModel.SetTheory.Mostowski
public import SetModel.SetTheory.Choice
public import Larson2012.Basic.SetTheory.SeqClosure

/-!
# The collapse of an extensional relation on a set

* `exists_collapse_ext`: a wellfounded relation `R` on a set `S` that satisfies the axiom of
  extensionality up to a congruence is collapsed to the membership relation of a transitive set: for
  the Mostowski collapse `c`, `c(y) ∈ c(x)` if and only if `y R x`.
* `exists_descending`: a relation on a set that is not wellfounded has a descending sequence of
  length `ω`.
-/

@[expose] public section

namespace SetModel

universe u

variable {V : Type u} [L.Structure V]

/-- The Mostowski collapse of a wellfounded relation `R` on a set `S`, if elements of `S` with the
same `R`-predecessors have the same `R`-successors. -/
theorem exists_collapse_ext [IsZF V] {S : V} {R : V → V → Prop}
    (hR : DP fun c : Fin 2 → V => R (c 0) (c 1))
    (hwf : ∀ B, B ⊆ S → (∃ x, x ∈ B) → ∃ x, x ∈ B ∧ ∀ y, y ∈ B → ¬ R y x)
    (he : ∀ x y z, x ∈ S → y ∈ S → z ∈ S → (∀ w, w ∈ S → (R w x ↔ R w y)) → R x z → R y z) :
    ∃ c : V, (∀ x, x ∈ S → ∀ z, z ∈ app c x ↔ ∃ y, y ∈ S ∧ R y x ∧ z = app c y) ∧
      ∀ x y, x ∈ S → y ∈ S → (app c y ∈ app c x ↔ R y x) := by
  have hR' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => R (f c) (g c) :=
    fun hf hg => DP.comp₂ hR hf hg
  obtain ⟨c, hc⟩ := exists_collapse hR hwf
  have key : ∀ x, x ∈ S → ∀ y, y ∈ S → app c x = app c y → ∀ w, w ∈ S → (R w x ↔ R w y) := by
    by_contra hcon
    push Not at hcon
    obtain ⟨x₀, hx₀, h0⟩ := hcon
    have hd : DP fun d : Fin 1 → V => ∃ y, y ∈ S ∧ app c (d 0) = app c y ∧
        ∃ w, w ∈ S ∧ ¬ (R w (d 0) ↔ R w y) := by
      refine DP.ex (DP.and (by prove_def) (DP.and (by prove_def)
        (DP.ex (DP.and (by prove_def) ?_))))
      exact (DP.iff (hR' (.var _) (.var _)) (hR' (.var _) (.var _))).not
    have hm := fun x => mem_sep (a := S) (x := x) (P := fun x => ∃ y, y ∈ S ∧
      app c x = app c y ∧ ∃ w, w ∈ S ∧ ¬ (R w x ↔ R w y)) hd
    obtain ⟨x, hx, hmin⟩ := hwf (sep S fun x => ∃ y, y ∈ S ∧ app c x = app c y ∧
      ∃ w, w ∈ S ∧ ¬ (R w x ↔ R w y)) (fun x hx => ((hm x).1 hx).1) (by
        obtain ⟨y, hy, h1, w, hw, h2⟩ := h0
        exact ⟨x₀, (hm x₀).2 ⟨hx₀, y, hy, h1, w, hw, by tauto⟩⟩)
    obtain ⟨hxS, y, hyS, h1, w, hw, h2⟩ := (hm x).1 hx
    have h3 : ∀ z, z ∈ S → R z x → ∀ y, y ∈ S → app c z = app c y → ∀ w, w ∈ S →
        (R w z ↔ R w y) := fun z hz hzx y hy h3 w hw => by
      by_contra h4
      exact hmin z ((hm z).2 ⟨hz, y, hy, h3, w, hw, h4⟩) hzx
    refine h2 ⟨fun h4 => ?_, fun h4 => ?_⟩
    · obtain ⟨z, hz, hzy, h5⟩ := (hc y hyS _).1 (h1 ▸ (hc x hxS _).2 ⟨w, hw, h4, rfl⟩)
      exact he z w y hz hw hyS (fun v hv => (h3 w hw h4 z hz h5 v hv).symm) hzy
    · obtain ⟨z, hz, hzx, h5⟩ := (hc x hxS _).1 (h1 ▸ (hc y hyS _).2 ⟨w, hw, h4, rfl⟩)
      exact he z w x hz hw hxS (fun v hv => h3 z hz hzx w hw h5.symm v hv) hzx
  refine ⟨c, hc, fun x y hx hy => ⟨fun h => ?_, fun h => (hc x hx _).2 ⟨y, hy, h, rfl⟩⟩⟩
  obtain ⟨z, hz, hzx, h1⟩ := (hc x hx _).1 h
  exact he z y x hz hy hx (key z hz y hy h1.symm) hzx

/-- A relation on a set that is not wellfounded has a descending sequence. -/
theorem exists_descending [IsZFC V] {B : V} {R : V → V → Prop}
    (hR : DP fun c : Fin 2 → V => R (c 0) (c 1)) (h0 : ∃ x, x ∈ B)
    (h : ∀ x, x ∈ B → ∃ y, y ∈ B ∧ R y x) :
    ∃ s, IsFn s omega ∧ (∀ k, k ∈ (omega : V) → app s k ∈ B) ∧
      ∀ k, k ∈ (omega : V) → R (app s (succ k)) (app s k) := by
  have hR' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => R (f c) (g c) :=
    fun hf hg => DP.comp₂ hR hf hg
  obtain ⟨g, -, hg⟩ := exists_fn (R := fun x y => y ∈ B ∧ R y x) B h
    (DP.and (by prove_def) (hR' (.var _) (.var _)))
  obtain ⟨x₀, hx₀⟩ := h0
  let s : V := lam omega (natRec x₀ fun _ x => app g x)
  have hs : ∀ k, k ∈ (omega : V) → app s k = natRec x₀ (fun _ x => app g x) k :=
    fun k hk => app_lam hk
  have h1 : ∀ k, k ∈ (omega : V) → app s (succ k) = app g (app s k) := fun k hk => by
    rw [hs _ (succ_mem_omega hk), hs k hk, natRec_succ (by prove_def) hk]
  have h2 : ∀ k, k ∈ (omega : V) → app s k ∈ B := fun k hk =>
    omega_induction (P := fun k => app s k ∈ B) (by prove_def)
      (by rw [hs _ empty_mem_omega, natRec_empty (by prove_def)]; exact hx₀)
      (fun k hk ih => by rw [h1 k hk]; exact (hg _ ih).1) hk
  exact ⟨s, isFn_lam _, h2, fun k hk => by rw [h1 k hk]; exact (hg _ (h2 k hk)).2⟩

end SetModel
