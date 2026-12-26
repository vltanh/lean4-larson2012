module

public import SetModel.UniversallyBaire.Trees

/-!
# Dependent choice

`exists_dependent_seq`: a sequence of length `ω` of elements of a set, such that each term is chosen
depending on its index and on the term before it.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] [IsZFC V]

/-- **Dependent choice** with an invariant `P n x` and a relation `R n x y` between the term `x` of
index `n` and the next term `y`. -/
theorem exists_dependent_seq {S x₀ : V} {P : V → V → Prop} {R : V → V → V → Prop} (h0 : x₀ ∈ S)
    (hP0 : P ∅ x₀) (h : ∀ n x, n ∈ (omega : V) → x ∈ S → P n x →
      ∃ y, y ∈ S ∧ P (succ n) y ∧ R n x y)
    (hP : DP fun c : Fin 2 → V => P (c 0) (c 1) := by prove_def)
    (hR : DP fun c : Fin 3 → V => R (c 0) (c 1) (c 2) := by prove_def) :
    ∃ f, IsFn f omega ∧ app f ∅ = x₀ ∧ ∀ n, n ∈ (omega : V) →
      app f n ∈ S ∧ P n (app f n) ∧ R n (app f n) (app f (succ n)) := by
  have hP' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => P (f c) (g c) :=
    fun hf hg => DP.comp₂ hP hf hg
  have hR' : ∀ {n : ℕ} {f g k : (Fin n → V) → V}, DT f → DT g → DT k →
      DP fun c => R (f c) (g c) (k c) :=
    fun hf hg hk => hR.subst (t := ![_, _, _]) fun i => by fin_cases i <;> assumption
  obtain ⟨k, -, hk⟩ := exists_fn (R := fun z y => P (pfst z) (psnd z) →
      y ∈ S ∧ P (succ (pfst z)) y ∧ R (pfst z) (psnd z) y) (prod omega S) fun z hz => by
    obtain ⟨n, x, hn, hx, rfl⟩ := mem_prod.1 hz
    simp only [pfst_opair, psnd_opair]
    by_cases h1 : P n x
    · obtain ⟨y, hy⟩ := h n x hn hx h1
      exact ⟨y, fun _ => hy⟩
    · exact ⟨∅, fun h2 => (h1 h2).elim⟩
  obtain ⟨f, hf, hf0, hf1⟩ := exists_rec_omega x₀ (T := fun n x => app k (opair n x)) (by prove_def)
  have h1 : ∀ n x, n ∈ (omega : V) → x ∈ S → P n x → app k (opair n x) ∈ S ∧
      P (succ n) (app k (opair n x)) ∧ R n x (app k (opair n x)) := fun n x hn hx hnx => by
    have h2 := hk _ (opair_mem_prod.2 ⟨hn, hx⟩)
    simp only [pfst_opair, psnd_opair] at h2
    exact h2 hnx
  have h2 : ∀ n, n ∈ (omega : V) → app f n ∈ S ∧ P n (app f n) := fun n hn =>
    omega_induction (P := fun n => app f n ∈ S ∧ P n (app f n)) (by prove_def)
      (by rw [hf0]; exact ⟨h0, hP0⟩) (fun n hn ih => by
        rw [hf1 n hn]
        exact ⟨(h1 n _ hn ih.1 ih.2).1, (h1 n _ hn ih.1 ih.2).2.1⟩) hn
  exact ⟨f, hf, hf0, fun n hn => ⟨(h2 n hn).1, (h2 n hn).2, by
    rw [hf1 n hn]; exact (h1 n _ hn (h2 n hn).1 (h2 n hn).2).2.2⟩⟩

end SetModel
