module

public import Larson2012.Sharps.Basic

/-!
# The theory of `L(ℝ)` and `ℝ^#`

* `exists_card_reflect`: for each formula there is a cardinal `κ > |X|` such that `L_κ(X)` and
  `L(X)` agree on it.
* `realize_iff_of_isSharp`: a sentence is true in `L(ℝ)` if and only if it belongs to `ℝ^#`.
* `elementarilyEquivalent_of_isSharp`: two models of which one has a larger `ℝ^#` have the same
  theory of `L(ℝ)`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

variable {V : Type u} [L.Structure V] [IsZFC V]

/-- A limit ordinal that is closed under cardinal successors is a cardinal. -/
theorem isCard_of_csucc_closed {Θ : V} (hΘ : IsOrd Θ) (h : ∀ α, α ∈ Θ → csucc α ∈ Θ) :
    IsCard Θ :=
  ⟨hΘ, fun α hα h1 => not_csucc_leC α ((leC_of_subset (hΘ.1 _ (h α hα))).trans h1)⟩

/-- For each formula there is a cardinal `κ > |X|` such that `L_κ(X)` and `L(X)` agree on the
formula. -/
theorem exists_card_reflect (X : V) {n : ℕ} (φ : L.BoundedFormula Empty n) :
    ∃ κ, IsCard κ ∧ SizeLt X κ ∧
      ∀ c : Fin n → V, (∀ i, c i ∈ Lv X κ) → (RIn (Lv X κ) φ c ↔ RC (InL X) φ c) := by
  obtain ⟨G, hGd, hGo, hG⟩ := exists_reflecting_op_class (N := InL X) (by prove_def) φ
  have hGd' : ∀ {m : ℕ} {f : (Fin m → V) → V}, DT f → DT fun c => G (f c) :=
    fun hf => hGd.subst (t := ![_]) fun i => by fin_cases i; exact hf
  let E : V → V → Prop := fun α γ => ∀ x, x ∈ Vs α → InL X x → x ∈ Lv X γ
  have hE : ∀ α, E α (lst (E α)) := fun α => by
    obtain ⟨b, hb⟩ := exists_collection (F := fun x γ => InL X x → IsOrd γ ∧ x ∈ Lv X γ) (Vs α)
      (fun x _ => by
        by_cases h1 : InL X x
        · obtain ⟨γ, h2, h3⟩ := h1; exact ⟨γ, fun _ => ⟨h2, h3⟩⟩
        · exact ⟨∅, fun h2 => (h1 h2).elim⟩) (by prove_def)
    have h1 : E α (rk b) := fun x hx hxL => by
      obtain ⟨γ, h2, h3⟩ := hb x hx
      obtain ⟨h4, h5⟩ := h3 hxL
      refine Lv_mono ?_ _ h5
      rw [← rk_ord h4]; exact (isOrd_rk b).1 _ (rk_mem h2)
    exact (lst_spec (isOrd_rk b) h1 (by prove_def)).2.1
  obtain ⟨κ, h1, h2, h3, -⟩ := exists_closed_stage (δ := (omega : V)) (α₀ := csucc X)
    (G := fun α => G α ∪ (csucc α ∪ (lst (E α) ∪ rk (Lv X α)))) isReg_omega (isOrd_csucc X)
    (by prove_def) fun α hα => (hGo α hα).union ((isOrd_csucc α).union
      ((isOrd_lst _).union (isOrd_rk _)))
  have key : ∀ {α a : V}, α ∈ κ → IsOrd a →
      a ⊆ G α ∪ (csucc α ∪ (lst (E α) ∪ rk (Lv X α))) → a ∈ κ :=
    fun hα ha h4 => ha.mem_of_subset_of_mem h1.1 h4 (h3 _ hα)
  have hκ : sep (Vs κ) (InL X) = Lv X κ := by
    refine ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩
    · obtain ⟨h4, h5⟩ := (mem_sep (by prove_def)).1 hx
      have h6 : succ (rk x) ∈ κ := h1.2.2 _ ((mem_Vs h1.1).1 h4)
      refine Lv_mono (h1.1.1 _ (key h6 (isOrd_lst (E (succ (rk x)))) fun z hz => ?_)) _
        (hE _ x (mem_Vs_succ_rk x) h5)
      simp only [mem_union]; exact .inr (.inr (.inl hz))
    · rw [Lv_lim h1] at hx
      obtain ⟨α, hα, hx⟩ := (mem_bigU (by prove_def)).1 hx
      refine (mem_sep (by prove_def)).2 ⟨(mem_Vs h1.1).2 (h1.1.1 _
        (key hα (isOrd_rk (Lv X α)) fun z hz => ?_) _ (rk_mem hx)), α, h1.1.mem hα, hx⟩
      simp only [mem_union]; exact .inr (.inr (.inr hz))
  refine ⟨κ, isCard_of_csucc_closed h1.1 fun α hα => key hα (isOrd_csucc α) fun z hz => ?_,
    ⟨_, h2, leC_csucc X⟩, ?_⟩
  · simp only [mem_union]; exact .inr (.inl hz)
  · rw [← hκ]
    exact hG κ h1 fun α hα => key hα (hGo α (h1.1.mem hα)) fun z hz => mem_union.2 (.inl hz)

/-- **`ℝ^#` is the theory of `L(ℝ)`**, as far as the sentences without constants are concerned: a
sentence is true in `L(ℝ)` if and only if it belongs to `ℝ^#`. The model `Γ(ℝ^#, κ)` is `L_κ(ℝ)`
for every cardinal `κ > |ℝ|`, and some such level reflects the sentence. -/
theorem realize_iff_of_isSharp {B : V} (hB : IsSharp (Rl V) B) (φ : L.BoundedFormula Empty 0) :
    φ.Realize Empty.elim (![] : Fin 0 → ↥(classSub (InL (Rl V)))) ↔ opair (code φ) ∅ ∈ B := by
  obtain ⟨κ, h1, h2, h3⟩ := exists_card_reflect (Rl V) φ
  obtain ⟨β, I, h4, h5⟩ := hB.2.2 κ h1.1
  obtain rfl := (sec7_height hB h1 h2).1 β I h4 h5
  have h0 : IsIncr (∅ : V) ∅ I :=
    ⟨⟨fun z hz => (notMem_empty z hz).elim, fun z hz => (notMem_empty z hz).elim⟩,
      fun i j hj => (notMem_empty _ hj).elim⟩
  have h6 := h4.theory ∅ ∅ (code φ) ∅ empty_mem_omega h0 (code_mem_Vs φ) (empty_mem_FinSeq _)
  have h7 : interp ∅ (∅ : V) = ∅ := by
    refine eq_empty_iff.2 fun z hz => ?_
    obtain ⟨i, hi, -⟩ := (mem_lam (by prove_def)).1 hz
    simp at hi
  rw [h6, h7, ← rC_iff]
  have h8 := (sq_mem_Sat (M := Lv (Rl V) β) φ (c := ![]) fun i => i.elim0).trans
    (h3 ![] fun i => i.elim0)
  rw [show (fun i => ((![] : Fin 0 → ↥(classSub (InL (Rl V)))) i : V)) = ![] from
    Subsingleton.elim _ _]
  exact h8.symm

/-- The code of a formula is absolute. -/
@[simp] theorem _root_.SetModel.EndEmb.map_code {W U : Type*} [L.Structure W] [L.Structure U]
    [IsZF W] [IsZF U] (e : EndEmb W U) :
    ∀ {n : ℕ} (φ : L.BoundedFormula Empty n), e (code φ) = code φ := by
  have h0 : ∀ k : ℕ, e (num k) = num k := fun k => by
    induction k with
    | zero => exact e.map_empty
    | succ k ih => rw [num, e.map_succ, ih, num]
  have h1 : ∀ {n : ℕ} (t : L.Term (Empty ⊕ Fin n)), e (codeT t) = codeT t := fun t => by
    rcases t with (x | x) | f
    · exact x.elim
    · exact h0 x
    · exact f.elim
  have h2 : ∀ {l : ℕ} (r : Rel l) (w w' : Fin l → W) (u : Fin l → U), (∀ i, e (w i) = u i) →
      w = w' → e (codeR r w') = codeR r u := by
    rintro _ ⟨⟩ w _ u h3 rfl
    change e (opair (succ ∅) (opair (w 0) (w 1))) = opair (succ ∅) (opair (u 0) (u 1))
    simp only [EndEmb.map_opair, EndEmb.map_empty, EndEmb.map_succ, h3]
  intro n φ
  induction φ with
  | falsum => exact e.map_empty
  | equal s t =>
    change e (opair ∅ (opair (codeT s) (codeT t))) = opair ∅ (opair (codeT s) (codeT t))
    simp only [EndEmb.map_opair, EndEmb.map_empty, h1]
  | rel r ts => exact h2 r _ _ _ (fun i => h1 (ts i)) rfl
  | imp φ ψ h3 h4 =>
    change e (opair (succ (succ ∅)) (opair (SetModel.code φ) (SetModel.code ψ))) =
      opair (succ (succ ∅)) (opair (SetModel.code φ) (SetModel.code ψ))
    simp only [EndEmb.map_opair, EndEmb.map_empty, EndEmb.map_succ, h3, h4]
  | all φ h3 =>
    change e (opair (succ (succ (succ ∅))) (SetModel.code φ)) =
      opair (succ (succ (succ ∅))) (SetModel.code φ)
    simp only [EndEmb.map_opair, EndEmb.map_empty, EndEmb.map_succ, h3]

/-- If `ℝ^#` is contained in the sharp of the reals of another model, then the two models have the
same theory of `L(ℝ)`. -/
theorem elementarilyEquivalent_of_isSharp {W : Type u} [L.Structure W] [IsZFC W] {B : V} {B' : W}
    (hB : IsSharp (Rl V) B) (hB' : IsSharp (Rl W) B') (e : EndEmb V W)
    (h : ∀ z, z ∈ B → e z ∈ B') : classSub (InL (Rl V)) ≅[L] classSub (InL (Rl W)) := by
  have key : ∀ φ : L.BoundedFormula Empty 0,
      φ.Realize Empty.elim (![] : Fin 0 → ↥(classSub (InL (Rl V)))) →
        φ.Realize Empty.elim (![] : Fin 0 → classSub (InL (Rl W))) := fun φ h1 => by
    have h2 := h _ ((realize_iff_of_isSharp hB φ).1 h1)
    rw [e.map_opair, e.map_code, e.map_empty] at h2
    exact (realize_iff_of_isSharp hB' φ).2 h2
  have key' : ∀ φ : L.BoundedFormula Empty 0,
      φ.Realize Empty.elim (![] : Fin 0 → ↥(classSub (InL (Rl V)))) ↔
        φ.Realize Empty.elim (![] : Fin 0 → classSub (InL (Rl W))) := fun φ =>
    ⟨key φ, fun h1 => by_contra fun h2 => key (∼φ) (by simpa using h2) h1⟩
  rw [elementarilyEquivalent_iff]
  intro φ
  have h3 : ∀ (M : Type u) [L.Structure M], M ⊨ φ ↔
      BoundedFormula.Realize φ Empty.elim (![] : Fin 0 → M) := fun M _ => by
    change BoundedFormula.Realize φ default default ↔ _
    rw [Subsingleton.elim (default : Empty → M) Empty.elim,
      Subsingleton.elim (default : Fin 0 → M) (![] : Fin 0 → M)]
  rw [h3, h3]; exact key' φ

end Larson2012
