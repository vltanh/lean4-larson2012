module

public import Larson2012.Basic.SetTheory.CodeDerivations
public import SetModel.SetTheory.Mostowski

/-!
# Transitive models from a truth definition on terms

Let `G` be a set of terms with a relation `W(d, w)` between codes `d` of formulas and finite
sequences `w` of terms. Suppose that `W` satisfies the clauses of the definition of truth, where the
relations `E` and `Q` interpret `∈` and `=`, and that `E` is well-founded and extensional up to `Q`.
Then the Mostowski collapse of `E` is a transitive set `M`, and `W(d, w)` holds if and only if the
formula with the code `d` holds in `M` of the collapses of the terms in `w` (`exists_termModel`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

/-- The term `x` is the value of the variable `i` for the sequence `w` of terms. The value is `o` if
there is no such variable. -/
def VarAt (o w i x : V) : Prop := (i ∈ dom w ∧ x = app w i) ∨ (i ∉ dom w ∧ x = o)

theorem exists_varAt {G o w : V} (ho : o ∈ G) (hw : w ∈ FinSeq G) (i : V) :
    ∃ x, x ∈ G ∧ VarAt o w i x := by
  by_cases hi : i ∈ dom w
  · exact ⟨_, (mem_FinSeq_dom hw).2.app_mem hi, .inl ⟨hi, rfl⟩⟩
  · exact ⟨o, ho, .inr ⟨hi, rfl⟩⟩

/-- **The transitive model of a truth definition on terms.** -/
theorem exists_termModel {G o : V} {E Q W : V → V → Prop}
    (hE : DP fun c : Fin 2 → V => E (c 0) (c 1)) (hQ : DP fun c : Fin 2 → V => Q (c 0) (c 1))
    (hW : DP fun c : Fin 2 → V => W (c 0) (c 1)) (ho : o ∈ G)
    (wf : ∀ T, T ⊆ G → (∃ x, x ∈ T) → ∃ x, x ∈ T ∧ ∀ y, y ∈ T → ¬ E y x)
    (symm : ∀ x y, x ∈ G → y ∈ G → Q x y → Q y x)
    (right : ∀ x y z, x ∈ G → y ∈ G → z ∈ G → Q x y → E z x → E z y)
    (left : ∀ x y z, x ∈ G → y ∈ G → z ∈ G → Q x y → E x z → E y z)
    (ext : ∀ x y, x ∈ G → y ∈ G → (∀ z, z ∈ G → (E z x ↔ E z y)) → Q x y)
    (empty : ∀ z, z ∈ G → ¬ E z o)
    (shape : ∀ d w, d ∈ Vs (omega : V) → w ∈ FinSeq G → W d w → IsShape d)
    (imp : ∀ a b w, a ∈ Vs (omega : V) → b ∈ Vs (omega : V) → w ∈ FinSeq G →
      (W (cImp a b) w ↔ (W a w → W b w)))
    (all : ∀ a w, a ∈ Vs (omega : V) → w ∈ FinSeq G →
      (W (cAll a) w ↔ ∀ x, x ∈ G → W a (snoc w x)))
    (mem : ∀ i j w x y, i ∈ Vs (omega : V) → j ∈ Vs (omega : V) → w ∈ FinSeq G → VarAt o w i x →
      VarAt o w j y → (W (cMem i j) w ↔ E x y))
    (eq : ∀ i j w x y, i ∈ Vs (omega : V) → j ∈ Vs (omega : V) → w ∈ FinSeq G → VarAt o w i x →
      VarAt o w j y → (W (cEq i j) w ↔ Q x y)) :
    ∃ M π, IsTrans M ∧ IsFunc π G M ∧ (∀ y, y ∈ M → ∃ x, x ∈ G ∧ app π x = y) ∧
      (∀ x y, x ∈ G → y ∈ G → (app π x ∈ app π y ↔ E x y)) ∧
      (∀ x y, x ∈ G → y ∈ G → (app π x = app π y ↔ Q x y)) ∧
      ∀ d w, d ∈ Vs (omega : V) → w ∈ FinSeq G → (assign π w ∈ Sat M d ↔ W d w) := by
  have dE : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => E (f c) (g c) :=
    fun hf hg => DP.comp₂ hE hf hg
  have dQ : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => Q (f c) (g c) :=
    fun hf hg => DP.comp₂ hQ hf hg
  have dW : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => W (f c) (g c) :=
    fun hf hg => DP.comp₂ hW hf hg
  obtain ⟨c, hc⟩ := exists_collapse hE wf
  obtain ⟨π, hπ⟩ : ∃ π, π = lam G (app c) := ⟨_, rfl⟩
  have hπa : ∀ {x}, x ∈ G → app π x = app c x := fun hx => by rw [hπ, app_lam hx]
  obtain ⟨M, hM⟩ : ∃ M, ∀ y, y ∈ M ↔ ∃ x, x ∈ G ∧ y = app c x :=
    ⟨repl G (app c), fun y => mem_repl (by prove_def)⟩
  have hπM : ∀ x, x ∈ G → app π x ∈ M := fun x hx => (hM _).2 ⟨x, hx, hπa hx⟩
  have hπF : IsFunc π G M := by
    have h1 : IsFn π G := hπ ▸ isFn_lam G
    exact h1.isFunc hπM
  have hMT : IsTrans M := fun y hy z hz => by
    obtain ⟨x, hx, rfl⟩ := (hM y).1 hy
    obtain ⟨x', hx', -, rfl⟩ := (hc x hx z).1 hz
    exact (hM _).2 ⟨x', hx', rfl⟩
  -- the collapse is injective up to `Q`
  have hinj : ∀ u x y, x ∈ G → y ∈ G → u = app c x → u = app c y → Q x y := by
    refine fun u => mem_induction (P := fun u => ∀ x y, x ∈ G → y ∈ G → u = app c x →
      u = app c y → Q x y) (by prove_def) (fun u ih x y hx hy hxu hyu => ?_) u
    have key : ∀ x y, x ∈ G → y ∈ G → u = app c x → u = app c y → ∀ z, z ∈ G → E z x → E z y := by
      intro x y hx hy hxu hyu z hz hzx
      have h1 : app c z ∈ u := hxu ▸ (hc x hx _).2 ⟨z, hz, hzx, rfl⟩
      obtain ⟨z', hz', h2, h3⟩ := (hc y hy _).1 (hyu ▸ h1)
      exact left z' z y hz' hz hy (symm z z' hz hz' (ih _ h1 z z' hz hz' rfl h3)) h2
    exact ext x y hx hy fun z hz => ⟨key x y hx hy hxu hyu z hz, key y x hy hx hyu hxu z hz⟩
  have hQeq : ∀ x y, x ∈ G → y ∈ G → (app c x = app c y ↔ Q x y) := fun x y hx hy =>
    ⟨fun h1 => hinj _ x y hx hy rfl h1, fun h1 => SetModel.ext fun z => by
      rw [hc x hx, hc y hy]
      exact exists_congr fun w => and_congr_right fun hw => and_congr_left fun _ =>
        ⟨right x y w hx hy hw h1, right y x w hy hx hw (symm x y hx hy h1)⟩⟩
  have hEmem : ∀ x y, x ∈ G → y ∈ G → (app c x ∈ app c y ↔ E x y) := fun x y hx hy => by
    rw [hc y hy]
    refine ⟨fun ⟨z, hz, h1, h2⟩ => ?_, fun h1 => ⟨x, hx, h1, rfl⟩⟩
    exact left z x y hz hx hy (symm x z hx hz (hinj _ x z hx hz rfl h2)) h1
  have hco : app c o = ∅ := eq_empty_iff.2 fun z hz => by
    obtain ⟨x, hx, h1, -⟩ := (hc o ho z).1 hz
    exact empty x hx h1
  have hv : ∀ {w i x}, w ∈ FinSeq G → x ∈ G → VarAt o w i x → app (assign π w) i = app c x := by
    rintro w i x hw hx (⟨hi, rfl⟩ | ⟨hi, rfl⟩)
    · rw [app_assign hi, hπa hx]
    · rw [app_eq_empty_of_notMem (by rwa [dom_assign]), hco]
  refine ⟨M, π, hMT, hπF, fun y hy => ?_, fun x y hx hy => by rw [hπa hx, hπa hy, hEmem x y hx hy],
    fun x y hx hy => by rw [hπa hx, hπa hy, hQeq x y hx hy], fun d => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := (hM y).1 hy
    exact ⟨x, hx, hπa hx⟩
  · refine tc_induction (P := fun d => ∀ w, d ∈ Vs (omega : V) → w ∈ FinSeq G →
      (assign π w ∈ Sat M d ↔ W d w)) (fun d ih w hd hw => ?_) d
    have hs := assign_mem hπM hw
    by_cases hsh : IsShape d
    · rcases id hsh with ⟨i, hi, j, hj, rfl⟩ | ⟨i, hi, j, hj, rfl⟩ | ⟨a, ha, b, hb, rfl⟩ |
        ⟨a, ha, rfl⟩
      · obtain ⟨x, hx, h1⟩ := exists_varAt ho hw i
        obtain ⟨y, hy, h2⟩ := exists_varAt ho hw j
        rw [mem_Sat_cEq hs, eq i j w x y hi hj hw h1 h2, hv hw hx h1, hv hw hy h2, hQeq x y hx hy]
      · obtain ⟨x, hx, h1⟩ := exists_varAt ho hw i
        obtain ⟨y, hy, h2⟩ := exists_varAt ho hw j
        rw [mem_Sat_cMem hs, mem i j w x y hi hj hw h1 h2, hv hw hx h1, hv hw hy h2,
          hEmem x y hx hy]
      · rw [mem_Sat_cImp hs, imp a b w ha hb hw, ih a mem_tc_opair_left w ha hw,
          ih b mem_tc_opair_right w hb hw]
      · rw [mem_Sat_cAll hs, all a w ha hw]
        constructor
        · intro h1 x hx
          rw [← ih a mem_tc_opair _ ha (snoc_mem_FinSeq hw hx), assign_snoc hπM hw hx]
          exact h1 _ (hπM x hx)
        · intro h1 y hy
          obtain ⟨x, hx, rfl⟩ := (hM y).1 hy
          rw [← hπa hx, ← assign_snoc hπM hw hx, ih a mem_tc_opair _ ha (snoc_mem_FinSeq hw hx)]
          exact h1 x hx
    · exact iff_of_false (not_mem_Sat_of_not_isShape hd hsh) fun h1 => hsh (shape d w hd hw h1)

end SetModel
