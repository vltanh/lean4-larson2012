module

public import SetModel.SetTheory.LeastLevel
public import SetModel.SetTheory.Skolem
public import SetModel.Determinacy.RepresentedOrdinals
public import SetModel.Determinacy.SeedMeasures
public import SetModel.Determinacy.SequenceRecursion

/-!
# Operations on the codes of formulas

The codes of formulas are the elements of `V_ω` that `SetModel.SetTheory.Satisfaction` describes.
The free variable `i` of a code is given by the entry `i` of the assignment `s`, and a quantifier
refers to the entry `dom s` of `snoc s x`.

* `cNot`, `cAnd`, `cEx`, `cAll`, `cImp`: the codes of the compound formulas.
* `exists_rename`: the variables of a code can be renamed by a function between natural numbers.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ} {M s a b c x : V}

/-! ### Compound formulas -/

/-- The code of an implication. -/
noncomputable def cImp (a b : V) : V := opair (succ (succ ∅)) (opair a b)

/-- The code of a universal formula. -/
noncomputable def cAll (a : V) : V := opair (succ (succ (succ ∅))) a

/-- The code of a negation. -/
noncomputable def cNot (a : V) : V := cImp a ∅

/-- The code of a conjunction. -/
noncomputable def cAnd (a b : V) : V := cNot (cImp a (cNot b))

/-- The code of an existential formula. -/
noncomputable def cEx (a : V) : V := cNot (cAll (cNot a))

/-- The code of an equivalence. -/
noncomputable def cIff (a b : V) : V := cAnd (cImp a b) (cImp b a)

/-- The code of the equality of the variables `i` and `j`. -/
noncomputable def cEq (i j : V) : V := opair ∅ (opair i j)

/-- The code of the formula that says that the variable `i` is an element of the variable `j`. -/
noncomputable def cMem (i j : V) : V := opair (succ ∅) (opair i j)

@[defn] protected theorem DT.cImp {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DT fun c => cImp (f c) (g c) := by unfold SetModel.cImp; prove_def

@[defn] protected theorem DT.cAll {f : (Fin n → V) → V} (hf : DT f) : DT fun c => cAll (f c) := by
  unfold SetModel.cAll; prove_def

@[defn] protected theorem DT.cNot {f : (Fin n → V) → V} (hf : DT f) : DT fun c => cNot (f c) := by
  unfold SetModel.cNot; prove_def

@[defn] protected theorem DT.cAnd {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DT fun c => cAnd (f c) (g c) := by unfold SetModel.cAnd; prove_def

@[defn] protected theorem DT.cIff {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DT fun c => cIff (f c) (g c) := by unfold SetModel.cIff; prove_def

@[defn] protected theorem DT.cEx {f : (Fin n → V) → V} (hf : DT f) : DT fun c => cEx (f c) := by
  unfold SetModel.cEx; prove_def

@[defn] protected theorem DT.cEq {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DT fun c => cEq (f c) (g c) := by unfold SetModel.cEq; prove_def

@[defn] protected theorem DT.cMem {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DT fun c => cMem (f c) (g c) := by unfold SetModel.cMem; prove_def

theorem opair_mem_Vs_omega (ha : a ∈ Vs (omega : V)) (hb : b ∈ Vs (omega : V)) :
    opair a b ∈ Vs (omega : V) := opair_mem_Vs isLim_omega ha hb

theorem mem_Vs_omega_of_mem_omega (ha : a ∈ (omega : V)) : a ∈ Vs (omega : V) :=
  ord_mem_Vs isLim_omega ha

theorem cImp_mem (ha : a ∈ Vs (omega : V)) (hb : b ∈ Vs (omega : V)) : cImp a b ∈ Vs (omega : V) :=
  opair_mem_Vs_omega (mem_Vs_omega_of_mem_omega (succ_mem_omega (succ_mem_omega empty_mem_omega)))
    (opair_mem_Vs_omega ha hb)

theorem cAll_mem (ha : a ∈ Vs (omega : V)) : cAll a ∈ Vs (omega : V) :=
  opair_mem_Vs_omega (mem_Vs_omega_of_mem_omega
    (succ_mem_omega (succ_mem_omega (succ_mem_omega empty_mem_omega)))) ha

theorem cNot_mem (ha : a ∈ Vs (omega : V)) : cNot a ∈ Vs (omega : V) :=
  cImp_mem ha (mem_Vs_omega_of_mem_omega empty_mem_omega)

theorem cAnd_mem (ha : a ∈ Vs (omega : V)) (hb : b ∈ Vs (omega : V)) : cAnd a b ∈ Vs (omega : V) :=
  cNot_mem (cImp_mem ha (cNot_mem hb))

theorem cIff_mem (ha : a ∈ Vs (omega : V)) (hb : b ∈ Vs (omega : V)) : cIff a b ∈ Vs (omega : V) :=
  cAnd_mem (cImp_mem ha hb) (cImp_mem hb ha)

theorem cEx_mem (ha : a ∈ Vs (omega : V)) : cEx a ∈ Vs (omega : V) :=
  cNot_mem (cAll_mem (cNot_mem ha))

theorem cEq_mem (ha : a ∈ Vs (omega : V)) (hb : b ∈ Vs (omega : V)) : cEq a b ∈ Vs (omega : V) :=
  opair_mem_Vs_omega (mem_Vs_omega_of_mem_omega empty_mem_omega) (opair_mem_Vs_omega ha hb)

theorem cMem_mem (ha : a ∈ Vs (omega : V)) (hb : b ∈ Vs (omega : V)) : cMem a b ∈ Vs (omega : V) :=
  opair_mem_Vs_omega (mem_Vs_omega_of_mem_omega (succ_mem_omega empty_mem_omega))
    (opair_mem_Vs_omega ha hb)

section Sat

variable (hs : s ∈ FinSeq M)
include hs

theorem mem_Sat_cImp : s ∈ Sat M (cImp a b) ↔ (s ∈ Sat M a → s ∈ Sat M b) := mem_Sat_imp hs

theorem mem_Sat_cAll : s ∈ Sat M (cAll a) ↔ ∀ x, x ∈ M → snoc s x ∈ Sat M a := mem_Sat_all hs

theorem mem_Sat_cNot : s ∈ Sat M (cNot a) ↔ s ∉ Sat M a := by
  rw [cNot, mem_Sat_cImp hs]
  exact ⟨fun h h' => not_mem_Sat_empty hs (h h'), fun h h' => (h h').elim⟩

theorem mem_Sat_cAnd : s ∈ Sat M (cAnd a b) ↔ s ∈ Sat M a ∧ s ∈ Sat M b := by
  rw [cAnd, mem_Sat_cNot hs, mem_Sat_cImp hs, mem_Sat_cNot hs]; tauto

theorem mem_Sat_cIff : s ∈ Sat M (cIff a b) ↔ (s ∈ Sat M a ↔ s ∈ Sat M b) := by
  rw [cIff, mem_Sat_cAnd hs, mem_Sat_cImp hs, mem_Sat_cImp hs]; tauto

theorem mem_Sat_cEx : s ∈ Sat M (cEx a) ↔ ∃ x, x ∈ M ∧ snoc s x ∈ Sat M a := by
  rw [cEx, mem_Sat_cNot hs, mem_Sat_cAll hs]
  constructor
  · intro h
    by_contra h'
    exact h fun x hx => (mem_Sat_cNot (snoc_mem_FinSeq hs hx)).2 fun h1 => h' ⟨x, hx, h1⟩
  · rintro ⟨x, hx, h⟩ h'
    exact (mem_Sat_cNot (snoc_mem_FinSeq hs hx)).1 (h' x hx) h

theorem mem_Sat_cEq {i j : V} : s ∈ Sat M (cEq i j) ↔ app s i = app s j := mem_Sat_eq hs

theorem mem_Sat_cMem {i j : V} : s ∈ Sat M (cMem i j) ↔ app s i ∈ app s j := mem_Sat_mem hs

end Sat

/-! ### Finite sequences -/

theorem app_snoc (hs : s ∈ FinSeq M) (hx : x ∈ M) {i : V} (hi : i ∈ dom s) :
    app (snoc s x) i = app s i := app_snoc_of_mem (mem_FinSeq_dom hs).2 hx hi

theorem app_snoc_dom (hs : s ∈ FinSeq M) (hx : x ∈ M) : app (snoc s x) (dom s) = x :=
  app_snoc_last (mem_FinSeq_dom hs).2 hx

/-- Induction on the length of a finite sequence of elements of `M`. -/
theorem FinSeq_induction_mem {Q : V → Prop} (h0 : Q ∅)
    (h1 : ∀ s x, s ∈ FinSeq M → x ∈ M → Q s → Q (snoc s x)) (hs : s ∈ FinSeq M)
    (hQ : DP fun c : Fin 1 → V => Q (c 0) := by prove_def) : Q s := by
  have hQ' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DP fun c => Q (f c) :=
    fun hf => DP.comp₁ hQ hf
  exact (FinSeq_induction (Q := fun s => s ∈ FinSeq M ∧ Q s) ⟨empty_mem_FinSeq M, h0⟩
    (fun s x hx h => ⟨snoc_mem_FinSeq h.1 hx, h1 s x h.1 hx h.2⟩) hs).2

/-! ### Renaming of variables -/

/-- **Renaming.** For each code `c` and each function `f : k → m` there is a code `c'` such that `c`
holds of the assignment `s` of length `k` if and only if `c'` holds of the assignment `s'` of length
`m`, whenever `s = s' ∘ f`. The code `c'` is the same for all structures. -/
theorem exists_rename (c : V) : c ∈ Vs (omega : V) → ∀ k m f, k ∈ (omega : V) → m ∈ (omega : V) →
    IsFunc f k m → ∃ c', c' ∈ Vs (omega : V) ∧ ∀ M s s', s ∈ FinSeq M → s' ∈ FinSeq M →
      dom s = k → dom s' = m → (∀ i, i ∈ k → app s' (app f i) = app s i) →
      (s ∈ Sat M c ↔ s' ∈ Sat M c') := by
  refine tc_induction (P := fun c => c ∈ Vs (omega : V) → ∀ k m f, k ∈ (omega : V) →
    m ∈ (omega : V) → IsFunc f k m → ∃ c', c' ∈ Vs (omega : V) ∧ ∀ M s s', s ∈ FinSeq M →
      s' ∈ FinSeq M → dom s = k → dom s' = m → (∀ i, i ∈ k → app s' (app f i) = app s i) →
      (s ∈ Sat M c ↔ s' ∈ Sat M c')) (fun c ih hc k m f hk hm hf => ?_) c
  -- the new name of a variable
  have hvar : ∀ i : V, ∃ i' : V, i' ∈ Vs (omega : V) ∧ ∀ M s s' : V, s ∈ FinSeq M → s' ∈ FinSeq M →
      dom s = k → dom s' = m → (∀ i, i ∈ k → app s' (app f i) = app s i) →
      app s i = app s' i' := fun i => by
    by_cases hi : i ∈ k
    · exact ⟨app f i, mem_Vs_omega_of_mem_omega (mem_omega_subset hm _ (hf.app_mem hi)),
        fun M s s' _ _ _ _ h => (h i hi).symm⟩
    · refine ⟨m, mem_Vs_omega_of_mem_omega hm, fun M s s' _ _ h1 h2 _ => ?_⟩
      rw [app_eq_empty_of_notMem (h1 ▸ hi), app_eq_empty_of_notMem (h2 ▸ mem_irrefl m)]
  have hV : ∀ {t a : V}, opair t a ∈ Vs (omega : V) → a ∈ Vs (omega : V) := fun {t a} h => by
    have h1 := isTrans_Vs isOrd_omega _ h (upair t a) (mem_upair.2 (.inr rfl))
    exact isTrans_Vs isOrd_omega _ h1 a (mem_upair.2 (.inr rfl))
  have hV' : ∀ {t a : V}, opair t a ∈ Vs (omega : V) → t ∈ Vs (omega : V) := fun {t a} h => by
    have h1 := isTrans_Vs isOrd_omega _ h (upair t a) (mem_upair.2 (.inr rfl))
    exact isTrans_Vs isOrd_omega _ h1 t (mem_upair.2 (.inl rfl))
  by_cases hshape : (∃ i j, c = cEq i j) ∨ (∃ i j, c = cMem i j) ∨ (∃ a b, c = cImp a b) ∨
      ∃ a, c = cAll a
  · rcases hshape with ⟨i, j, rfl⟩ | ⟨i, j, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, rfl⟩
    · obtain ⟨i', hi', h1⟩ := hvar i
      obtain ⟨j', hj', h2⟩ := hvar j
      refine ⟨cEq i' j', cEq_mem hi' hj', fun M s s' hs hs' hd hd' h => ?_⟩
      rw [mem_Sat_cEq hs, mem_Sat_cEq hs', h1 M s s' hs hs' hd hd' h, h2 M s s' hs hs' hd hd' h]
    · obtain ⟨i', hi', h1⟩ := hvar i
      obtain ⟨j', hj', h2⟩ := hvar j
      refine ⟨cMem i' j', cMem_mem hi' hj', fun M s s' hs hs' hd hd' h => ?_⟩
      rw [mem_Sat_cMem hs, mem_Sat_cMem hs', h1 M s s' hs hs' hd hd' h, h2 M s s' hs hs' hd hd' h]
    · obtain ⟨a', ha', h1⟩ := ih a mem_tc_opair_left (hV' (hV hc)) k m f hk hm hf
      obtain ⟨b', hb', h2⟩ := ih b mem_tc_opair_right (hV (hV hc)) k m f hk hm hf
      refine ⟨cImp a' b', cImp_mem ha' hb', fun M s s' hs hs' hd hd' h => ?_⟩
      rw [mem_Sat_cImp hs, mem_Sat_cImp hs', h1 M s s' hs hs' hd hd' h, h2 M s s' hs hs' hd hd' h]
    · have hf' : f ∈ FinSeq m := mem_FinSeq_of_isFunc hk hf
      have hfs : IsFunc f k (succ m) := hf.isFn.isFunc fun i hi =>
        mem_succ.2 (.inl (hf.app_mem hi))
      have hg := isFunc_snoc hfs (mem_succ.2 (.inr rfl))
      obtain ⟨a', ha', h1⟩ := ih a mem_tc_opair (hV hc) (succ k) (succ m) (snoc f m)
        (succ_mem_omega hk) (succ_mem_omega hm) hg
      refine ⟨cAll a', cAll_mem ha', fun M s s' hs hs' hd hd' h => ?_⟩
      rw [mem_Sat_cAll hs, mem_Sat_cAll hs']
      refine forall₂_congr fun x hx => h1 M _ _ (snoc_mem_FinSeq hs hx) (snoc_mem_FinSeq hs' hx)
        (by rw [dom_snoc hs hx, hd]) (by rw [dom_snoc hs' hx, hd']) fun i hi => ?_
      rcases mem_succ.1 hi with hi | rfl
      · rw [app_snoc_of_mem hfs (mem_succ.2 (.inr rfl)) hi,
          app_snoc hs' hx (hd' ▸ hf.app_mem hi), app_snoc hs hx (hd ▸ hi), h i hi]
      · rw [app_snoc_last hfs (mem_succ.2 (.inr rfl))]
        subst hd hd'
        rw [app_snoc_dom hs' hx, app_snoc_dom hs hx]
  · refine ⟨∅, mem_Vs_omega_of_mem_omega empty_mem_omega, fun M s s' _ hs' _ _ _ =>
      iff_of_false (fun h => hshape (shape_of_mem_Sat h)) (not_mem_Sat_empty hs')⟩

/-- Renaming for a formula with one more variable, which stays the last one. -/
theorem exists_rename_snoc {k m f : V} (hc : c ∈ Vs (omega : V)) (hk : k ∈ (omega : V))
    (hm : m ∈ (omega : V)) (hf : IsFunc f k m) : ∃ c', c' ∈ Vs (omega : V) ∧ ∀ M s s' x,
      s ∈ FinSeq M → s' ∈ FinSeq M → x ∈ M → dom s = k → dom s' = m →
      (∀ i, i ∈ k → app s' (app f i) = app s i) → (snoc s x ∈ Sat M c ↔ snoc s' x ∈ Sat M c') := by
  have hfs : IsFunc f k (succ m) := hf.isFn.isFunc fun i hi => mem_succ.2 (.inl (hf.app_mem hi))
  obtain ⟨c', hc', h1⟩ := exists_rename c hc (succ k) (succ m) (snoc f m) (succ_mem_omega hk)
    (succ_mem_omega hm) (isFunc_snoc hfs (mem_succ.2 (.inr rfl)))
  refine ⟨c', hc', fun M s s' x hs hs' hx hd hd' h => h1 M _ _ (snoc_mem_FinSeq hs hx)
    (snoc_mem_FinSeq hs' hx) (by rw [dom_snoc hs hx, hd]) (by rw [dom_snoc hs' hx, hd'])
    fun i hi => ?_⟩
  rcases mem_succ.1 hi with hi | rfl
  · rw [app_snoc_of_mem hfs (mem_succ.2 (.inr rfl)) hi, app_snoc hs' hx (hd' ▸ hf.app_mem hi),
      app_snoc hs hx (hd ▸ hi), h i hi]
  · rw [app_snoc_last hfs (mem_succ.2 (.inr rfl))]
    subst hd hd'
    rw [app_snoc_dom hs' hx, app_snoc_dom hs hx]

end SetModel
