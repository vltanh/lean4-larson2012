module

public import Larson2012.Basic.SetTheory.BoundedByHF
public import Larson2012.Basic.SetTheory.ElementaryCorrespondence
public import Larson2012.Basic.SetTheory.ElementarySubmodels

/-!
# Renaming of codes by hereditarily finite derivations

The operation on codes of formulas that renames variables is defined by recursion. Its graph is
given here by a `Δ₀` formula with the parameter `V_ω`: a derivation, which is a hereditarily finite
set, shows that a code is the result of the operation.

* `Ren f m c c'`: the code `c'` is obtained from `c` by the renaming of the variables `i` in the
  domain of `f` to `f(i)`, where `m` is the number of the variables of `c'` (`Ren.iff`,
  `exists_ren`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}
  {C F K M P Q T T' a b c c' d e f g i i' j k l m s s' w x y : V}

/-! ### Renaming -/

/-- `c` has the form of a code. -/
def IsShape (c : V) : Prop :=
  (∃ i, i ∈ Vs (omega : V) ∧ ∃ j, j ∈ Vs (omega : V) ∧ c = cEq i j) ∨
  (∃ i, i ∈ Vs (omega : V) ∧ ∃ j, j ∈ Vs (omega : V) ∧ c = cMem i j) ∨
  (∃ a, a ∈ Vs (omega : V) ∧ ∃ b, b ∈ Vs (omega : V) ∧ c = cImp a b) ∨
  ∃ a, a ∈ Vs (omega : V) ∧ c = cAll a

@[defn] protected theorem DP.isShape {f : (Fin n → V) → V} (hf : DT f) :
    DP fun c => IsShape (f c) := by unfold IsShape; prove_def

/-- The variable `i` gets the number `i' = f(i)`, or `i' = m` if `i` is not in the domain of `f`. -/
def RenVar (f m i i' : V) : Prop := (i ∈ dom f ∧ i' = app f i) ∨ (i ∉ dom f ∧ i' = m)

@[defn] protected theorem DP.renVar {f g h k : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h)
    (hk : DT k) : DP fun c => RenVar (f c) (g c) (h c) (k c) := by unfold RenVar; prove_def

/-- The element `w = ⟨⟨f, m⟩, ⟨c, c'⟩⟩` of a derivation follows from the elements of `T`. -/
def RenStep (T w : V) : Prop :=
  ∃ f, f ∈ Vs (omega : V) ∧ ∃ m, m ∈ Vs (omega : V) ∧ ∃ c, c ∈ Vs (omega : V) ∧
  ∃ c', c' ∈ Vs (omega : V) ∧ w = opair (opair f m) (opair c c') ∧
  ((∃ i, i ∈ Vs (omega : V) ∧ ∃ j, j ∈ Vs (omega : V) ∧ ∃ i', i' ∈ Vs (omega : V) ∧
      ∃ j', j' ∈ Vs (omega : V) ∧ RenVar f m i i' ∧ RenVar f m j j' ∧
        ((c = cEq i j ∧ c' = cEq i' j') ∨ (c = cMem i j ∧ c' = cMem i' j'))) ∨
    (∃ a, a ∈ Vs (omega : V) ∧ ∃ b, b ∈ Vs (omega : V) ∧ ∃ a', a' ∈ Vs (omega : V) ∧
      ∃ b', b' ∈ Vs (omega : V) ∧ c = cImp a b ∧ c' = cImp a' b' ∧
        opair (opair f m) (opair a a') ∈ T ∧ opair (opair f m) (opair b b') ∈ T) ∨
    (∃ a, a ∈ Vs (omega : V) ∧ ∃ a', a' ∈ Vs (omega : V) ∧ c = cAll a ∧ c' = cAll a' ∧
      opair (opair (snoc f m) (succ m)) (opair a a') ∈ T) ∨
    (¬ IsShape c ∧ c' = ∅))

@[defn] protected theorem DP.renStep {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DP fun c => RenStep (f c) (g c) := by unfold RenStep; prove_def

/-- The code `c'` with `m` variables is obtained from `c` by the renaming of the variables with the
function `f`. -/
def Ren (f m c c' : V) : Prop := ∃ T, T ∈ Vs (omega : V) ∧ (∀ w, w ∈ T → RenStep T w) ∧
  opair (opair f m) (opair c c') ∈ T

@[defn] protected theorem DP.ren {f g h k : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h)
    (hk : DT k) : DP fun c => Ren (f c) (g c) (h c) (k c) := by unfold Ren; prove_def

theorem HP.isShape {G : ∀ A : ZModel.{u}, (Fin n → A) → Prop} [IsCx G]
    {f : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : HT G f) : HP G fun A c => IsShape (f A c) :=
  HP.comp₁ (R := fun _ x => IsShape x) (by unfold IsShape; prove_hp) hf

theorem HP.renVar {G : ∀ A : ZModel.{u}, (Fin n → A) → Prop} [IsCx G]
    {f g h k : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : HT G f) (hg : HT G g) (hh : HT G h)
    (hk : HT G k) : HP G fun A c => RenVar (f A c) (g A c) (h A c) (k A c) :=
  HP.comp₄ (R := fun _ x y z w => RenVar x y z w) (by unfold RenVar; prove_hp) hf hg hh hk

macro_rules
  | `(tactic| hp_step) => `(tactic| first
    | (with_reducible refine HP.isShape ?_) <;> (prove_ht; done)
    | (with_reducible refine HP.renVar ?_ ?_ ?_ ?_) <;> (prove_ht; done))

theorem HP.ren {G : ∀ A : ZModel.{u}, (Fin n → A) → Prop} [IsCx G]
    {f g h k : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : HT G f) (hg : HT G g) (hh : HT G h)
    (hk : HT G k) : HP G fun A c => Ren (f A c) (g A c) (h A c) (k A c) :=
  HP.comp₄ (R := fun _ x y z w => Ren x y z w) (by unfold Ren RenStep; prove_hp) hf hg hh hk

macro_rules
  | `(tactic| hp_step) => `(tactic|
    (with_reducible refine HP.ren ?_ ?_ ?_ ?_) <;> (prove_ht; done))

theorem isShape_iff (hc : c ∈ Vs (omega : V)) : IsShape c ↔
    (∃ i j, c = cEq i j) ∨ (∃ i j, c = cMem i j) ∨ (∃ a b, c = cImp a b) ∨ ∃ a, c = cAll a := by
  constructor
  · rintro (⟨i, _, j, _, h⟩ | ⟨i, _, j, _, h⟩ | ⟨a, _, b, _, h⟩ | ⟨a, _, h⟩)
    exacts [.inl ⟨i, j, h⟩, .inr (.inl ⟨i, j, h⟩), .inr (.inr (.inl ⟨a, b, h⟩)),
      .inr (.inr (.inr ⟨a, h⟩))]
  · rintro (⟨i, j, rfl⟩ | ⟨i, j, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, rfl⟩)
    · have h := mem_Vs_omega_of_opair (mem_Vs_omega_of_opair hc).2
      exact .inl ⟨i, h.1, j, h.2, rfl⟩
    · have h := mem_Vs_omega_of_opair (mem_Vs_omega_of_opair hc).2
      exact .inr (.inl ⟨i, h.1, j, h.2, rfl⟩)
    · have h := mem_Vs_omega_of_opair (mem_Vs_omega_of_opair hc).2
      exact .inr (.inr (.inl ⟨a, h.1, b, h.2, rfl⟩))
    · exact .inr (.inr (.inr ⟨a, (mem_Vs_omega_of_opair hc).2, rfl⟩))

theorem not_mem_Sat_of_not_isShape (hc : c ∈ Vs (omega : V)) (h : ¬ IsShape c) : s ∉ Sat M c := by
  rw [isShape_iff hc] at h
  rcases code_cases c with h1 | h1 | h1 | h1 | h1
  exacts [(h (.inl h1)).elim, (h (.inr (.inl h1))).elim, (h (.inr (.inr (.inl h1)))).elim,
    (h (.inr (.inr (.inr h1)))).elim, h1 M s]

theorem cEq_ne_cMem : cEq i j ≠ cMem i' k := fun h => succ_ne_empty _ (opair_inj.1 h).1.symm

theorem cEq_ne_cImp : cEq i j ≠ cImp a b := fun h => succ_ne_empty _ (opair_inj.1 h).1.symm

theorem cEq_ne_cAll : cEq i j ≠ cAll a := fun h => succ_ne_empty _ (opair_inj.1 h).1.symm

theorem cMem_ne_cImp : cMem i j ≠ cImp a b := fun h =>
  succ_ne_empty _ (succ_inj (opair_inj.1 h).1).symm

theorem cMem_ne_cAll : cMem i j ≠ cAll a := fun h =>
  succ_ne_empty _ (succ_inj (opair_inj.1 h).1).symm

theorem cImp_ne_cAll : cImp a b ≠ cAll c := fun h =>
  succ_ne_empty _ (succ_inj (succ_inj (opair_inj.1 h).1)).symm

theorem cImp_inj (h : cImp a b = cImp c d) : a = c ∧ b = d := opair_inj.1 (opair_inj.1 h).2

theorem cAll_inj (h : cAll a = cAll b) : a = b := (opair_inj.1 h).2

theorem cEq_inj (h : cEq a b = cEq c d) : a = c ∧ b = d := opair_inj.1 (opair_inj.1 h).2

theorem cMem_inj (h : cMem a b = cMem c d) : a = c ∧ b = d := opair_inj.1 (opair_inj.1 h).2

theorem RenVar.app_eq (h : RenVar f m i i') (hf : IsFunc f k m) (hd : dom s = k)
    (hd' : dom s' = m) (h1 : ∀ i, i ∈ k → app s' (app f i) = app s i) : app s' i' = app s i := by
  rw [RenVar, hf.dom_eq] at h
  rcases h with ⟨h2, rfl⟩ | ⟨h2, rfl⟩
  · exact h1 i h2
  · have h3 : i' ∉ dom s' := by rw [hd']; exact mem_irrefl _
    have h4 : i ∉ dom s := by rwa [hd]
    rw [app_eq_empty_of_notMem h3, app_eq_empty_of_notMem h4]

/-- The assignments for a renamed formula, followed by one more element. -/
theorem app_snoc_comp (hf : IsFunc f k m) (hs : s ∈ FinSeq M) (hs' : s' ∈ FinSeq M) (hx : x ∈ M)
    (hd : dom s = k) (hd' : dom s' = m) (h : ∀ i, i ∈ k → app s' (app f i) = app s i) :
    ∀ i, i ∈ succ k → app (snoc s' x) (app (snoc f m) i) = app (snoc s x) i := fun i hi => by
  have hfs : IsFunc f k (succ m) := hf.isFn.isFunc fun i hi => mem_succ.2 (.inl (hf.app_mem hi))
  rcases mem_succ.1 hi with hi | rfl
  · rw [app_snoc_of_mem hfs (mem_succ.2 (.inr rfl)) hi, app_snoc hs' hx (hd' ▸ hf.app_mem hi),
      app_snoc hs hx (hd ▸ hi), h i hi]
  · rw [app_snoc_last hfs (mem_succ.2 (.inr rfl))]
    subst hd hd'
    rw [app_snoc_dom hs' hx, app_snoc_dom hs hx]

/-- **Semantics of the renaming.** The code `c` holds of the assignment `s` of length `k` if and
only if `c'` holds of the assignment `s'` of length `m`, whenever `s = s' ∘ f`. -/
theorem Ren.iff (h : Ren f m c c') (hk : k ∈ (omega : V)) (hm : m ∈ (omega : V))
    (hf : IsFunc f k m) (hs : s ∈ FinSeq M) (hs' : s' ∈ FinSeq M) (hd : dom s = k)
    (hd' : dom s' = m) (h1 : ∀ i, i ∈ k → app s' (app f i) = app s i) :
    s ∈ Sat M c ↔ s' ∈ Sat M c' := by
  obtain ⟨T, hT, hT1, h2⟩ := h
  revert hk hm hf hs hs' hd hd' h1 h2
  suffices H : ∀ k m f c' s s', opair (opair f m) (opair c c') ∈ T → k ∈ (omega : V) →
      m ∈ (omega : V) → IsFunc f k m → s ∈ FinSeq M → s' ∈ FinSeq M → dom s = k → dom s' = m →
        (∀ i, i ∈ k → app s' (app f i) = app s i) → (s ∈ Sat M c ↔ s' ∈ Sat M c') from
    fun hk hm hf hs hs' hd hd' h1 h2 => H k m f c' s s' h2 hk hm hf hs hs' hd hd' h1
  refine tc_induction (P := fun c => ∀ k m f c' s s', opair (opair f m) (opair c c') ∈ T →
    k ∈ (omega : V) → m ∈ (omega : V) → IsFunc f k m → s ∈ FinSeq M → s' ∈ FinSeq M →
      dom s = k → dom s' = m → (∀ i, i ∈ k → app s' (app f i) = app s i) →
        (s ∈ Sat M c ↔ s' ∈ Sat M c')) (fun c ih k m f c' s s' h2 hk hm hf hs hs' hd hd' h1 => ?_) c
  obtain ⟨f₁, -, m₁, -, c₁, hc₁, c₁', -, h3, h4⟩ := hT1 _ h2
  obtain ⟨h5, h6⟩ := opair_inj.1 h3
  obtain ⟨rfl, rfl⟩ := opair_inj.1 h5
  obtain ⟨rfl, rfl⟩ := opair_inj.1 h6
  rcases h4 with ⟨i, -, j, -, i', -, j', -, hi, hj, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
    ⟨a, -, b, -, a', -, b', -, rfl, rfl, ha, hb⟩ | ⟨a, -, a', -, rfl, rfl, ha⟩ | ⟨h4, rfl⟩
  · rw [mem_Sat_cEq hs, mem_Sat_cEq hs', hi.app_eq hf hd hd' h1, hj.app_eq hf hd hd' h1]
  · rw [mem_Sat_cMem hs, mem_Sat_cMem hs', hi.app_eq hf hd hd' h1, hj.app_eq hf hd hd' h1]
  · rw [mem_Sat_cImp hs, mem_Sat_cImp hs',
      ih a mem_tc_opair_left k m f a' s s' ha hk hm hf hs hs' hd hd' h1,
      ih b mem_tc_opair_right k m f b' s s' hb hk hm hf hs hs' hd hd' h1]
  · rw [mem_Sat_cAll hs, mem_Sat_cAll hs']
    have hfs : IsFunc f k (succ m) := hf.isFn.isFunc fun i hi => mem_succ.2 (.inl (hf.app_mem hi))
    exact forall₂_congr fun x hx => ih a mem_tc_opair (succ k) (succ m) (snoc f m) a' _ _ ha
      (succ_mem_omega hk) (succ_mem_omega hm) (isFunc_snoc hfs (mem_succ.2 (.inr rfl)))
      (snoc_mem_FinSeq hs hx) (snoc_mem_FinSeq hs' hx) (by rw [dom_snoc hs hx, hd])
      (by rw [dom_snoc hs' hx, hd']) (app_snoc_comp hf hs hs' hx hd hd' h1)
  · exact iff_of_false (not_mem_Sat_of_not_isShape hc₁ h4) (not_mem_Sat_empty hs')

theorem RenStep.mono (h : RenStep T w) (hT : T ⊆ T') : RenStep T' w := by
  obtain ⟨f, hf, m, hm, c, hc, c', hc', h1, h2⟩ := h
  refine ⟨f, hf, m, hm, c, hc, c', hc', h1, ?_⟩
  rcases h2 with h2 | ⟨a, ha, b, hb, a', ha', b', hb', h3, h4, h5, h6⟩ |
    ⟨a, ha, a', ha', h3, h4, h5⟩ | h2
  exacts [.inl h2, .inr (.inl ⟨a, ha, b, hb, a', ha', b', hb', h3, h4, hT _ h5, hT _ h6⟩),
    .inr (.inr (.inl ⟨a, ha, a', ha', h3, h4, hT _ h5⟩)), .inr (.inr (.inr h2))]

/-- A function between natural numbers is hereditarily finite. -/
theorem IsFunc.mem_Vs_omega (hk : k ∈ (omega : V)) (hf : IsFunc f k M)
    (hM : M ⊆ Vs (omega : V)) : f ∈ Vs (omega : V) :=
  FinSeq_subset_Vs_omega (FinSeq_mono hM _ (mem_FinSeq_of_isFunc hk hf))

theorem omega_subset_Vs_omega : omega ⊆ Vs (omega : V) := fun _ => mem_Vs_omega_of_mem_omega

theorem singleton_mem_Vs_omega (hx : x ∈ Vs (omega : V)) : upair x x ∈ Vs (omega : V) :=
  upair_mem_Vs isLim_omega hx hx

/-- **Existence of the renaming.** -/
theorem exists_ren (hc : c ∈ Vs (omega : V)) (hk : k ∈ (omega : V)) (hm : m ∈ (omega : V))
    (hf : IsFunc f k m) : ∃ c', c' ∈ Vs (omega : V) ∧ Ren f m c c' := by
  suffices H : c ∈ Vs (omega : V) → ∀ k m f, k ∈ (omega : V) → m ∈ (omega : V) → IsFunc f k m →
    ∃ c', c' ∈ Vs (omega : V) ∧ Ren f m c c' from H hc k m f hk hm hf
  clear hc hk hm hf
  refine tc_induction (P := fun c => c ∈ Vs (omega : V) → ∀ k m f, k ∈ (omega : V) →
    m ∈ (omega : V) → IsFunc f k m → ∃ c', c' ∈ Vs (omega : V) ∧ Ren f m c c')
      (fun c ih hc k m f hk hm hf => ?_) c
  have hfH := hf.mem_Vs_omega hk fun z hz => omega_subset_Vs_omega _ (mem_omega_subset hm _ hz)
  have hmH := omega_subset_Vs_omega _ hm
  -- a derivation with a new last element
  have key : ∀ T c', T ∈ Vs (omega : V) → c' ∈ Vs (omega : V) → (∀ w, w ∈ T → RenStep T w) →
      RenStep T (opair (opair f m) (opair c c')) → Ren f m c c' := fun T c' hT hc' h1 h2 => by
    have h3 : T ⊆ T ∪ upair (opair (opair f m) (opair c c')) (opair (opair f m) (opair c c')) :=
      fun z hz => mem_union.2 (.inl hz)
    refine ⟨_, union_mem_Vs isLim_omega hT (singleton_mem_Vs_omega (opair_mem_Vs_omega
      (opair_mem_Vs_omega hfH hmH) (opair_mem_Vs_omega hc hc'))), fun w hw => ?_,
        mem_union.2 (.inr (by simp))⟩
    rcases mem_union.1 hw with hw | hw
    · exact (h1 w hw).mono h3
    · rw [mem_upair, or_self] at hw; exact hw ▸ h2.mono h3
  have hvar : ∀ i, i ∈ Vs (omega : V) → ∃ i', i' ∈ Vs (omega : V) ∧ RenVar f m i i' := fun i _ => by
    by_cases h : i ∈ dom f
    · exact ⟨app f i, omega_subset_Vs_omega _ (mem_omega_subset hm _ (hf.app_mem
        (hf.dom_eq ▸ h))), .inl ⟨h, rfl⟩⟩
    · exact ⟨m, hmH, .inr ⟨h, rfl⟩⟩
  have h0 : (∅ : V) ∈ Vs (omega : V) := omega_subset_Vs_omega _ empty_mem_omega
  by_cases hshape : IsShape c
  · rcases id hshape with ⟨i, hi, j, hj, rfl⟩ | ⟨i, hi, j, hj, rfl⟩ | ⟨a, ha, b, hb, rfl⟩ |
      ⟨a, ha, rfl⟩
    · obtain ⟨i', hi', h1⟩ := hvar i hi
      obtain ⟨j', hj', h2⟩ := hvar j hj
      have h3 := cEq_mem hi' hj'
      exact ⟨_, h3, key ∅ _ h0 h3 (fun w hw => (notMem_empty _ hw).elim) ⟨f, hfH, m, hmH, _, hc, _,
        h3, rfl, .inl ⟨i, hi, j, hj, i', hi', j', hj', h1, h2, .inl ⟨rfl, rfl⟩⟩⟩⟩
    · obtain ⟨i', hi', h1⟩ := hvar i hi
      obtain ⟨j', hj', h2⟩ := hvar j hj
      have h3 := cMem_mem hi' hj'
      exact ⟨_, h3, key ∅ _ h0 h3 (fun w hw => (notMem_empty _ hw).elim) ⟨f, hfH, m, hmH, _, hc, _,
        h3, rfl, .inl ⟨i, hi, j, hj, i', hi', j', hj', h1, h2, .inr ⟨rfl, rfl⟩⟩⟩⟩
    · obtain ⟨a', ha', T₁, hT₁, h1, h2⟩ := ih a mem_tc_opair_left ha k m f hk hm hf
      obtain ⟨b', hb', T₂, hT₂, h3, h4⟩ := ih b mem_tc_opair_right hb k m f hk hm hf
      have h5 := cImp_mem ha' hb'
      refine ⟨_, h5, key (T₁ ∪ T₂) _ (union_mem_Vs isLim_omega hT₁ hT₂) h5 (fun w hw => ?_) ⟨f, hfH,
        m, hmH, _, hc, _, h5, rfl, .inr (.inl ⟨a, ha, b, hb, a', ha', b', hb', rfl, rfl,
          mem_union.2 (.inl h2), mem_union.2 (.inr h4)⟩)⟩⟩
      exact (mem_union.1 hw).elim (fun h => (h1 w h).mono fun z hz => mem_union.2 (.inl hz))
        fun h => (h3 w h).mono fun z hz => mem_union.2 (.inr hz)
    · have hfs : IsFunc f k (succ m) := hf.isFn.isFunc fun i hi =>
        mem_succ.2 (.inl (hf.app_mem hi))
      obtain ⟨a', ha', T, hT, h1, h2⟩ := ih a mem_tc_opair ha (succ k) (succ m) (snoc f m)
        (succ_mem_omega hk) (succ_mem_omega hm) (isFunc_snoc hfs (mem_succ.2 (.inr rfl)))
      have h5 := cAll_mem ha'
      exact ⟨_, h5, key T _ hT h5 h1 ⟨f, hfH, m, hmH, _, hc, _, h5, rfl,
        .inr (.inr (.inl ⟨a, ha, a', ha', rfl, rfl, h2⟩))⟩⟩
  · exact ⟨∅, h0, key ∅ _ h0 h0 (fun w hw => (notMem_empty _ hw).elim) ⟨f, hfH, m, hmH, c, hc, ∅,
      h0, rfl, .inr (.inr (.inr ⟨hshape, rfl⟩))⟩⟩

/-! ### Sentences about definable elements -/

/-- The finite sequence `s` composed with the assignment `σ`. -/
noncomputable def assign (σ s : V) : V := lam (dom s) fun i => app σ (app s i)

@[defn] protected theorem DT.assign {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DT fun c => assign (f c) (g c) := by unfold assign; prove_def

section Assign

variable {X σ q : V}

theorem isFn_assign (σ s : V) : IsFn (assign σ s) (dom s) := isFn_lam _

theorem dom_assign (σ s : V) : dom (assign σ s) = dom s := (isFn_assign σ s).dom_eq

theorem app_assign (hi : i ∈ dom s) : app (assign σ s) i = app σ (app s i) := app_lam hi

theorem assign_mem (hσ : ∀ x, x ∈ X → app σ x ∈ M) (hs : s ∈ FinSeq X) :
    assign σ s ∈ FinSeq M := by
  obtain ⟨hd, hf⟩ := mem_FinSeq_dom hs
  exact mem_FinSeq_of_isFunc hd ((isFn_assign σ s).isFunc fun i hi => by
    rw [app_assign hi]; exact hσ _ (hf.app_mem hi))

theorem assign_snoc (hσ : ∀ x, x ∈ X → app σ x ∈ M) (hs : s ∈ FinSeq X) (hx : x ∈ X) :
    assign σ (snoc s x) = snoc (assign σ s) (app σ x) := by
  have h1 := mem_FinSeq_dom (snoc_mem_FinSeq (assign_mem hσ hs) (hσ x hx))
  have h2 : dom (snoc (assign σ s) (app σ x)) = succ (dom s) := by
    rw [dom_snoc (assign_mem hσ hs) (hσ x hx), dom_assign]
  have h3 := isFn_assign σ (snoc s x)
  rw [dom_snoc hs hx] at h3
  refine h3.ext (h2 ▸ h1.2.isFn) fun i hi => ?_
  rw [app_assign (by rwa [dom_snoc hs hx])]
  rcases mem_succ.1 hi with hi | rfl
  · rw [app_snoc hs hx hi, app_snoc (assign_mem hσ hs) (hσ x hx) (by rwa [dom_assign]),
      app_assign hi]
  · rw [app_snoc_dom hs hx, ← dom_assign σ s, app_snoc_dom (assign_mem hσ hs) (hσ x hx)]

/-- Two assignments are composed. -/
theorem assign_assign (hf : ∀ i, i ∈ dom s → app s i ∈ dom q) :
    assign σ (assign q s) = assign (assign σ q) s := by
  refine (dom_assign q s ▸ isFn_assign σ (assign q s)).ext (isFn_assign _ s) fun i hi => ?_
  rw [app_assign (by rwa [dom_assign]), app_assign hi, app_assign hi, app_assign (hf i hi)]

end Assign

/-- One step in the construction of `Snt K d C F y`: the code `y` says that the formula `c` defines
an element `x` from the variables with the numbers `f(0), f(1), …` and that `y'` holds with `x` as
the value of the variable `k`. -/
def SntStep (k c f y' y : V) : Prop := ∃ e, e ∈ Vs (omega : V) ∧
  Ren (snoc f (succ k)) (succ (succ k)) c e ∧
    y = cEx (cAnd (cAll (cIff e (cEq (succ k) k))) y')

@[defn] protected theorem DP.sntStep {f g h k l : (Fin n → V) → V} (hf : DT f) (hg : DT g)
    (hh : DT h) (hk : DT k) (hl : DT l) : DP fun c => SntStep (f c) (g c) (h c) (k c) (l c) := by
  unfold SntStep; prove_def

/-- The code `y` with `K` variables says that the formulas with the codes `C(i)` define elements
from the variables with the numbers `F(i)(0), F(i)(1), …`, and that the formula with the code `d`
holds of the sequence of these elements. The element for `C(i)` is the value of the variable `P(i)`,
where `P(i) = K + i`, and `Q(i)` is the part of the sentence that begins with this element. -/
def Snt (K d C F y : V) : Prop :=
  ∃ P, P ∈ Vs (omega : V) ∧ ∃ Q, Q ∈ Vs (omega : V) ∧ ∃ X, X ∈ Vs (omega : V) ∧
    IsFunc P (succ (dom C)) X ∧ IsFunc Q (succ (dom C)) X ∧ app P ∅ = K ∧ app Q ∅ = y ∧
    (∀ i, i ∈ dom C → app P (succ i) = succ (app P i) ∧
      SntStep (app P i) (app C i) (app F i) (app Q (succ i)) (app Q i)) ∧
    ∃ f, f ∈ Vs (omega : V) ∧ IsFunc f (dom C) (app P (dom C)) ∧
      (∀ i, i ∈ dom C → app f i = app P i) ∧ Ren f (app P (dom C)) d (app Q (dom C))

@[defn] protected theorem DP.snt {f g h k l : (Fin n → V) → V} (hf : DT f) (hg : DT g)
    (hh : DT h) (hk : DT k) (hl : DT l) : DP fun c => Snt (f c) (g c) (h c) (k c) (l c) := by
  unfold Snt; prove_def

theorem HP.sntStep {G : ∀ A : ZModel.{u}, (Fin n → A) → Prop} [IsCx G]
    {f g h k l : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : HT G f) (hg : HT G g) (hh : HT G h)
    (hk : HT G k) (hl : HT G l) :
    HP G fun A c => SntStep (f A c) (g A c) (h A c) (k A c) (l A c) :=
  HP.comp₅ (R := fun _ x y z w v => SntStep x y z w v) (by unfold SntStep; prove_hp) hf hg hh hk hl

macro_rules
  | `(tactic| hp_step) => `(tactic|
    (with_reducible refine HP.sntStep ?_ ?_ ?_ ?_ ?_) <;> (prove_ht; done))

theorem HP.snt {G : ∀ A : ZModel.{u}, (Fin n → A) → Prop} [IsCx G]
    {f g h k l : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : HT G f) (hg : HT G g) (hh : HT G h)
    (hk : HT G k) (hl : HT G l) :
    HP G fun A c => Snt (f A c) (g A c) (h A c) (k A c) (l A c) :=
  HP.comp₅ (R := fun _ x y z w v => Snt x y z w v) (by unfold Snt; prove_hp) hf hg hh hk hl

macro_rules
  | `(tactic| hp_step) => `(tactic|
    (with_reducible refine HP.snt ?_ ?_ ?_ ?_ ?_) <;> (prove_ht; done))

/-- The functions `C` and `F` give the codes and the variables of finitely many terms with
parameters from a sequence of length `K`. -/
def IsTup (C F K : V) : Prop := dom C ∈ (omega : V) ∧ ∃ X, X ∈ Vs (omega : V) ∧
  IsFunc C (dom C) X ∧ IsFunc F (dom C) X ∧
    ∀ i, i ∈ dom C → dom (app F i) ∈ (omega : V) ∧ IsFunc (app F i) (dom (app F i)) K

@[defn] protected theorem DP.isTup {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g)
    (hh : DT h) : DP fun c => IsTup (f c) (g c) (h c) := by unfold IsTup; prove_def

theorem HP.isTup {G : ∀ A : ZModel.{u}, (Fin n → A) → Prop} [IsCx G]
    {f g h : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : HT G f) (hg : HT G g) (hh : HT G h) :
    HP G fun A c => IsTup (f A c) (g A c) (h A c) :=
  HP.comp₃ (R := fun _ x y z => IsTup x y z) (by unfold IsTup; prove_hp) hf hg hh

macro_rules
  | `(tactic| hp_step) => `(tactic|
    (with_reducible refine HP.isTup ?_ ?_ ?_) <;> (prove_ht; done))

/-- **Semantics of the sentences about definable elements.** -/
theorem Snt.iff (h : Snt K d C F y) (hK : K ∈ (omega : V)) (hCF : IsTup C F K)
    (hs : s ∈ FinSeq M) (hd : dom s = K) : s ∈ Sat M y ↔ ∃ w, w ∈ FinSeq M ∧ dom w = dom C ∧
      (∀ i, i ∈ dom C → DefBy M (app C i) (assign s (app F i)) (app w i)) ∧ w ∈ Sat M d := by
  sorry

/-- **Existence of the sentences about definable elements.** -/
theorem exists_snt (hd : d ∈ Vs (omega : V)) (hK : K ∈ (omega : V)) (hCF : IsTup C F K) :
    ∃ y, y ∈ Vs (omega : V) ∧ Snt K d C F y := by
  sorry

end SetModel
