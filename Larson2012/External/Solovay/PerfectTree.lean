module

public import Larson2012.Basic.SetTheory.FinSeqRecursion
public import Larson2012.Basic.SetTheory.RealSegments
public import Larson2012.Basic.SetTheory.RegularityProperties
public import Larson2012.Basic.HomogeneousSets.Bridges
public import SetModel.Determinacy.RepresentedOrdinals
public import SetModel.Forcing.Prikry

/-!
# Perfect trees from splitting systems

Let `X` be a set with a preorder, and let every `z ∈ X` have a finite sequence `ν z`. Suppose that
every `z ∈ X` has, for every `k < ω`, two smaller elements with a property `D k` and with longer
incompatible sequences. Then there is a perfect tree such that every branch `y` of it is given by a
filter base of elements `z ∈ X` with `ν z ⊆ y` that has elements with the property `D k` for each
`k < ω` (`exists_perfTree`). It is the tree of the initial segments of the sequences `ν (F s)`, for
a map `F` on the finite sequences of `0` and `1`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

variable {V : Type u} [L.Structure V] [IsZFC V]

/-- **A perfect tree from a splitting system.** -/
theorem exists_perfTree {X z₀ : V} (h₀ : z₀ ∈ X) {Q D : V → V → Prop} {ν : V → V}
    (hQd : DP fun c : Fin 2 → V => Q (c 0) (c 1)) (hDd : DP fun c : Fin 2 → V => D (c 0) (c 1))
    (hνd : DT fun c : Fin 1 → V => ν (c 0)) (hQ : ∀ z, z ∈ X → Q z z)
    (hQt : ∀ x y z, Q x y → Q y z → Q x z) (hν : ∀ z, z ∈ X → ν z ∈ FinSeq (omega : V))
    (step : ∀ k, k ∈ (omega : V) → ∀ z, z ∈ X → ∃ z₁ z₂,
      (z₁ ∈ X ∧ Q z₁ z ∧ D k z₁ ∧ ν z ⊆ ν z₁ ∧ dom (ν z) ∈ dom (ν z₁)) ∧
      (z₂ ∈ X ∧ Q z₂ z ∧ D k z₂ ∧ ν z ⊆ ν z₂ ∧ dom (ν z) ∈ dom (ν z₂)) ∧
      ∃ m, m ∈ dom (ν z₁) ∧ m ∈ dom (ν z₂) ∧ app (ν z₁) m ≠ app (ν z₂) m) :
    ∃ T : V, IsPerfTree T ∧ ∀ y, y ∈ branches T → ∃ C : V, (∀ z, z ∈ C → z ∈ X ∧ ν z ⊆ y) ∧
      (∀ z z', z ∈ C → z' ∈ C → ∃ w, w ∈ C ∧ Q w z ∧ Q w z') ∧
      (∀ k, k ∈ (omega : V) → ∃ z, z ∈ C ∧ D k z) ∧
      ∀ n, n ∈ (omega : V) → ∃ z, z ∈ C ∧ n ⊆ dom (ν z) := by
  have hQd' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => Q (f c) (g c) :=
    fun hf hg => DP.comp₂ hQd hf hg
  have hDd' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => D (f c) (g c) :=
    fun hf hg => DP.comp₂ hDd hf hg
  have hνd' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => ν (f c) :=
    fun hf => hνd.subst (t := fun _ => _) fun _ => hf
  let S : V := succ (succ ∅)
  have h0S : (∅ : V) ∈ S := mem_succ.2 (.inl (mem_succ.2 (.inr rfl)))
  have h1S : succ (∅ : V) ∈ S := mem_succ.2 (.inr rfl)
  have hS : ∀ a, a ∈ S → a = ∅ ∨ a = succ ∅ := fun a ha => (mem_succ.1 ha).imp_left fun h =>
    (mem_succ.1 h).resolve_left (notMem_empty a)
  -- the step function
  let R : V → V → V → Prop := fun k z w => w ∈ X ∧ Q w z ∧ D k w ∧ ν z ⊆ ν w ∧ dom (ν z) ∈ dom (ν w)
  have hR : ∀ {n : ℕ} {f g h : (Fin n → V) → V}, DT f → DT g → DT h →
      DP fun c => R (f c) (g c) (h c) := fun hf hg hh => by prove_def
  obtain ⟨B, -, hB⟩ := exists_fn (R := fun w r =>
      R (pfst w) (psnd w) (app r ∅) ∧ R (pfst w) (psnd w) (app r (succ ∅)) ∧
      ∃ m, m ∈ dom (ν (app r ∅)) ∧ m ∈ dom (ν (app r (succ ∅))) ∧
        app (ν (app r ∅)) m ≠ app (ν (app r (succ ∅))) m) (prod omega X) fun w hw => by
    obtain ⟨k, z, hk, hz, rfl⟩ := mem_prod.1 hw
    obtain ⟨z₁, z₂, h1, h2, h3⟩ := step k hk z hz
    obtain ⟨r, -, hr⟩ := exists_fn (R := fun i w => (i = ∅ → w = z₁) ∧ (i ≠ ∅ → w = z₂)) S
      fun i _ => by
        by_cases hi : i = ∅
        · exact ⟨z₁, fun _ => rfl, fun h => (h hi).elim⟩
        · exact ⟨z₂, fun h => (hi h).elim, fun _ => rfl⟩
    refine ⟨r, ?_⟩
    rw [(hr _ h0S).1 rfl, (hr _ h1S).2 (succ_ne_empty _), pfst_opair, psnd_opair]
    exact ⟨h1, h2, h3⟩
  -- the map on the finite sequences of `0` and `1`
  obtain ⟨F, -, hF0, hFs⟩ := exists_finSeq_rec (H := fun k a z => app (app B (opair k z)) a)
    (by prove_def) S z₀
  have hstep : ∀ s, s ∈ FinSeq S → app F s ∈ X →
      (∀ a, a ∈ S → R (dom s) (app F s) (app F (snoc s a))) ∧
      ∃ m, m ∈ dom (ν (app F (snoc s ∅))) ∧ m ∈ dom (ν (app F (snoc s (succ ∅)))) ∧
        app (ν (app F (snoc s ∅))) m ≠ app (ν (app F (snoc s (succ ∅)))) m := fun s hs hX => by
    have h1 := hB _ (opair_mem_prod.2 ⟨(mem_FinSeq_dom hs).1, hX⟩)
    rw [pfst_opair, psnd_opair] at h1
    rw [hFs s hs _ h0S, hFs s hs _ h1S]
    refine ⟨fun a ha => ?_, h1.2.2⟩
    rw [hFs s hs a ha]
    rcases hS a ha with rfl | rfl
    exacts [h1.1, h1.2.1]
  have hFX : ∀ s, s ∈ FinSeq S → app F s ∈ X := fun s hs =>
    (FinSeq_induction (Q := fun s => s ∈ FinSeq S ∧ app F s ∈ X)
      ⟨empty_mem_FinSeq S, by rwa [hF0]⟩
      (fun s a ha ih => ⟨snoc_mem_FinSeq ih.1 ha, ((hstep s ih.1 ih.2).1 a ha).1⟩) hs).2
  have hFR : ∀ s, s ∈ FinSeq S → ∀ a, a ∈ S → R (dom s) (app F s) (app F (snoc s a)) :=
    fun s hs => (hstep s hs (hFX s hs)).1
  have hνF : ∀ s, s ∈ FinSeq S → ν (app F s) ∈ FinSeq omega := fun s hs => hν _ (hFX s hs)
  have empty_sub : ∀ {x : V}, ∅ ⊆ x := fun z hz => (notMem_empty z hz).elim
  have hdO : ∀ {s M : V}, s ∈ FinSeq M → IsOrd (dom s) := fun hs =>
    isOrd_of_mem_omega (mem_FinSeq_dom hs).1
  -- the map is monotone
  have hmono : ∀ t, t ∈ FinSeq S → ∀ k, k ∈ omega →
      Q (app F t) (app F (rst t k)) ∧ ν (app F (rst t k)) ⊆ ν (app F t) := fun t ht =>
    (FinSeq_induction (Q := fun t => t ∈ FinSeq S ∧ ∀ k, k ∈ omega →
      Q (app F t) (app F (rst t k)) ∧ ν (app F (rst t k)) ⊆ ν (app F t))
      ⟨empty_mem_FinSeq S, fun k _ => by
        rw [rst_eq_self_of_subset (empty_mem_FinSeq S) (by rw [dom_empty]; exact empty_sub)]
        exact ⟨hQ _ (hFX _ (empty_mem_FinSeq S)), Subset.refl _⟩⟩
      (fun s a ha ih => ⟨snoc_mem_FinSeq ih.1 ha, fun k hk => by
        have h1 := snoc_mem_FinSeq ih.1 ha
        rcases (hdO ih.1).mem_or_subset (isOrd_of_mem_omega hk) with h | h
        · rw [rst_eq_self_of_subset h1 (by
            rw [dom_snoc ih.1 ha]
            exact fun z hz => (mem_succ.1 hz).elim ((isOrd_of_mem_omega hk).1 _ h z) (· ▸ h))]
          exact ⟨hQ _ (hFX _ h1), Subset.refl _⟩
        · rw [rst_snoc_of_subset ih.1 ha h]
          have h2 := hFR s ih.1 a ha
          exact ⟨hQt _ _ _ h2.2.1 (ih.2 k hk).1, Subset.trans (ih.2 k hk).2 h2.2.2.2.1⟩⟩) ht).2
  have hdom : ∀ s, s ∈ FinSeq S → dom s ⊆ dom (ν (app F s)) := fun s hs =>
    (FinSeq_induction (Q := fun s => s ∈ FinSeq S ∧ dom s ⊆ dom (ν (app F s)))
      ⟨empty_mem_FinSeq S, by rw [dom_empty]; exact empty_sub⟩
      (fun s a ha ih => ⟨snoc_mem_FinSeq ih.1 ha, by
        have h1 := (hFR s ih.1 a ha).2.2.2.2
        have h2 := hdO (hνF _ (snoc_mem_FinSeq ih.1 ha))
        rw [dom_snoc ih.1 ha]
        refine fun z hz => (mem_succ.1 hz).elim (fun h => h2.1 _ h1 z (ih.2 z h)) fun h => ?_
        exact h ▸ (hdO ih.1).mem_of_subset_of_mem h2 ih.2 h1⟩) hs).2
  -- different sequences of the same length give incompatible sequences
  have huniq : ∀ y, y ∈ Rl V → ∀ n, n ∈ omega → ∀ s t, s ∈ FinSeq S → t ∈ FinSeq S → dom s = n →
      dom t = n → ν (app F s) ⊆ y → ν (app F t) ⊆ y → s = t := fun y hy n hn => by
    refine omega_induction (P := fun n => ∀ s t, s ∈ FinSeq S → t ∈ FinSeq S → dom s = n →
      dom t = n → ν (app F s) ⊆ y → ν (app F t) ⊆ y → s = t) (by prove_def)
      (fun s t hs ht h1 h2 _ _ => ?_) (fun n hn ih s t hs ht h1 h2 h3 h4 => ?_) hn
    · rw [← rst_dom_self hs, ← rst_dom_self ht, h1, h2, rst_empty, rst_empty]
    · have hns : n ∈ dom s := by rw [h1]; exact mem_succ.2 (.inr rfl)
      have hnt : n ∈ dom t := by rw [h2]; exact mem_succ.2 (.inr rfl)
      have h5 : rst s n = rst t n := by
        refine ih _ _ (rst_mem_FinSeq_of_mem_omega hs hn) (rst_mem_FinSeq_of_mem_omega ht hn) ?_ ?_
          (Subset.trans (hmono s hs n hn).2 h3) (Subset.trans (hmono t ht n hn).2 h4)
        · exact ((mem_FinSeq_dom hs).2.rst ((hdO hs).1 _ hns)).dom_eq
        · exact ((mem_FinSeq_dom ht).2.rst ((hdO ht).1 _ hnt)).dom_eq
      have h6 : snoc (rst s n) (app s n) = s := by
        rw [snoc_rst_of_mem hs hns, ← h1]; exact rst_dom_self hs
      have h7 : snoc (rst s n) (app t n) = t := by
        rw [h5, snoc_rst_of_mem ht hnt, ← h2]; exact rst_dom_self ht
      have h8 := rst_mem_FinSeq_of_mem_omega hs hn
      obtain ⟨m, hm, hm', h9⟩ := (hstep _ h8 (hFX _ h8)).2
      have key : ∀ a b, snoc (rst s n) a ∈ FinSeq S → snoc (rst s n) b ∈ FinSeq S →
        ν (app F (snoc (rst s n) a)) ⊆ y → ν (app F (snoc (rst s n) b)) ⊆ y →
        m ∈ dom (ν (app F (snoc (rst s n) a))) → m ∈ dom (ν (app F (snoc (rst s n) b))) →
        app (ν (app F (snoc (rst s n) a))) m = app (ν (app F (snoc (rst s n) b))) m :=
        fun a b ha hb h1 h2 h3 h4 => (app_eq_of_subset hy (hνF _ ha) h1 h3).trans
          (app_eq_of_subset hy (hνF _ hb) h2 h4).symm
      have ha := hS _ ((mem_FinSeq_dom hs).2.app_mem hns)
      have hb := hS _ ((mem_FinSeq_dom ht).2.app_mem hnt)
      rw [← h6] at hs h3
      rw [← h7] at ht h4
      rcases ha with ha | ha <;> rcases hb with hb | hb
      · rw [← h6, ← h7, ha, hb]
      · rw [ha] at hs h3; rw [hb] at ht h4
        exact (h9 (key _ _ hs ht h3 h4 hm hm')).elim
      · rw [ha] at hs h3; rw [hb] at ht h4
        exact (h9 (key _ _ ht hs h4 h3 hm hm')).elim
      · rw [← h6, ← h7, ha, hb]
  have huniq' : ∀ y, y ∈ Rl V → ∀ s t, s ∈ FinSeq S → t ∈ FinSeq S → dom s ⊆ dom t →
      ν (app F s) ⊆ y → ν (app F t) ⊆ y → rst t (dom s) = s := fun y hy s t hs ht h h1 h2 => by
    have h3 := (mem_FinSeq_dom hs).1
    exact huniq y hy _ h3 _ _ (rst_mem_FinSeq_of_mem_omega ht h3) hs
      ((mem_FinSeq_dom ht).2.rst h).dom_eq rfl (Subset.trans (hmono t ht _ h3).2 h2) h1
  let T : V := sep (FinSeq omega) fun t => ∃ s, s ∈ FinSeq S ∧ t ⊆ ν (app F s)
  have hT : ∀ t, t ∈ T ↔ t ∈ FinSeq omega ∧ ∃ s, s ∈ FinSeq S ∧ t ⊆ ν (app F s) :=
    fun t => mem_sep
  -- every node can be extended
  have hext : ∀ n, n ∈ omega → ∀ t, t ∈ FinSeq S → ∃ t', t' ∈ FinSeq S ∧ n ⊆ dom t' ∧
      ν (app F t) ⊆ ν (app F t') := fun n hn t ht => by
    refine omega_induction (P := fun n => ∃ t', t' ∈ FinSeq S ∧ n ⊆ dom t' ∧
      ν (app F t) ⊆ ν (app F t')) (by prove_def) ⟨t, ht, empty_sub, Subset.refl _⟩
      (fun n hn' ⟨t', h1, h2, h3⟩ => ⟨snoc t' ∅, snoc_mem_FinSeq h1 h0S, ?_,
        Subset.trans h3 (hFR t' h1 _ h0S).2.2.2.1⟩) hn
    rw [dom_snoc h1 h0S]
    refine fun z hz => mem_succ.2 ((mem_succ.1 hz).elim (fun h => .inl (h2 z h)) fun h => ?_)
    exact h ▸ ((isOrd_of_mem_omega hn').subset_iff (hdO h1)).1 h2
  refine ⟨T, ⟨fun t ht => ((hT t).1 ht).1, ⟨∅, (hT ∅).2 ⟨empty_mem_FinSeq _, ∅, empty_mem_FinSeq _,
    empty_sub⟩⟩, fun t m ht hm => ?_, fun t ht => ?_⟩, fun y hy => ?_⟩
  · obtain ⟨ht, s, hs, h1⟩ := (hT t).1 ht
    exact (hT _).2 ⟨rst_mem_FinSeq_of_mem_omega ht hm, s, hs, Subset.trans rst_subset h1⟩
  · obtain ⟨ht, s, hs, h1⟩ := (hT t).1 ht
    have h2 : ∀ a, a ∈ S → ν (app F (snoc s a)) ∈ T ∧ t ⊆ ν (app F (snoc s a)) := fun a ha =>
      ⟨(hT _).2 ⟨hνF _ (snoc_mem_FinSeq hs ha), _, snoc_mem_FinSeq hs ha, Subset.refl _⟩,
        Subset.trans h1 (hFR s hs a ha).2.2.2.1⟩
    exact ⟨_, _, (h2 _ h0S).1, (h2 _ h1S).1, (h2 _ h0S).2, (h2 _ h1S).2,
      (hstep s hs (hFX s hs)).2⟩
  obtain ⟨hy, hyT⟩ := (mem_sep).1 hy
  -- every branch has a node of every length
  have hlev : ∀ n, n ∈ omega → ∃ s, s ∈ FinSeq S ∧ dom s = n ∧ ν (app F s) ⊆ y := fun n hn => by
    refine omega_induction (P := fun n => ∃ s, s ∈ FinSeq S ∧ dom s = n ∧ ν (app F s) ⊆ y)
      (by prove_def) ⟨∅, empty_mem_FinSeq _, dom_empty, ?_⟩ (fun n hn ⟨s, hs, h1, h2⟩ => ?_) hn
    · have h1 := hνF _ (empty_mem_FinSeq S)
      obtain ⟨h2, t, ht, h3⟩ := (hT _).1 (hyT _ (mem_FinSeq_dom h1).1)
      obtain ⟨x, hx, h4⟩ := exists_real_of_finSeq (hνF _ ht)
      have h5 : ν (app F t) ⊆ x := by rw [← h4]; exact rst_subset
      have h6 := (hmono t ht _ empty_mem_omega).2
      rw [rst_empty] at h6
      refine Subset.trans (subset_of_dom_subset h1 h2 (mem_Rl.1 hx) (Subset.trans h6 h5)
        (Subset.trans h3 h5) ?_) rst_subset
      rw [((mem_Rl.1 hy).rst (mem_omega_subset (mem_FinSeq_dom h1).1)).dom_eq]
      exact Subset.refl _
    · have hdω : ∀ a, a ∈ S → dom (ν (app F (snoc s a))) ∈ omega := fun a ha =>
        (mem_FinSeq_dom (hνF _ (snoc_mem_FinSeq hs ha))).1
      obtain ⟨m, hm, h3⟩ : ∃ m, m ∈ omega ∧ ∀ a, a ∈ S → dom (ν (app F (snoc s a))) ⊆ m := by
        refine ⟨_, isOrd_omega.union_mem (hdω _ h0S) (hdω _ h1S), fun a ha z hz => mem_union.2 ?_⟩
        rcases hS a ha with rfl | rfl
        exacts [.inl hz, .inr hz]
      obtain ⟨h4, t, ht, h5⟩ := (hT _).1 (hyT m hm)
      obtain ⟨t', ht', h6, h7⟩ := hext _ (succ_mem_omega hn) t ht
      obtain ⟨x, hx, h8⟩ := exists_real_of_finSeq (hνF _ ht')
      have h9 : ν (app F t') ⊆ x := by rw [← h8]; exact rst_subset
      have h10 : rst y m ⊆ x := Subset.trans h5 (Subset.trans h7 h9)
      have h11 : dom (rst y m) = m := ((mem_Rl.1 hy).rst (mem_omega_subset hm)).dom_eq
      have h12 : ∀ u, u ∈ FinSeq omega → dom u ⊆ m → (u ⊆ y ↔ u ⊆ x) := fun u hu hum =>
        ⟨fun h => Subset.trans
            (subset_of_dom_subset hu h4 (mem_Rl.1 hy) h rst_subset (h11.symm ▸ hum)) h10,
          fun h => Subset.trans
            (subset_of_dom_subset hu h4 (mem_Rl.1 hx) h h10 (h11.symm ▸ hum)) rst_subset⟩
      have h13 := hFR s hs _ h0S
      have hnt : n ∈ dom t' := h6 _ (mem_succ.2 (.inr rfl))
      have h14 : rst t' n = s := by
        rw [← h1]
        refine huniq' x hx s t' hs ht' (h1 ▸ (hdO ht').1 _ hnt) ?_ h9
        exact (h12 _ (hνF s hs) (Subset.trans ((hdO (hνF _ (snoc_mem_FinSeq hs h0S))).1 _
          h13.2.2.2.2) (h3 _ h0S))).1 h2
      have h15 := (mem_FinSeq_dom ht').2.app_mem hnt
      refine ⟨snoc s (app t' n), snoc_mem_FinSeq hs h15, by rw [dom_snoc hs h15, h1],
        (h12 _ (hνF _ (snoc_mem_FinSeq hs h15)) (h3 _ h15)).2 (Subset.trans ?_ h9)⟩
      rw [← h14, snoc_rst_of_mem ht' hnt]
      exact (hmono t' ht' _ (succ_mem_omega hn)).2
  let C : V := sep X fun z => ν z ⊆ y ∧ ∃ s, s ∈ FinSeq S ∧ z = app F s
  have hC : ∀ z, z ∈ C ↔ z ∈ X ∧ ν z ⊆ y ∧ ∃ s, s ∈ FinSeq S ∧ z = app F s := fun z => mem_sep
  have hC' : ∀ s, s ∈ FinSeq S → ν (app F s) ⊆ y → app F s ∈ C := fun s hs h =>
    (hC _).2 ⟨hFX s hs, h, s, hs, rfl⟩
  refine ⟨C, fun z hz => ⟨((hC z).1 hz).1, ((hC z).1 hz).2.1⟩, fun z z' hz hz' => ?_,
    fun k hk => ?_, fun n hn => ?_⟩
  · obtain ⟨-, h1, s, hs, rfl⟩ := (hC z).1 hz
    obtain ⟨-, h2, t, ht, rfl⟩ := (hC z').1 hz'
    have hdω := isOrd_omega.union_mem (mem_FinSeq_dom hs).1 (mem_FinSeq_dom ht).1
    obtain ⟨r, hr, h3, h4⟩ := hlev _ hdω
    have key : ∀ s, s ∈ FinSeq S → dom s ⊆ dom r → ν (app F s) ⊆ y → Q (app F r) (app F s) :=
      fun s hs h h1 => by
        have h5 := (hmono r hr _ (mem_FinSeq_dom hs).1).1
        rwa [huniq' y hy s r hs hr h h1 h4] at h5
    exact ⟨_, hC' r hr h4, key s hs (fun z hz => h3 ▸ mem_union.2 (.inl hz)) h1,
      key t ht (fun z hz => h3 ▸ mem_union.2 (.inr hz)) h2⟩
  · obtain ⟨s, hs, h1, h2⟩ := hlev _ (succ_mem_omega hk)
    have hks : k ∈ dom s := by rw [h1]; exact mem_succ.2 (.inr rfl)
    have h3 := (hFR _ (rst_mem_FinSeq_of_mem_omega hs hk) _
      ((mem_FinSeq_dom hs).2.app_mem hks)).2.2.1
    rw [snoc_rst_of_mem hs hks, ← h1, rst_dom_self hs,
      ((mem_FinSeq_dom hs).2.rst ((hdO hs).1 _ hks)).dom_eq] at h3
    exact ⟨_, hC' s hs h2, h3⟩
  · obtain ⟨s, hs, h1, h2⟩ := hlev n hn
    exact ⟨_, hC' s hs h2, h1 ▸ hdom s hs⟩

end Larson2012
