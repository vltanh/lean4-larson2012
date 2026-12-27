module

public import Larson2012.External.Solovay.BinaryTrees
import Larson2012.External.Solovay.LevelMeasure
public import SetModel.Determinacy.RepresentedOrdinals

/-!
# Trees whose complement has a small measure

* `exists_best`: in a set of trees some tree has nearly the greatest measure.
* `exists_stab`: the measure of a tree is nearly attained on a finite level.
* `exists_inter`: the intersection of a sequence of trees with small complements.
* `exists_branch_of_levels`: König's lemma.
* `exists_avoid`: the measure of `2^ω` is not at most `1/2`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

universe u

namespace Larson2012

variable {V : Type u} [L.Structure V] [IsZF V]

/-- The tree `S` of `𝓕` has the measure at least `q / |a|` on each level, and no tree in `𝓕` has the
measure at least `(q + 1) / |a|` on each level. -/
def Best (𝓕 a S q : V) : Prop := S ∈ 𝓕 ∧ q ∈ (omega : V) ∧
  (∀ n, n ∈ (omega : V) → prod q (pw n) ≼ᶜ prod (lev S n) a) ∧
  ∀ S', S' ∈ 𝓕 → ∃ n, n ∈ (omega : V) ∧ ¬ prod (succ q) (pw n) ≼ᶜ prod (lev S' n) a

@[defn] protected theorem DP.best {n : ℕ} {f g h k : (Fin n → V) → V} (hf : DT f) (hg : DT g)
    (hh : DT h) (hk : DT k) : DP fun c => Best (f c) (g c) (h c) (k c) := by
  unfold Larson2012.Best; prove_def

/-- **Trees of nearly the greatest measure.** -/
theorem exists_best {𝓕 a x S₀ : V} (ha : IsFin a) (hx : x ∈ a) (hS₀ : S₀ ∈ 𝓕) :
    ∃ S q, Best 𝓕 a S q := by
  obtain ⟨K, _, _, _, c, hc⟩ := exists_isCount V
  have ha' := hc.pos ha hx
  by_contra hcon
  have h1 : ∀ q, q ∈ (omega : V) → ∃ S, S ∈ 𝓕 ∧ ∀ n, n ∈ (omega : V) →
      prod q (pw n) ≼ᶜ prod (lev S n) a := fun q hq => by
    refine omega_induction (P := fun q => ∃ S, S ∈ 𝓕 ∧ ∀ n, n ∈ (omega : V) →
      prod q (pw n) ≼ᶜ prod (lev S n) a) (by prove_def) ⟨S₀, hS₀, fun n hn => ?_⟩
      (fun q hq ⟨S, hS, h1⟩ => ?_) hq
    · rw [mul_leC_iff hc empty_mem_omega ha ha' hn, hc.empty, zero_div]; exact mu_nonneg hc hn
    · by_contra h2
      refine hcon ⟨S, q, hS, hq, h1, fun S' hS' => ?_⟩
      by_contra h3
      push Not at h3
      exact h2 ⟨S', hS', h3⟩
  obtain ⟨m, hm, h2⟩ := exists_equ ha
  obtain ⟨S, -, h3⟩ := h1 _ (succ_mem_omega hm)
  have h4 := ((mul_leC_iff hc (succ_mem_omega hm) ha ha' empty_mem_omega).1
    (h3 ∅ empty_mem_omega)).trans (mu_le_one hc empty_mem_omega)
  rw [div_le_one₀ ha', count_succ hc hm, hc.equ ha (isFin_of_mem_omega hm) h2] at h4
  linarith

/-- **The measure of a tree is nearly attained** on a finite level `m`: for each `n ≥ m` the
sequences of length `n` that leave `T` above the level `m` have a measure of at most `1 / |a|`. -/
def Stab (T a m : V) : Prop := ∀ n, n ∈ (omega : V) → m ⊆ n →
  prod (sep (pw n) fun s => rst s m ∈ T ∧ s ∉ T) a ≼ᶜ pw n

@[defn] protected theorem DP.stab {n : ℕ} {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g)
    (hh : DT h) : DP fun c => Stab (f c) (g c) (h c) := by unfold Larson2012.Stab; prove_def

theorem exists_stab {T a x : V} (hT : IsTr T) (ha : IsFin a) (hx : x ∈ a) :
    ∃ m, m ∈ (omega : V) ∧ Stab T a m := by
  obtain ⟨K, _, _, _, c, hc⟩ := exists_isCount V
  have ha' := hc.pos ha hx
  obtain ⟨S, q, hS, hq, h1, h2⟩ := exists_best (𝓕 := upair T T) ha hx (S₀ := T) (by simp)
  rw [mem_upair, or_self] at hS
  subst hS
  obtain ⟨m, hm, h3⟩ := h2 S (by simp)
  refine ⟨m, hm, fun n hn hmn => ?_⟩
  have h4 := (mul_leC_iff hc hq ha ha' hn).1 (h1 n hn)
  rw [mul_leC_iff hc (succ_mem_omega hq) ha ha' hm, count_succ hc hq, not_le, add_div] at h3
  refine (small_iff hc ha ha' hn fun z hz => ((mem_sep).1 hz).1).2 ?_
  have h5 : lev S n ⊆ lift (lev S m) m n := fun t ht => by
    obtain ⟨h5, h6⟩ := mem_lev.1 ht
    exact mem_lift.2 ⟨h6, mem_lev.2 ⟨hT.2 t h5 m hm, rst_mem_pw h6 hmn⟩⟩
  have h6 := hc.add_sdiff ((isFin_pw hn).subset (lift_subset (s := lev S m) (n := m))) h5
  have h7 := hc.lift (lev_subset (T := S)) hmn hm hn
  rw [show sep (pw n) (fun s => rst s m ∈ S ∧ s ∉ S) = lift (lev S m) m n \ lev S n from
    SetModel.ext fun z => ?_]
  · rw [← h6, add_div] at h7
    change mu c S n + _ = mu c S m at h7
    linarith
  · rw [mem_sep, mem_sdiff, mem_lift, mem_lev, mem_lev]
    constructor
    · rintro ⟨h8, h9, h10⟩; exact ⟨⟨h8, h9, rst_mem_pw h8 hmn⟩, fun h => h10 h.1⟩
    · rintro ⟨⟨h8, h9, -⟩, h10⟩; exact ⟨h8, h9, fun h => h10 ⟨h, h8⟩⟩

theorem Stab.mono {T a m m' : V} (hT : IsTr T) (h : Stab T a m) (hm : m ∈ (omega : V))
    (hmm : m ⊆ m') : Stab T a m' := fun n hn hn' => by
  refine LeC.trans (leC_of_subset fun z hz => ?_) (h n hn (Subset.trans hmm hn'))
  obtain ⟨s, x, hs, hx, rfl⟩ := mem_prod.1 hz
  obtain ⟨h1, h2, h3⟩ := (mem_sep).1 hs
  refine opair_mem_prod.2 ⟨(mem_sep).2 ⟨h1, ?_, h3⟩, hx⟩
  have h4 := hT.2 _ h2 m hm
  rwa [rst_rst hmm] at h4

/-- The intersection of two trees with small complements has a small complement. -/
theorem Full.inter {T T' a x : V} (ha : IsFin a) (hx : x ∈ a)
    (h : Full T (prod a (succ (succ ∅)))) (h' : Full T' (prod a (succ (succ ∅)))) :
    Full (T ∩ T') a := fun n hn => by
  obtain ⟨K, _, _, _, c, hc⟩ := exists_isCount V
  have ha' := hc.pos ha hx
  have h2 : IsFin (succ (succ (∅ : V))) :=
    isFin_of_mem_omega (succ_mem_omega (succ_mem_omega empty_mem_omega))
  have h3 : c (prod a (succ (succ ∅))) = c a * 2 := by rw [hc.prod ha h2, hc.two]
  have h4 : 0 < c (prod a (succ (succ ∅))) := by rw [h3]; positivity
  have h5 := (small_iff hc (ha.prod h2) h4 hn fun z hz => (mem_sdiff.1 hz).1).1 (h n hn)
  have h6 := (small_iff hc (ha.prod h2) h4 hn fun z hz => (mem_sdiff.1 hz).1).1 (h' n hn)
  refine (small_iff hc ha ha' hn fun z hz => (mem_sdiff.1 hz).1).2 ?_
  have h7 : ∀ {T : V}, IsFin (pw n \ T) := (isFin_pw hn).subset fun z hz => (mem_sdiff.1 hz).1
  rw [show pw n \ (T ∩ T') = (pw n \ T) ∪ (pw n \ T') from SetModel.ext fun z => by
    simp only [mem_sdiff, mem_inter, mem_union]; tauto]
  have h8 := div_le_div_of_nonneg_right (hc.union_le (h7 (T := T)) (h7 (T := T')))
    (hc.pw_pos hn).le
  rw [add_div] at h8
  rw [h3] at h5 h6
  have h9 : 1 / c a = 1 / (c a * 2) + 1 / (c a * 2) := by
    have := ha'.ne'
    field_simp; norm_num
  linarith

/-- **Small sequences of trees.** The intersection of the trees `R_i`, `i < ω`, contains a tree with
a small complement, in the sense that its branches are branches of all `R_i`. -/
theorem exists_inter {R k : V} (hk : k ∈ (omega : V)) (hR : ∀ i, i ∈ (omega : V) →
    IsTr (app R i) ∧ Full (app R i) (prod (pw (succ i)) (pw k))) :
    ∃ T, IsTr T ∧ Full T (pw k) ∧ ∀ x, IsFunc x omega (succ (succ ∅)) →
      (∀ n, n ∈ (omega : V) → rst x n ∈ T) →
        ∀ i, i ∈ (omega : V) → ∀ n, n ∈ (omega : V) → rst x n ∈ app R i := by
  let T : V := sep (FinSeq (succ (succ ∅))) fun s => ∀ i, i ∈ (omega : V) → i ⊆ dom s → s ∈ app R i
  have hT : ∀ s, s ∈ T ↔ s ∈ FinSeq (succ (succ ∅)) ∧ ∀ i, i ∈ (omega : V) → i ⊆ dom s →
      s ∈ app R i := fun s => mem_sep
  refine ⟨T, ⟨fun s hs => ((hT s).1 hs).1, fun s hs m hm => ?_⟩, fun N hN => ?_,
    fun x hx h i hi n hn => ?_⟩
  · obtain ⟨h1, h2⟩ := (hT s).1 hs
    refine (hT _).2 ⟨rst_mem_FinSeq_of_mem_omega h1 hm, fun i hi h3 => (hR i hi).1.2 s (h2 i hi
      (Subset.trans h3 ?_)) m hm⟩
    intro z hz
    obtain ⟨y, hy⟩ := mem_dom.1 hz
    exact mem_dom.2 ⟨y, (mem_rst_iff.1 hy).1⟩
  · obtain ⟨K, _, _, _, c, hc⟩ := exists_isCount V
    let X : V := lam (succ N) fun i => pw N \ app R i
    have hX : ∀ i, i ∈ succ N → app X i = pw N \ app R i := fun i hi => app_lam hi
    have hω : ∀ {i}, i ∈ succ N → i ∈ (omega : V) := fun hi =>
      (isOrd_omega.1 _ (succ_mem_omega hN)) _ hi
    have hsub : ∀ {Y : V}, pw N \ Y ⊆ pw N := fun z hz => (mem_sdiff.1 hz).1
    have h1 := union_small hc (isFin_pw hk) (hc.pw_pos hk) (succ_mem_omega hN) hN (X := X)
      fun i hi => by rw [hX i hi]; exact ⟨hsub, (hR i (hω hi)).2 N hN⟩
    refine (small_iff hc (isFin_pw hk) (hc.pw_pos hk) hN hsub).2 (le_trans ?_ h1)
    have h2 : bigU (succ N) (app X) ⊆ pw N := fun z hz => by
      rw [mem_bigU] at hz
      obtain ⟨i, hi, hz⟩ := hz
      rw [hX i hi] at hz; exact hsub z hz
    refine div_le_div_of_nonneg_right (hc.mono ((isFin_pw hN).subset h2) fun s hs => ?_)
      (hc.pw_pos hN).le
    obtain ⟨h3, h4⟩ := mem_sdiff.1 hs
    have h5 := (mem_pw.1 h3).dom_eq
    by_contra h6
    refine h4 ((hT s).2 ⟨mem_FinSeq.2 ⟨N, hN, mem_pw.1 h3⟩, fun i hi h7 => ?_⟩)
    by_contra h8
    have h9 : i ∈ succ N := by
      rw [h5] at h7
      exact mem_succ.2 (((isOrd_of_mem_omega hi).subset_iff (isOrd_of_mem_omega hN)).1 h7)
    exact h6 (by rw [mem_bigU]; exact ⟨i, h9, by rw [hX i h9]; exact mem_sdiff.2 ⟨h3, h8⟩⟩)
  · have hm := isOrd_omega.union_mem hi hn
    have h1 := ((hT _).1 (h _ hm)).2 i hi (by
      rw [(hx.rst (mem_omega_subset hm)).dom_eq]; exact fun z hz => mem_union.2 (.inl hz))
    have h2 := (hR i hi).1.2 _ h1 n hn
    rwa [rst_rst fun z hz => mem_union.2 (.inr hz)] at h2

/-- An increasing function that bounds a given function on `ω`. -/
theorem exists_mono_bound {g : V} (hg : ∀ i, i ∈ (omega : V) → app g i ∈ (omega : V)) :
    ∃ h, IsFunc h omega omega ∧ ∀ i, i ∈ (omega : V) →
      app g i ⊆ app h i ∧ i ⊆ app h i ∧ app h i ⊆ app h (succ i) := by
  let F : V → V := natRec (app g ∅) fun i y => (y ∪ app g (succ i)) ∪ succ i
  have hF : DT fun c : Fin 1 → V => F (c 0) := by prove_def
  have h0 : F ∅ = app g ∅ := natRec_empty (by prove_def)
  have hs : ∀ i, i ∈ (omega : V) → F (succ i) = (F i ∪ app g (succ i)) ∪ succ i :=
    fun i hi => natRec_succ (by prove_def) hi
  have hω : ∀ i, i ∈ (omega : V) → F i ∈ (omega : V) := fun i hi =>
    omega_induction (P := fun i => F i ∈ (omega : V)) (.mem hF (.const _))
      (by rw [h0]; exact hg _ empty_mem_omega) (fun i hi ih => by
        rw [hs i hi]
        exact isOrd_omega.union_mem (isOrd_omega.union_mem ih (hg _ (succ_mem_omega hi)))
          (succ_mem_omega hi)) hi
  refine ⟨lam omega F, (isFn_lam omega hF).isFunc fun i hi => by rw [app_lam hi hF]; exact hω i hi,
    fun i hi => ?_⟩
  rw [app_lam hi hF, app_lam (succ_mem_omega hi) hF]
  refine ⟨?_, ?_, ?_⟩
  · rcases omega_cases hi with rfl | ⟨j, hj, rfl⟩
    · rw [h0]; exact Subset.refl _
    · rw [hs j hj]; exact fun z hz => mem_union.2 (.inl (mem_union.2 (.inr hz)))
  · rcases omega_cases hi with rfl | ⟨j, hj, rfl⟩
    · exact fun z hz => (notMem_empty z hz).elim
    · rw [hs j hj]; exact fun z hz => mem_union.2 (.inr hz)
  · rw [hs i hi]; exact fun z hz => mem_union.2 (.inl (mem_union.2 (.inl hz)))

/-- **König's lemma** for trees of finite sequences of `0` and `1`. -/
theorem exists_branch_of_levels {V : Type u} [L.Structure V] [IsZFC V] {T : V} (hT : IsTr T)
    (h : ∀ n, n ∈ (omega : V) → ∃ t, t ∈ T ∧ t ∈ pw n) :
    ∃ x, IsFunc x omega (succ (succ ∅)) ∧ ∀ n, n ∈ (omega : V) → rst x n ∈ T := by
  -- the nodes with extensions on each level
  let S : V := sep T fun s => ∀ N, N ∈ (omega : V) → dom s ⊆ N → ∃ t, t ∈ T ∧ t ∈ pw N ∧
    rst t (dom s) = s
  have hS : ∀ s, s ∈ S ↔ s ∈ T ∧ ∀ N, N ∈ (omega : V) → dom s ⊆ N → ∃ t, t ∈ T ∧ t ∈ pw N ∧
    rst t (dom s) = s := fun s => mem_sep
  have he : ∅ ∈ S := by
    obtain ⟨t, ht, -⟩ := h ∅ empty_mem_omega
    refine (hS ∅).2 ⟨?_, fun N hN _ => ?_⟩
    · have := hT.2 t ht ∅ empty_mem_omega; rwa [rst_empty] at this
    · obtain ⟨t, ht, ht'⟩ := h N hN
      exact ⟨t, ht, ht', by rw [dom_empty, rst_empty]⟩
  obtain ⟨f, hf, hf0, hfs⟩ := exists_dc (S := S) (s₀ := ∅)
    (R := fun n s t => dom s = n → dom t = succ n ∧ rst t n = s) (by prove_def) he
    fun n hn s hs => by
      by_cases hd : dom s = n
      swap
      · exact ⟨∅, he, fun h => (hd h).elim⟩
      obtain ⟨hsT, h1⟩ := (hS s).1 hs
      have hsF := hT.1 s hsT
      rw [hd] at h1
      by_contra hcon
      have key : ∀ a, a ∈ succ (succ (∅ : V)) → ∃ N, N ∈ (omega : V) ∧ succ n ⊆ N ∧
          ∀ t, t ∈ T → t ∈ pw N → rst t (succ n) ≠ snoc s a := fun a ha => by
        by_contra h2
        push Not at h2
        have hd' : dom (snoc s a) = succ n := by rw [dom_snoc hsF ha, hd]
        refine hcon ⟨snoc s a, (hS _).2 ⟨?_, fun N hN h3 => ?_⟩, fun _ => ⟨hd', ?_⟩⟩
        · obtain ⟨t, ht, -, h3⟩ := h2 _ (succ_mem_omega hn) (Subset.refl _)
          rw [← h3]; exact hT.2 t ht _ (succ_mem_omega hn)
        · rw [hd'] at h3 ⊢; exact h2 N hN h3
        · rw [rst_snoc_of_subset hsF ha (by rw [hd]; exact Subset.refl _), ← hd]
          exact (mem_FinSeq_dom hsF).2.rst_self
      obtain ⟨N₀, hN₀, h2, h3⟩ := key ∅ (mem_two.2 (.inl rfl))
      obtain ⟨N₁, hN₁, h4, h5⟩ := key (succ ∅) (mem_two.2 (.inr rfl))
      have hN := isOrd_omega.union_mem hN₀ hN₁
      have h6 : N₀ ⊆ N₀ ∪ N₁ := fun z hz => mem_union.2 (.inl hz)
      have h7 : N₁ ⊆ N₀ ∪ N₁ := fun z hz => mem_union.2 (.inr hz)
      have hnn : n ∈ succ n := mem_succ.2 (.inr rfl)
      obtain ⟨t, ht, ht', h8⟩ := h1 _ hN fun z hz => h6 z (h2 z (mem_succ.2 (.inl hz)))
      have htn := h6 n (h2 n hnn)
      have h9 : snoc s (app t n) = rst t (succ n) := by
        rw [← h8]
        exact snoc_rst_of_mem (hT.1 t ht) (by rwa [(mem_pw.1 ht').dom_eq])
      have h10 : ∀ {M}, M ∈ (omega : V) → succ n ⊆ M → M ⊆ N₀ ∪ N₁ →
          rst t M ∈ T ∧ rst t M ∈ pw M ∧ rst (rst t M) (succ n) = snoc s (app t n) :=
        fun hM h11 h12 => ⟨hT.2 t ht _ hM, rst_mem_pw ht' h12, by rw [rst_rst h11, h9]⟩
      rcases mem_two.1 ((mem_pw.1 ht').app_mem htn) with h11 | h11 <;> rw [h11] at h10
      · obtain ⟨h12, h13, h14⟩ := h10 hN₀ h2 h6; exact h3 _ h12 h13 h14
      · obtain ⟨h12, h13, h14⟩ := h10 hN₁ h4 h7; exact h5 _ h12 h13 h14
  have hd : ∀ n, n ∈ (omega : V) → dom (app f n) = n := fun n hn =>
    omega_induction (P := fun n => dom (app f n) = n) (by prove_def) (by rw [hf0, dom_empty])
      (fun n hn ih => (hfs n hn ih).1) hn
  have hfT : ∀ n, n ∈ (omega : V) → app f n ∈ T ∧ IsFunc (app f n) n (succ (succ ∅)) :=
    fun n hn => by
      have h1 := ((hS _).1 (hf.app_mem hn)).1
      have h2 := (mem_FinSeq_dom (hT.1 _ h1)).2
      rw [hd n hn] at h2; exact ⟨h1, h2⟩
  let x : V := lam omega fun n => app (app f (succ n)) n
  have hxn : ∀ n, n ∈ (omega : V) → app x n = app (app f (succ n)) n := fun n hn => app_lam hn
  have hx : IsFunc x omega (succ (succ ∅)) := (isFn_lam omega).isFunc fun n hn => by
    rw [app_lam hn]; exact (hfT _ (succ_mem_omega hn)).2.app_mem (mem_succ.2 (.inr rfl))
  have hxf : ∀ n, n ∈ (omega : V) → ∀ i, i ∈ n → app (app f n) i = app x i := fun n hn =>
    omega_induction (P := fun n => ∀ i, i ∈ n → app (app f n) i = app x i) (by prove_def)
      (fun i hi => (notMem_empty i hi).elim) (fun n hn ih i hi => by
        rcases mem_succ.1 hi with hi | rfl
        · rw [← ih i hi, ← (hfs n hn (hd n hn)).2]
          exact ((hfT _ (succ_mem_omega hn)).2.app_rst (fun z hz => mem_succ.2 (.inl hz)) hi).symm
        · exact (hxn i hn).symm) hn
  refine ⟨x, hx, fun n hn => ?_⟩
  have h1 := mem_omega_subset hn
  rw [(hx.rst h1).ext (hfT n hn).2 fun i hi => by rw [hx.app_rst h1 hi, hxf n hn i hi] ]
  exact (hfT n hn).1

/-- **The measure of `2^ω` is not at most `1/2`.** If the clopen sets given by the sets `S_i` of
sequences of length `M_i` have measures of at most `2^{-(i+2)}`, then some `x ∈ 2^ω` belongs to none
of them: there are sequences of each length that avoid the sets, and König's lemma applies. -/
theorem exists_avoid {V : Type u} [L.Structure V] [IsZFC V] {M S : V} (hM : IsFunc M omega omega)
    (hS : ∀ i, i ∈ (omega : V) → app S i ⊆ pw (app M i) ∧
      prod (app S i) (prod (pw (succ i)) (pw (succ ∅))) ≼ᶜ pw (app M i)) :
    ∃ x, IsFunc x omega (succ (succ ∅)) ∧ ∀ i, i ∈ (omega : V) → rst x (app M i) ∉ app S i := by
  let T : V := sep (FinSeq (succ (succ ∅))) fun s => ∀ i, i ∈ (omega : V) → i ⊆ dom s →
    app M i ⊆ dom s → rst s (app M i) ∉ app S i
  have hT : ∀ s, s ∈ T ↔ s ∈ FinSeq (succ (succ ∅)) ∧ ∀ i, i ∈ (omega : V) → i ⊆ dom s →
    app M i ⊆ dom s → rst s (app M i) ∉ app S i := fun s => mem_sep
  have hTr : IsTr T := by
    refine ⟨fun s hs => ((hT s).1 hs).1, fun s hs m hm => ?_⟩
    obtain ⟨h1, h2⟩ := (hT s).1 hs
    have h3 : dom (rst s m) ⊆ dom s := fun z hz => by
      obtain ⟨y, hy⟩ := mem_dom.1 hz; exact mem_dom.2 ⟨y, (mem_rst_iff.1 hy).1⟩
    have h4 : dom (rst s m) ⊆ m := fun z hz => by
      obtain ⟨y, hy⟩ := mem_dom.1 hz; exact (opair_mem_rst.1 hy).2
    refine (hT _).2 ⟨rst_mem_FinSeq_of_mem_omega h1 hm, fun i hi h5 h6 => ?_⟩
    rw [rst_rst (Subset.trans h6 h4)]
    exact h2 i hi (Subset.trans h5 h3) (Subset.trans h6 h3)
  obtain ⟨x, hx, hxT⟩ := exists_branch_of_levels hTr fun N hN => by
    obtain ⟨K, _, _, _, c, hc⟩ := exists_isCount V
    let X : V := lam (succ N) fun i => sep (pw N) fun s => app M i ⊆ N ∧ rst s (app M i) ∈ app S i
    have hX : ∀ i, i ∈ succ N → app X i =
      sep (pw N) fun s => app M i ⊆ N ∧ rst s (app M i) ∈ app S i := fun i hi => app_lam hi
    have hω : ∀ {i}, i ∈ succ N → i ∈ (omega : V) := fun hi =>
      (isOrd_omega.1 _ (succ_mem_omega hN)) _ hi
    have h1o : succ ∅ ∈ (omega : V) := succ_mem_omega empty_mem_omega
    have hsub : ∀ {i}, i ∈ succ N → app X i ⊆ pw N := fun hi z hz => by
      rw [hX _ hi] at hz; exact ((mem_sep).1 hz).1
    have h1 := union_small hc (isFin_pw h1o) (hc.pw_pos h1o) (succ_mem_omega hN) hN (X := X)
      fun i hi => ⟨hsub hi, by
        have hi' := hω hi
        have h2 := (isFin_pw (succ_mem_omega hi')).prod (isFin_pw h1o)
        have h3 : 0 < c (prod (pw (succ i)) (pw (succ ∅))) := by
          rw [hc.prod (isFin_pw (succ_mem_omega hi')) (isFin_pw h1o)]
          exact mul_pos (hc.pw_pos (succ_mem_omega hi')) (hc.pw_pos h1o)
        by_cases h4 : app M i ⊆ N
        · rw [hX i hi, show sep (pw N) (fun s => app M i ⊆ N ∧ rst s (app M i) ∈ app S i) =
            lift (app S i) (app M i) N from SetModel.ext fun z => by
              rw [mem_sep, mem_lift]; exact and_congr_right fun _ => and_iff_right h4]
          exact lift_small hc h2 h3 (hS i hi').1 h4 (hM.app_mem hi') hN (hS i hi').2
        · refine (small_iff hc h2 h3 hN (hsub hi)).2 ?_
          rw [hX i hi, show sep (pw N) (fun s => app M i ⊆ N ∧ rst s (app M i) ∈ app S i) = ∅ from
            SetModel.ext fun z => ⟨fun h => (h4 ((mem_sep).1 h).2.1).elim,
              fun h => (notMem_empty z h).elim⟩, hc.empty, zero_div]
          exact (div_pos one_pos h3).le⟩
    rw [hc.pw_succ empty_mem_omega, hc.pw_zero] at h1
    have h2 : bigU (succ N) (app X) ⊆ pw N := fun z hz => by
      rw [mem_bigU] at hz
      obtain ⟨i, hi, hz⟩ := hz
      exact hsub hi z hz
    have h3 : pw N \ T ⊆ bigU (succ N) (app X) := fun s hs => by
      obtain ⟨h3, h4⟩ := mem_sdiff.1 hs
      have h5 := (mem_pw.1 h3).dom_eq
      by_contra h6
      refine h4 ((hT s).2 ⟨mem_FinSeq.2 ⟨N, hN, mem_pw.1 h3⟩, fun i hi h7 h8 h9 => h6 ?_⟩)
      rw [h5] at h7 h8
      have h10 : i ∈ succ N :=
        mem_succ.2 (((isOrd_of_mem_omega hi).subset_iff (isOrd_of_mem_omega hN)).1 h7)
      rw [mem_bigU]; exact ⟨i, h10, by rw [hX i h10]; exact (mem_sep).2 ⟨h3, h8, h9⟩⟩
    have h4 := div_le_div_of_nonneg_right (hc.mono ((isFin_pw hN).subset h2) h3) (hc.pw_pos hN).le
    have h5 := mu_add_sdiff hc (T := T) hN
    by_contra h6
    push Not at h6
    rw [mu, show lev T N = ∅ from SetModel.ext fun z => ⟨fun h => (h6 z (mem_lev.1 h).1
      (mem_lev.1 h).2).elim, fun h => (notMem_empty z h).elim⟩, hc.empty, zero_div] at h5
    linarith
  refine ⟨x, hx, fun i hi h => ?_⟩
  have hMi := hM.app_mem hi
  have hm := isOrd_omega.union_mem hi hMi
  have h1 := (hx.rst (mem_omega_subset hm)).dom_eq
  have h2 : app M i ⊆ i ∪ app M i := fun z hz => mem_union.2 (.inr hz)
  refine ((hT _).1 (hxT _ hm)).2 i hi ?_ ?_ (by rwa [rst_rst h2])
  · rw [h1]; exact fun z hz => mem_union.2 (.inl hz)
  · rw [h1]; exact h2

end Larson2012
