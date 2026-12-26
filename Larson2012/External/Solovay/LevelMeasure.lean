module

public import Larson2012.Basic.SetTheory.Counting
public import Larson2012.External.Solovay.BinaryTrees

/-!
# The measure of the levels of a binary tree

Let `c` give the sizes of the finite sets of a model `V` of ZF in an ordered field `K`. A set `s` of
finite `0`-`1`-sequences of length `n` has the measure `c s / c (2^n)`. This number does not change
if `s` is replaced by the set of the extensions of its elements to a length `m ≥ n`
(`IsCount.lift`), so that the measures `mu c T n` of the levels of a tree `T` decrease
(`mu_anti`). The measure is finitely subadditive (`union_small`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

universe u

/-! ### Measures -/

namespace SetModel.IsCount

open Larson2012

variable {V : Type u} [L.Structure V] [IsZF V] {K : Type*} [Field K] [LinearOrder K]
  [IsStrictOrderedRing K] {c : V → K} (hc : IsCount c)

include hc

theorem pw_pos {n : V} (hn : n ∈ (omega : V)) : 0 < c (pw n) :=
  hc.pos (isFin_pw hn) (mem_pw.2 ((isFn_lam n (F := fun _ => ∅)).isFunc fun i hi => by
    rw [app_lam hi]; exact mem_two.2 (.inl rfl)))

/-- **Lifting.** The measure of a set of sequences does not depend on their length. -/
theorem lift {s n m : V} (hs : s ⊆ pw n) (h : n ⊆ m) (hn : n ∈ (omega : V))
    (hm : m ∈ (omega : V)) : c (Larson2012.lift s n m) / c (pw m) = c s / c (pw n) := by
  have hf : IsFin (pw (m \ n)) := ((isFin_of_mem_omega hm).subset
    fun z hz => (mem_sdiff.1 hz).1).funcs
      (isFin_of_mem_omega (succ_mem_omega (succ_mem_omega empty_mem_omega)))
  have key : ∀ {s}, s ⊆ pw n → c (Larson2012.lift s n m) = c s * c (pw (m \ n)) := fun {s} hs => by
    have hs' := (isFin_pw hn).subset hs
    rw [← hc.prod hs' hf]
    exact hc.equ ((isFin_pw hm).subset lift_subset) (hs'.prod hf) (equ_lift hs h)
  have h1 := key (Subset.refl (pw n))
  rw [show Larson2012.lift (pw n) n m = pw m from Subset.antisymm lift_subset fun t ht =>
    mem_lift.2 ⟨ht, rst_mem_pw ht h⟩] at h1
  have h2 := (hc.pw_pos hn).ne'
  have h3 := (hc.pw_pos hm).ne'
  rw [div_eq_div_iff h3 h2, key hs, h1]; ring

omit [IsStrictOrderedRing K] in
theorem pw_zero : c (pw (∅ : V)) = 1 := by rw [Larson2012.pw_zero, hc.singleton]

omit [IsStrictOrderedRing K] in
theorem pw_succ {n : V} (hn : n ∈ (omega : V)) : c (pw (succ n)) = 2 * c (pw n) := by
  have h2 : IsFin (succ (succ (∅ : V))) :=
    isFin_of_mem_omega (succ_mem_omega (succ_mem_omega empty_mem_omega))
  rw [hc.equ (isFin_pw (succ_mem_omega hn)) ((isFin_pw hn).prod h2) (equ_pw_succ hn),
    hc.prod (isFin_pw hn) h2, hc.two, mul_comm]

end SetModel.IsCount

namespace Larson2012

variable {V : Type u} [L.Structure V] [IsZF V] {K : Type*} [Field K] [LinearOrder K]
  [IsStrictOrderedRing K] {c : V → K}

/-- The measure of the set of the elements of `T` of length `n`. -/
noncomputable def mu (c : V → K) (T n : V) : K := c (lev T n) / c (pw n)

variable (hc : IsCount c) {T T' X a b n m k M N : V}

include hc

theorem mu_nonneg (hn : n ∈ (omega : V)) : 0 ≤ mu c T n :=
  div_nonneg (hc.nonneg (isFin_lev hn)) (hc.pw_pos hn).le

theorem mu_mono (h : T ⊆ T') (hn : n ∈ (omega : V)) : mu c T n ≤ mu c T' n :=
  div_le_div_of_nonneg_right (hc.mono (isFin_lev hn) fun _ hz =>
    mem_lev.2 ⟨h _ (mem_lev.1 hz).1, (mem_lev.1 hz).2⟩) (hc.pw_pos hn).le

/-- The measures of the levels of a tree decrease. -/
theorem mu_anti (hT : IsTr T) (hn : n ∈ (omega : V)) (hm : m ∈ (omega : V)) (h : n ⊆ m) :
    mu c T m ≤ mu c T n := by
  rw [mu, mu, ← hc.lift lev_subset h hn hm]
  refine div_le_div_of_nonneg_right (hc.mono ((isFin_pw hm).subset lift_subset) fun t ht => ?_)
    (hc.pw_pos hm).le
  obtain ⟨h1, h2⟩ := mem_lev.1 ht
  exact mem_lift.2 ⟨h2, mem_lev.2 ⟨hT.2 t h1 n hn, rst_mem_pw h2 h⟩⟩

theorem mu_add_sdiff (hn : n ∈ (omega : V)) : mu c T n + c (pw n \ T) / c (pw n) = 1 := by
  rw [mu, ← add_div, show pw n \ T = pw n \ lev T n from SetModel.ext fun z => by
    rw [mem_sdiff, mem_sdiff, mem_lev]; tauto, hc.add_sdiff (isFin_pw hn) lev_subset]
  exact div_self (hc.pw_pos hn).ne'

theorem mu_le_one (hn : n ∈ (omega : V)) : mu c T n ≤ 1 := by
  rw [← mu_add_sdiff hc (T := T) hn]
  exact le_add_of_nonneg_right (div_nonneg (hc.nonneg ((isFin_pw hn).subset fun z hz =>
    (mem_sdiff.1 hz).1)) (hc.pw_pos hn).le)

omit [IsStrictOrderedRing K] in
/-- The inclusion-exclusion formula for two trees. -/
theorem mu_union (hn : n ∈ (omega : V)) :
    mu c (T ∪ T') n + mu c (T ∩ T') n = mu c T n + mu c T' n := by
  have h1 : lev (T ∪ T') n = lev T n ∪ (lev T' n \ lev (T ∩ T') n) := SetModel.ext fun z => by
    simp only [mem_lev, mem_union, mem_sdiff, mem_inter]; tauto
  have h2 : lev (T ∩ T') n ⊆ lev T' n := fun z hz =>
    mem_lev.2 ⟨(mem_inter.1 (mem_lev.1 hz).1).2, (mem_lev.1 hz).2⟩
  rw [mu, mu, mu, mu, ← add_div, ← add_div, h1, hc.union (isFin_lev hn) ((isFin_lev hn).subset
    fun z hz => (mem_sdiff.1 hz).1) fun z hz h => ?_, add_assoc, add_comm (c (_ \ _)),
    hc.add_sdiff (isFin_lev hn) h2]
  simp only [mem_lev, mem_sdiff, mem_inter] at hz h; tauto

/-- The set `T` has the measure at least `1 / |a|` on each level. -/
theorem thick_iff (ha : IsFin a) (ha' : 0 < c a) (hn : n ∈ (omega : V)) :
    pw n ≼ᶜ prod (lev T n) a ↔ 1 / c a ≤ mu c T n := by
  rw [← hc.le_iff (isFin_pw hn) ((isFin_lev hn).prod ha), hc.prod (isFin_lev hn) ha, mu,
    div_le_div_iff₀ ha' (hc.pw_pos hn), one_mul]

theorem small_iff (ha : IsFin a) (ha' : 0 < c a) (hn : n ∈ (omega : V)) (hX : X ⊆ pw n) :
    prod X a ≼ᶜ pw n ↔ c X / c (pw n) ≤ 1 / c a := by
  have hX' := (isFin_pw hn).subset hX
  rw [← hc.le_iff (hX'.prod ha) (isFin_pw hn), hc.prod hX' ha, div_le_div_iff₀ (hc.pw_pos hn) ha',
    one_mul]

theorem full_iff (ha : IsFin a) (ha' : 0 < c a) (hn : n ∈ (omega : V)) :
    prod (pw n \ T) a ≼ᶜ pw n ↔ 1 - 1 / c a ≤ mu c T n := by
  rw [small_iff hc ha ha' hn fun z hz => (mem_sdiff.1 hz).1, ← mu_add_sdiff hc (T := T) hn]
  constructor <;> intro h <;> linarith

/-- **Finite subadditivity.** -/
theorem union_small (hb : IsFin b) (hb' : 0 < c b) (hM : M ∈ (omega : V)) (hN : N ∈ (omega : V))
    (hX : ∀ i, i ∈ M → app X i ⊆ pw N ∧ prod (app X i) (prod (pw (succ i)) b) ≼ᶜ pw N) :
    c (bigU M (app X)) / c (pw N) ≤ 1 / c b := by
  have hU : ∀ {M}, (∀ i, i ∈ M → app X i ⊆ pw N) → bigU M (app X) ⊆ pw N := fun h z hz => by
    rw [mem_bigU] at hz
    obtain ⟨i, hi, hz⟩ := hz
    exact h i hi z hz
  have hPN := hc.pw_pos hN
  -- the element `0` of `2^n`
  let o : V → V := fun n => lam n fun _ => ∅
  have ho : ∀ n, o n ∈ pw n := fun n => mem_pw.2 ((isFn_lam n).isFunc fun i hi => by
    rw [app_lam hi]; exact mem_two.2 (.inl rfl))
  have hos : ∀ {n}, n ∈ (omega : V) →
      c (pw n \ upair (o n) (o n)) = c (pw n) - 1 := fun {n} hn => by
    have h := hc.add_sdiff (isFin_pw hn) (s := upair (o n) (o n)) fun z hz => by
      rw [mem_upair, or_self] at hz; exact hz ▸ ho n
    rw [hc.singleton] at h; linarith
  have key : ∀ M, M ∈ (omega : V) → (∀ i, i ∈ M → app X i ⊆ pw N) →
      (prod (prod (bigU M (app X)) b) (pw M) ≼ᶜ prod (pw N) (pw M \ upair (o M) (o M)) ↔
        c (bigU M (app X)) * c b * c (pw M) ≤ c (pw N) * (c (pw M) - 1)) := fun M hM h => by
    have h1 := (isFin_pw hN).subset (hU h)
    have h2 : IsFin (pw M \ upair (o M) (o M)) := (isFin_pw hM).subset fun z hz =>
      (mem_sdiff.1 hz).1
    rw [← hc.le_iff ((h1.prod hb).prod (isFin_pw hM)) ((isFin_pw hN).prod h2),
      hc.prod (h1.prod hb) (isFin_pw hM), hc.prod h1 hb, hc.prod (isFin_pw hN) h2, hos hM]
  have hind := omega_induction (P := fun M => (∀ i, i ∈ M → app X i ⊆ pw N ∧
    prod (app X i) (prod (pw (succ i)) b) ≼ᶜ pw N) →
      prod (prod (bigU M (app X)) b) (pw M) ≼ᶜ prod (pw N) (pw M \ upair (o M) (o M)))
    (by prove_def) (fun h => ?_) (fun M hM ih h => ?_) hM hX
  · have h1 := (key M hM fun i hi => (hX i hi).1).1 hind
    rw [div_le_div_iff₀ hPN hb', one_mul]
    have h2 := hc.pw_pos hM
    by_contra h3
    push Not at h3
    have h4 := mul_lt_mul_of_pos_right h3 h2
    linarith
  · refine (key ∅ empty_mem_omega fun i hi => (h i hi).1).2 ?_
    rw [show bigU ∅ (app X) = ∅ from SetModel.ext fun z => by rw [mem_bigU]; simp, hc.empty,
      hc.pw_zero]
    simp
  · have h1 : ∀ i, i ∈ M → app X i ⊆ pw N := fun i hi => (h i (mem_succ.2 (.inl hi))).1
    have h2 : ∀ i, i ∈ succ M → app X i ⊆ pw N := fun i hi => (h i hi).1
    have h3 := (key M hM h1).1 (ih fun i hi => h i (mem_succ.2 (.inl hi)))
    refine (key _ (succ_mem_omega hM) h2).2 ?_
    obtain ⟨h4, h5⟩ := h M (mem_succ.2 (.inr rfl))
    have hS := isFin_pw (succ_mem_omega hM)
    have h6 := (isFin_pw hN).subset h4
    rw [← hc.le_iff (h6.prod (hS.prod hb)) (isFin_pw hN), hc.prod h6 (hS.prod hb),
      hc.prod hS hb] at h5
    have h7 : c (bigU (succ M) (app X)) ≤ c (bigU M (app X)) + c (app X M) := by
      rw [show bigU (succ M) (app X) = bigU M (app X) ∪ app X M from SetModel.ext fun z => ?_]
      · exact hc.union_le ((isFin_pw hN).subset (hU h1)) h6
      · rw [mem_union, mem_bigU, mem_bigU]
        constructor
        · rintro ⟨i, hi, hz⟩
          exact (mem_succ.1 hi).elim (fun hi => .inl ⟨i, hi, hz⟩) fun hi => .inr (hi ▸ hz)
        · rintro (⟨i, hi, hz⟩ | hz)
          exacts [⟨i, mem_succ.2 (.inl hi), hz⟩, ⟨M, mem_succ.2 (.inr rfl), hz⟩]
    rw [hc.pw_succ hM] at h5 ⊢
    have h8 := mul_le_mul_of_nonneg_right h7 (mul_pos hb' (hc.pw_pos hM)).le
    linarith

/-- The numbers `q` with `q / |a| ≤ μ(T ∩ 2^n)`. -/
theorem mul_leC_iff (hq : k ∈ (omega : V)) (ha : IsFin a) (ha' : 0 < c a) (hn : n ∈ (omega : V)) :
    prod k (pw n) ≼ᶜ prod (lev T n) a ↔ c k / c a ≤ mu c T n := by
  have hk := isFin_of_mem_omega hq
  rw [← hc.le_iff (hk.prod (isFin_pw hn)) ((isFin_lev hn).prod ha), hc.prod hk (isFin_pw hn),
    hc.prod (isFin_lev hn) ha, mu, div_le_div_iff₀ ha' (hc.pw_pos hn)]

theorem lift_small {s : V} (ha : IsFin a) (ha' : 0 < c a) (hs : s ⊆ pw n) (h : n ⊆ m)
    (hn : n ∈ (omega : V)) (hm : m ∈ (omega : V)) (h1 : prod s a ≼ᶜ pw n) :
    prod (lift s n m) a ≼ᶜ pw m := by
  rw [small_iff hc ha ha' hm lift_subset, hc.lift hs h hn hm]
  exact (small_iff hc ha ha' hn hs).1 h1

omit [IsStrictOrderedRing K] in
theorem count_succ (hk : k ∈ (omega : V)) : c (succ k) = c k + 1 := by
  rw [succ_eq_union, hc.union (isFin_of_mem_omega hk) (isFin_singleton k) fun z hz h => ?_,
    hc.singleton]
  rw [mem_upair, or_self] at hz; exact mem_irrefl k (hz ▸ h)

end Larson2012
