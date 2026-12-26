module

public import Larson2012.Basic.SetTheory.FiniteSizes
public import SetModel.Determinacy.RepresentedOrdinals
public import SetModel.Forcing.Prikry
public import SetModel.UniversallyBaire.Threads

/-!
# Trees of finite sequences of `0` and `1`

* `pw n`: the set of the sequences of `0` and `1` of length `n`.
* `lift s n m`: the extensions to the length `m` of the elements of `s ⊆ 2^n`. This set has the size
  of the product of `s` and `2^(m \ n)` (`equ_lift`).
* `IsTr T`: `T` is a tree of finite sequences of `0` and `1`; `lev T n` is its level `n`.
* `Thick T a`: every level of the tree `T` has a measure of at least `1 / |a|`.
* `Full T a`: the complement of every level of `T` has a measure of at most `1 / |a|`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

universe u

namespace Larson2012

variable {V : Type u} [L.Structure V] [IsZF V]

/-! ### Sequences of `0` and `1` -/

/-- The set of the functions from `n` to `{0, 1}`. -/
noncomputable def pw (n : V) : V := funcs n (succ (succ ∅))

@[defn] protected theorem DT.pw {n : ℕ} {f : (Fin n → V) → V} (hf : DT f) :
    DT fun c => pw (f c) := by unfold Larson2012.pw; prove_def

theorem mem_pw {s n : V} : s ∈ pw n ↔ IsFunc s n (succ (succ ∅)) := mem_funcs

theorem rst_mem_pw {s n m : V} (hs : s ∈ pw m) (h : n ⊆ m) : rst s n ∈ pw n :=
  mem_pw.2 ((mem_pw.1 hs).rst h)

theorem mem_two {a : V} : a ∈ succ (succ (∅ : V)) ↔ a = ∅ ∨ a = succ ∅ := by
  rw [mem_succ, mem_succ]
  exact or_congr_left ⟨fun h => h.resolve_left (notMem_empty a), .inr⟩

/-- The set `{0, 1}^n` contains the constant sequence `0`. -/
theorem zero_mem_pw (n : V) : lam n (fun _ => ∅) ∈ pw n :=
  mem_pw.2 ((isFn_lam n).isFunc fun i hi => by rw [app_lam hi]; exact mem_two.2 (.inl rfl))

theorem isFin_pw {n : V} (hn : n ∈ (omega : V)) : IsFin (pw n) :=
  (isFin_of_mem_omega hn).funcs (isFin_of_mem_omega 
    (succ_mem_omega (succ_mem_omega empty_mem_omega)))

/-- The extensions to the length `m` of the elements of a set `s` of sequences of length `n`. -/
noncomputable def lift (s n m : V) : V := sep (pw m) fun t => rst t n ∈ s

@[defn] protected theorem DT.lift {n : ℕ} {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g)
    (hh : DT h) : DT fun c => lift (f c) (g c) (h c) := by unfold Larson2012.lift; prove_def

theorem mem_lift {s n m t : V} : t ∈ lift s n m ↔ t ∈ pw m ∧ rst t n ∈ s := mem_sep

theorem lift_subset {s n m : V} : lift s n m ⊆ pw m := fun _ h => (mem_lift.1 h).1

theorem equ_lift {s n m : V} (hs : s ⊆ pw n) (h : n ⊆ m) :
    Equ (lift s n m) (prod s (pw (m \ n))) := by
  classical
  constructor
  · refine leC_of (F := fun t => opair (rst t n) (rst t (m \ n))) (fun t ht => ?_)
      fun t t' ht ht' h1 => ?_
    · obtain ⟨ht, h1⟩ := mem_lift.1 ht
      exact opair_mem_prod.2 ⟨h1, rst_mem_pw ht fun z hz => (mem_sdiff.1 hz).1⟩
    · obtain ⟨h2, h3⟩ := opair_inj.1 h1
      have ht := mem_pw.1 (mem_lift.1 ht).1
      have ht' := mem_pw.1 (mem_lift.1 ht').1
      refine ht.ext ht' fun i hi => ?_
      by_cases hin : i ∈ n
      · rw [← ht.app_rst h hin, h2, ht'.app_rst h hin]
      · have h4 : i ∈ m \ n := mem_sdiff.2 ⟨hi, hin⟩
        have h5 : m \ n ⊆ m := fun z hz => (mem_sdiff.1 hz).1
        rw [← ht.app_rst h5 h4, h3, ht'.app_rst h5 h4]
  · have hF : ∀ {u v : V}, u ∈ pw n → v ∈ pw (m \ n) →
        (lam m fun i => if i ∈ n then app u i else app v i) ∈ pw m ∧
        (∀ i, i ∈ n → app (lam m fun i => if i ∈ n then app u i else app v i) i = app u i) ∧
        ∀ i, i ∈ m \ n → app (lam m fun i => if i ∈ n then app u i else app v i) i = app v i :=
      fun {u v} hu hv => by
        refine ⟨mem_pw.2 ((isFn_lam m).isFunc fun i hi => ?_), fun i hi => ?_, fun i hi => ?_⟩
        · rw [app_lam hi]
          split_ifs with h1
          · exact (mem_pw.1 hu).app_mem h1
          · exact (mem_pw.1 hv).app_mem (mem_sdiff.2 ⟨hi, h1⟩)
        · rw [app_lam (h i hi)]; exact ite_eq_left hi
        · rw [app_lam (mem_sdiff.1 hi).1]; exact ite_eq_right (mem_sdiff.1 hi).2
    refine leC_of (F := fun p => lam m fun i => if i ∈ n then app (pfst p) i else app (psnd p) i)
      (fun p hp => ?_) fun p p' hp hp' h1 => ?_
    · obtain ⟨u, v, hu, hv, rfl⟩ := mem_prod.1 hp
      simp only [pfst_opair, psnd_opair]
      obtain ⟨h1, h2, -⟩ := hF (hs u hu) hv
      refine mem_lift.2 ⟨h1, ?_⟩
      rwa [((mem_pw.1 h1).rst h).ext (mem_pw.1 (hs u hu)) fun i hi => by
        rw [(mem_pw.1 h1).app_rst h hi, h2 i hi] ]
    · obtain ⟨u, v, hu, hv, rfl⟩ := mem_prod.1 hp
      obtain ⟨u', v', hu', hv', rfl⟩ := mem_prod.1 hp'
      simp only [pfst_opair, psnd_opair] at h1
      obtain ⟨-, h2, h3⟩ := hF (hs u hu) hv
      obtain ⟨-, h2', h3'⟩ := hF (hs u' hu') hv'
      rw [(mem_pw.1 (hs u hu)).ext (mem_pw.1 (hs u' hu')) fun i hi => by
          rw [← h2 i hi, h1, h2' i hi],
        (mem_pw.1 hv).ext (mem_pw.1 hv') fun i hi => by rw [← h3 i hi, h1, h3' i hi] ]

/-- `T` is a tree of finite sequences of `0` and `1`. -/
def IsTr (T : V) : Prop := T ⊆ FinSeq (succ (succ ∅)) ∧
  ∀ s, s ∈ T → ∀ m, m ∈ (omega : V) → rst s m ∈ T

@[defn] protected theorem DP.isTr {n : ℕ} {f : (Fin n → V) → V} (hf : DT f) :
    DP fun c => IsTr (f c) := by unfold Larson2012.IsTr; prove_def

/-- If the restriction `s ↾ m` has a length of at least `n`, then so has `s`, and the two have the
same restriction to `n`. -/
theorem rst_rst_of_subset_dom {s m n : V} (h : n ⊆ dom (rst s m)) :
    n ⊆ dom s ∧ rst (rst s m) n = rst s n := by
  refine ⟨fun z hz => ?_, rst_rst fun z hz => ?_⟩
  · obtain ⟨y, hy⟩ := mem_dom.1 (h z hz); exact mem_dom.2 ⟨y, (mem_rst_iff.1 hy).1⟩
  · obtain ⟨y, hy⟩ := mem_dom.1 (h z hz); exact (opair_mem_rst.1 hy).2

/-- The nodes of a tree whose restriction to `n` has a given property form a tree. -/
theorem IsTr.sep_rst {S n : V} (hS : IsTr S) {Q : V → Prop} (hQ : DP fun c : Fin 1 → V => Q (c 0)) :
    IsTr (sep S fun s => n ⊆ dom s → Q (rst s n)) := by
  have hQ' : ∀ {k : ℕ} {f : (Fin k → V) → V}, DT f → DP fun c => Q (f c) := fun hf => hQ.comp₁ hf
  have h : ∀ s, s ∈ sep S (fun s => n ⊆ dom s → Q (rst s n)) ↔
    s ∈ S ∧ (n ⊆ dom s → Q (rst s n)) := fun s => mem_sep
  refine ⟨fun s hs => hS.1 s ((h s).1 hs).1, fun s hs m hm => (h _).2
    ⟨hS.2 s ((h s).1 hs).1 m hm, fun h1 => ?_⟩⟩
  obtain ⟨h2, h3⟩ := rst_rst_of_subset_dom h1
  rw [h3]; exact ((h s).1 hs).2 h2

/-- The function `x` on `ω` is a branch of the tree `T`. -/
def Thru (x T : V) : Prop := ∀ n, n ∈ (omega : V) → rst x n ∈ T

@[defn] protected theorem DP.thru {n : ℕ} {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DP fun c => Thru (f c) (g c) := by unfold Larson2012.Thru; prove_def

/-- A branch of the union of finitely many trees is a branch of one of them. -/
theorem Thru.exists_mem {x F X : V} (hF : F ∈ fins X) (hT : ∀ T, T ∈ F → IsTr T)
    (hx : Thru x (sUnion F)) : ∃ T, T ∈ F ∧ Thru x T := by
  refine (fins_induction (P := fun F => (∀ T, T ∈ F → IsTr T) → Thru x (sUnion F) →
    ∃ T, T ∈ F ∧ Thru x T) (fun _ hx => ?_) (fun F T _ _ ih hT hx => ?_) hF) hT hx
  · obtain ⟨T, hT, -⟩ := mem_sUnion.1 (hx ∅ empty_mem_omega)
    exact (notMem_empty T hT).elim
  · by_cases h : Thru x T
    · exact ⟨T, mem_union.2 (.inr (by simp)), h⟩
    unfold Thru at h
    push Not at h
    obtain ⟨n, hn, h⟩ := h
    have hT' : ∀ T, T ∈ F → IsTr T := fun T hT' => hT T (mem_union.2 (.inl hT'))
    obtain ⟨T', hT', h1⟩ := ih hT' fun m hm => by
      have hmn := isOrd_omega.union_mem hm hn
      obtain ⟨T', h1, h2⟩ := mem_sUnion.1 (hx _ hmn)
      rcases mem_union.1 h1 with h1 | h1
      · refine mem_sUnion.2 ⟨T', h1, ?_⟩
        have := (hT' T' h1).2 _ h2 m hm
        rwa [rst_rst fun z hz => mem_union.2 (.inl hz)] at this
      · rw [mem_upair, or_self] at h1
        subst h1
        have := (hT T' (mem_union.2 (.inr (by simp)))).2 _ h2 n hn
        rw [rst_rst fun z hz => mem_union.2 (.inr hz)] at this
        exact (h this).elim
    exact ⟨T', mem_union.2 (.inl hT'), h1⟩

/-- The set of the elements of `T` of length `n`. -/
noncomputable def lev (T n : V) : V := T ∩ pw n

@[defn] protected theorem DT.lev {n : ℕ} {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DT fun c => lev (f c) (g c) := by unfold Larson2012.lev; prove_def

theorem mem_lev {T n s : V} : s ∈ lev T n ↔ s ∈ T ∧ s ∈ pw n := mem_inter

theorem lev_subset {T n : V} : lev T n ⊆ pw n := fun _ h => (mem_lev.1 h).2

theorem isFin_lev {T n : V} (hn : n ∈ (omega : V)) : IsFin (lev T n) :=
  (isFin_pw hn).subset lev_subset

/-- Every level of `T` has a measure of at least `1 / |a|`. -/
def Thick (T a : V) : Prop := ∀ n, n ∈ (omega : V) → pw n ≼ᶜ prod (lev T n) a

@[defn] protected theorem DP.thick {n : ℕ} {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DP fun c => Thick (f c) (g c) := by unfold Larson2012.Thick; prove_def

/-- The complement of every level of `T` has a measure of at most `1 / |a|`. -/
def Full (T a : V) : Prop := ∀ n, n ∈ (omega : V) → prod (pw n \ T) a ≼ᶜ pw n

@[defn] protected theorem DP.full {n : ℕ} {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DP fun c => Full (f c) (g c) := by unfold Larson2012.Full; prove_def

theorem Full.mono {T a b : V} (h : Full T b) (hab : a ≼ᶜ b) : Full T a := fun n hn => by
  obtain ⟨f, hf, hf'⟩ := hab
  refine LeC.trans (leC_of (F := fun z => opair (pfst z) (app f (psnd z))) (fun z hz => ?_)
    fun z z' hz hz' he => ?_) (h n hn)
  · obtain ⟨s, y, hs, hy, rfl⟩ := mem_prod.1 hz
    rw [pfst_opair, psnd_opair]; exact opair_mem_prod.2 ⟨hs, hf.app_mem hy⟩
  · obtain ⟨s, y, hs, hy, rfl⟩ := mem_prod.1 hz
    obtain ⟨s', y', hs', hy', rfl⟩ := mem_prod.1 hz'
    simp only [pfst_opair, psnd_opair] at he
    obtain ⟨h1, h2⟩ := opair_inj.1 he
    rw [h1, hf' y y' hy hy' h2]

/-- The size of a finite set is at most `2^m`, for some `m < ω`. -/
theorem exists_leC_pw {a : V} (ha : IsFin a) : ∃ m, m ∈ (omega : V) ∧ a ≼ᶜ pw m := by
  classical
  obtain ⟨m, hm, h⟩ := exists_equ ha
  refine ⟨m, hm, h.1.trans (leC_of (F := fun i => lam m fun j => if j = i then succ ∅ else ∅)
    (fun i _ => mem_pw.2 ((isFn_lam m).isFunc fun j hj => ?_)) fun i i' hi hi' he => ?_)⟩
  · rw [app_lam hj]; split_ifs <;> simp
  · have h1 := congrArg (fun f => app f i) he
    rw [app_lam hi, app_lam hi, ite_eq_left rfl] at h1
    by_contra h2
    rw [ite_eq_right h2] at h1
    exact notMem_empty ∅ (h1 ▸ mem_succ.2 (.inr rfl))

theorem equ_pw_succ {n : V} (hn : n ∈ (omega : V)) :
    Equ (pw (succ n)) (prod (pw n) (succ (succ ∅))) := by
  have hn' : n ∈ succ n := mem_succ.2 (.inr rfl)
  have hsub : n ⊆ succ n := fun z hz => mem_succ.2 (.inl hz)
  constructor
  · refine leC_of (F := fun t => opair (rst t n) (app t n)) (fun t ht =>
      opair_mem_prod.2 ⟨rst_mem_pw ht hsub, (mem_pw.1 ht).app_mem hn'⟩) fun t t' ht ht' h => ?_
    obtain ⟨h1, h2⟩ := opair_inj.1 h
    refine (mem_pw.1 ht).ext (mem_pw.1 ht') fun i hi => ?_
    rcases mem_succ.1 hi with hi | rfl
    · rw [← (mem_pw.1 ht).app_rst hsub hi, h1, (mem_pw.1 ht').app_rst hsub hi]
    · exact h2
  · refine leC_of (F := fun p => snoc (pfst p) (psnd p)) (fun p hp => ?_) fun p p' hp hp' h => ?_
    · obtain ⟨u, a, hu, ha, rfl⟩ := mem_prod.1 hp
      rw [pfst_opair, psnd_opair]; exact mem_pw.2 (isFunc_snoc (mem_pw.1 hu) ha)
    · obtain ⟨u, a, hu, ha, rfl⟩ := mem_prod.1 hp
      obtain ⟨v, b, hv, hb, rfl⟩ := mem_prod.1 hp'
      rw [pfst_opair, psnd_opair, pfst_opair, psnd_opair] at h
      rw [(mem_pw.1 hu).ext (mem_pw.1 hv) fun i hi => by
          rw [← app_snoc_of_mem (mem_pw.1 hu) ha hi, h, app_snoc_of_mem (mem_pw.1 hv) hb hi],
        show a = b by rw [← app_snoc_last (mem_pw.1 hu) ha, h, app_snoc_last (mem_pw.1 hv) hb] ]

theorem pw_zero : pw (∅ : V) = upair ∅ ∅ := SetModel.ext fun z => by
  rw [mem_pw, mem_upair, or_self]
  have h : ∀ {w : V}, w ∉ (∅ : V) := fun h => notMem_empty _ h
  constructor
  · exact fun h1 => SetModel.ext fun w => ⟨fun hw => by
      obtain ⟨a, b, ha, -⟩ := mem_prod.1 (h1.1 w hw); exact (h ha).elim, fun hw => (h hw).elim⟩
  · rintro rfl; exact ⟨fun w hw => (h hw).elim, fun w hw => (h hw).elim⟩

end Larson2012
