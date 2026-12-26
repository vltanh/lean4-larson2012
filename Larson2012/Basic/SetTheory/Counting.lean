module

public import Larson2012.Basic.SetTheory.CountingField
public import SetModel.SetTheory.Hessenberg
public import SetModel.Suslin.InfinitaryCodes

/-!
# Counting finite sets in an ordered field

The natural numbers of a model `V` of ZF form a commutative semiring, which embeds into an ordered
field `K`. So the finite sets of `V` have a size in `K` (`exists_isCount`): the size of a disjoint
union is the sum, the size of a product is the product, and there is an injection of `V` from `s`
to `t` if and only if the size of `s` is at most the size of `t`. This allows calculations in an
ordered field with the finite sets of a model whose natural numbers may be nonstandard.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] [IsZF V]

/-! ### Arithmetic -/

section Arithmetic

variable {k m n : V}

/-- The product of natural numbers. -/
noncomputable def mulN (m k : V) : V := natRec ∅ (fun _ y => addN y m) k

@[defn] protected theorem DT.mulN {n : ℕ} {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DT fun c => mulN (f c) (g c) := by unfold SetModel.mulN; prove_def

theorem mulN_zero (m : V) : mulN m ∅ = ∅ := natRec_empty (by prove_def)

theorem mulN_succ (m : V) (hk : k ∈ (omega : V)) : mulN m (succ k) = addN (mulN m k) m :=
  natRec_succ (by prove_def) hk

theorem mulN_mem (hm : m ∈ (omega : V)) (hk : k ∈ (omega : V)) : mulN m k ∈ (omega : V) :=
  omega_induction (P := fun k => mulN m k ∈ (omega : V)) (by prove_def)
    (by rw [mulN_zero]; exact empty_mem_omega)
    (fun k hk h => by rw [mulN_succ m hk]; exact addN_mem h hm) hk

theorem addN_comm (hm : m ∈ (omega : V)) (hk : k ∈ (omega : V)) : addN m k = addN k m :=
  omega_induction (P := fun k => addN m k = addN k m) (by prove_def)
    (by rw [addN_zero, zero_addN hm]) (fun k _ h => by rw [addN_succ, h, succ_addN hm]) hk

theorem addN_assoc (hk : k ∈ (omega : V)) : addN (addN n m) k = addN n (addN m k) :=
  omega_induction (P := fun k => addN (addN n m) k = addN n (addN m k)) (by prove_def)
    (by rw [addN_zero, addN_zero]) (fun k _ h => by rw [addN_succ, addN_succ, addN_succ, h]) hk

theorem addN_right_cancel (hk : k ∈ (omega : V)) (h : addN m k = addN n k) : m = n :=
  omega_induction (P := fun k => addN m k = addN n k → m = n) (by prove_def)
    (by rw [addN_zero, addN_zero]; exact id)
    (fun k _ ih h => ih (succ_inj (by rwa [addN_succ, addN_succ] at h))) hk h

theorem zero_mulN (hk : k ∈ (omega : V)) : mulN ∅ k = ∅ :=
  omega_induction (P := fun k => mulN (∅ : V) k = ∅) (by prove_def) (mulN_zero _)
    (fun k hk h => by rw [mulN_succ _ hk, h, addN_zero]) hk

theorem succ_mulN (hm : m ∈ (omega : V)) (hk : k ∈ (omega : V)) :
    mulN (succ m) k = addN (mulN m k) k :=
  omega_induction (P := fun k => mulN (succ m) k = addN (mulN m k) k) (by prove_def)
    (by rw [mulN_zero, mulN_zero, addN_zero])
    (fun k hk h => by
      rw [mulN_succ _ hk, mulN_succ _ hk, h, addN_succ, addN_succ, addN_assoc hm, addN_assoc hk,
        addN_comm hk hm]) hk

theorem mulN_comm (hm : m ∈ (omega : V)) (hk : k ∈ (omega : V)) : mulN m k = mulN k m :=
  omega_induction (P := fun k => mulN m k = mulN k m) (by prove_def)
    (by rw [mulN_zero, zero_mulN hm])
    (fun k hk h => by rw [mulN_succ _ hk, h, succ_mulN hk hm]) hk

theorem mulN_addN (hn : n ∈ (omega : V)) (hm : m ∈ (omega : V)) (hk : k ∈ (omega : V)) :
    mulN n (addN m k) = addN (mulN n m) (mulN n k) :=
  omega_induction (P := fun k => mulN n (addN m k) = addN (mulN n m) (mulN n k)) (by prove_def)
    (by rw [addN_zero, mulN_zero, addN_zero])
    (fun k hk h => by
      rw [addN_succ, mulN_succ _ (addN_mem hm hk), h, mulN_succ _ hk, addN_assoc hn]) hk

theorem mulN_assoc (hn : n ∈ (omega : V)) (hm : m ∈ (omega : V)) (hk : k ∈ (omega : V)) :
    mulN (mulN n m) k = mulN n (mulN m k) :=
  omega_induction (P := fun k => mulN (mulN n m) k = mulN n (mulN m k)) (by prove_def)
    (by rw [mulN_zero, mulN_zero, mulN_zero])
    (fun k hk h => by
      rw [mulN_succ _ hk, mulN_succ _ hk, h, mulN_addN hn (mulN_mem hm hk) hm]) hk

theorem exists_addN (hm : m ∈ (omega : V)) (hk : k ∈ (omega : V)) :
    ∃ c, c ∈ (omega : V) ∧ (addN m c = k ∨ addN k c = m) :=
  omega_induction (P := fun k => ∃ c, c ∈ (omega : V) ∧ (addN m c = k ∨ addN k c = m))
    (by prove_def) ⟨m, hm, .inr (zero_addN hm)⟩ (fun k hk ⟨c, hc, h⟩ => by
      rcases h with h | h
      · exact ⟨succ c, succ_mem_omega hc, .inl (by rw [addN_succ, h])⟩
      · rcases omega_cases hc with rfl | ⟨c, hc', rfl⟩
        · rw [addN_zero] at h
          exact ⟨succ ∅, succ_mem_omega empty_mem_omega, .inl (by rw [addN_succ, addN_zero, h])⟩
        · exact ⟨c, hc', .inr (by rw [succ_addN hc', ← addN_succ, h])⟩) hk

variable (V) in
/-- The natural numbers of `V`. -/
def NatOf : Type u := {x : V // x ∈ (omega : V)}

namespace NatOf

noncomputable instance : Zero (NatOf V) := ⟨⟨∅, empty_mem_omega⟩⟩

noncomputable instance : One (NatOf V) := ⟨⟨succ ∅, succ_mem_omega empty_mem_omega⟩⟩

noncomputable instance : Add (NatOf V) := ⟨fun a b => ⟨addN a.1 b.1, addN_mem a.2 b.2⟩⟩

noncomputable instance : Mul (NatOf V) := ⟨fun a b => ⟨mulN a.1 b.1, mulN_mem a.2 b.2⟩⟩

noncomputable instance : CommSemiring (NatOf V) where
  add_assoc a b c := Subtype.ext (addN_assoc c.2)
  zero_add a := Subtype.ext (zero_addN a.2)
  add_zero a := Subtype.ext (addN_zero a.1)
  add_comm a b := Subtype.ext (addN_comm a.2 b.2)
  left_distrib a b c := Subtype.ext (mulN_addN a.2 b.2 c.2)
  right_distrib a b c := Subtype.ext (by
    change mulN (addN a.1 b.1) c.1 = addN (mulN a.1 c.1) (mulN b.1 c.1)
    rw [mulN_comm (addN_mem a.2 b.2) c.2, mulN_addN c.2 a.2 b.2, mulN_comm c.2 a.2,
      mulN_comm c.2 b.2])
  zero_mul a := Subtype.ext (zero_mulN a.2)
  mul_zero a := Subtype.ext (mulN_zero a.1)
  mul_assoc a b c := Subtype.ext (mulN_assoc a.2 b.2 c.2)
  one_mul a := Subtype.ext (by
    change mulN (succ ∅) a.1 = a.1
    rw [succ_mulN empty_mem_omega a.2, zero_mulN a.2, zero_addN a.2])
  mul_one a := Subtype.ext (by
    change mulN a.1 (succ ∅) = a.1
    rw [mulN_succ _ empty_mem_omega, mulN_zero, zero_addN a.2])
  mul_comm a b := Subtype.ext (mulN_comm a.2 b.2)
  nsmul := nsmulRec

instance : IsCancelAdd (NatOf V) :=
  { add_right_cancel := fun a b c h => Subtype.ext
      (addN_right_cancel a.2 (congrArg Subtype.val h))
    add_left_cancel := fun a b c h => Subtype.ext (addN_right_cancel a.2 (by
      rw [addN_comm b.2 a.2, addN_comm c.2 a.2]; exact congrArg Subtype.val h)) }

instance : Nontrivial (NatOf V) :=
  ⟨0, 1, fun h => succ_ne_empty ∅ (congrArg Subtype.val h).symm⟩

instance : NoZeroDivisors (NatOf V) := ⟨fun {a b} h => by
  replace h : mulN a.1 b.1 = ∅ := congrArg Subtype.val h
  rcases omega_cases a.2 with h1 | ⟨m, hm, h1⟩
  · exact .inl (Subtype.ext h1)
  · rcases omega_cases b.2 with h2 | ⟨k, hk, h2⟩
    · exact .inr (Subtype.ext h2)
    · rw [h1, h2, mulN_succ _ hk, addN_succ] at h; exact (succ_ne_empty _ h).elim⟩

theorem eq_zero_of_add {a b : NatOf V} (h : a + b = 0) : a = 0 := by
  refine Subtype.ext (?_ : a.1 = ∅)
  have h1 : addN a.1 b.1 = ∅ := congrArg Subtype.val h
  exact SetModel.ext fun z => ⟨fun hz => h1 ▸ subset_addN a.1 b.1 z hz,
    fun hz => (notMem_empty z hz).elim⟩

theorem exists_add (a b : NatOf V) : ∃ c, a + c = b ∨ b + c = a :=
  let ⟨c, hc, h⟩ := exists_addN a.2 b.2
  ⟨⟨c, hc⟩, h.imp Subtype.ext Subtype.ext⟩

end NatOf

end Arithmetic

/-! ### Finite sets -/

section Finite

variable {s t x y k m : V}

/-- The set `s` is finite. -/
def IsFin (s : V) : Prop := s ∈ fins s

theorem IsFin.of_mem_fins {X : V} (h : s ∈ fins X) : IsFin s := mem_fins_of_subset h (Subset.refl s)

theorem IsFin.mem_fins {X : V} (hs : IsFin s) (h : s ⊆ X) : s ∈ fins X := mem_fins_of_subset hs h

theorem IsFin.subset (ht : IsFin t) (h : s ⊆ t) : IsFin s := .of_mem_fins (fins_of_subset ht h)

theorem IsFin.union (hs : IsFin s) (ht : IsFin t) : IsFin (s ∪ t) :=
  union_mem_fins (hs.mem_fins fun _ h => mem_union.2 (.inl h))
    (ht.mem_fins fun _ h => mem_union.2 (.inr h))

theorem isFin_empty : IsFin (∅ : V) := empty_mem_fins _

theorem isFin_singleton (x : V) : IsFin (upair x x) := singleton_mem_fins (by simp)

theorem isFin_of_mem_omega (hk : k ∈ (omega : V)) : IsFin k := self_mem_fins hk

theorem IsFin.prod (hs : IsFin s) (ht : IsFin t) : IsFin (prod s t) := by
  refine .of_mem_fins (X := SetModel.prod s t) ?_
  have h : bigU t (fun y => repl s fun x => opair x y) ∈ fins (SetModel.prod s t) :=
    fins_bigU (by prove_def) ht fun y hy => repl_mem_fins hs fun x hx => opair_mem_prod.2 ⟨hx, hy⟩
  refine fins_of_subset h fun z hz => ?_
  obtain ⟨a, b, ha, hb, rfl⟩ := mem_prod.1 hz
  rw [mem_bigU]; exact ⟨b, hb, mem_repl_of_mem ha⟩

theorem IsFin.power (hs : IsFin s) : IsFin (power s) := .of_mem_fins (power_mem_fins hs)

theorem IsFin.funcs (hs : IsFin s) (ht : IsFin t) : IsFin (funcs s t) :=
  (hs.prod ht).power.subset fun _ hf => mem_power.2 (mem_funcs.1 hf).1

/-- The sets `s` and `t` have the same size. -/
def Equ (s t : V) : Prop := s ≼ᶜ t ∧ t ≼ᶜ s

@[defn] protected theorem DP.equ {n : ℕ} {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DP fun c => Equ (f c) (g c) := by unfold SetModel.Equ; prove_def

theorem Equ.refl (s : V) : Equ s s := ⟨.refl s, .refl s⟩

theorem Equ.symm (h : Equ s t) : Equ t s := ⟨h.2, h.1⟩

theorem Equ.trans (h : Equ s t) (h' : Equ t x) : Equ s x := ⟨h.1.trans h'.1, h'.2.trans h.2⟩

theorem mem_singleton_union {z : V} : z ∈ s ∪ upair x x ↔ z ∈ s ∨ z = x := by
  rw [mem_union, mem_upair, or_self]

/-- Injections into disjoint unions. -/
theorem LeC.union_union {s' t' : V} (h : s ≼ᶜ t) (h' : s' ≼ᶜ t') (hd : ∀ z, z ∈ t → z ∉ t') :
    s ∪ s' ≼ᶜ t ∪ t' := by
  classical
  obtain ⟨f, hf, hi⟩ := h
  obtain ⟨g, hg, hi'⟩ := h'
  have key : ∀ z, z ∈ s ∪ s' → z ∉ s → z ∈ s' := fun z hz h => (mem_union.1 hz).resolve_left h
  refine leC_of (F := fun z => if z ∈ s then app f z else app g z) (fun z hz => ?_)
    fun a b ha hb h => ?_
  · split_ifs with h
    · exact mem_union.2 (.inl (hf.app_mem h))
    · exact mem_union.2 (.inr (hg.app_mem (key z hz h)))
  · split_ifs at h with h1 h2 h2
    · exact hi a b h1 h2 h
    · exact (hd _ (hf.app_mem h1) (h ▸ hg.app_mem (key b hb h2))).elim
    · exact (hd _ (hf.app_mem h2) (h ▸ hg.app_mem (key a ha h1))).elim
    · exact hi' a b (key a ha h1) (key b hb h2) h

/-- Disjoint unions have the same size. -/
theorem Equ.union {s' t' : V} (h : Equ s t) (h' : Equ s' t') (hs : ∀ z, z ∈ s → z ∉ s')
    (ht : ∀ z, z ∈ t → z ∉ t') : Equ (s ∪ s') (t ∪ t') :=
  ⟨h.1.union_union h'.1 ht, h.2.union_union h'.2 hs⟩

theorem equ_singleton (x y : V) : Equ (upair x x) (upair y y) := by
  have h : ∀ x y : V, upair x x ≼ᶜ upair y y := fun x y =>
    leC_of (F := fun _ => y) (fun _ _ => by simp) fun a b ha hb _ => by
      rw [mem_upair, or_self] at ha hb; exact ha.trans hb.symm
  exact ⟨h x y, h y x⟩

theorem succ_eq_union (x : V) : succ x = x ∪ upair x x :=
  ext fun z => by rw [mem_succ, mem_singleton_union]

/-- An injection between sets with one additional element gives an injection between the sets. -/
theorem LeC.of_insert (hx : x ∉ s) (h : s ∪ upair x x ≼ᶜ t ∪ upair y y) : s ≼ᶜ t := by
  classical
  obtain ⟨f, hf, hi⟩ := h
  have hxs : x ∈ s ∪ upair x x := mem_singleton_union.2 (.inr rfl)
  have hs : ∀ {z}, z ∈ s → z ∈ s ∪ upair x x := fun h => mem_singleton_union.2 (.inl h)
  refine leC_of (F := fun z => if app f z = y then app f x else app f z) (fun z hz => ?_)
    fun a b ha hb h => ?_
  · split_ifs with h
    · refine (mem_singleton_union.1 (hf.app_mem hxs)).resolve_right fun h1 => hx ?_
      rwa [← hi z x (hs hz) hxs (h.trans h1.symm)]
    · exact (mem_singleton_union.1 (hf.app_mem (hs hz))).resolve_right h
  · split_ifs at h with h1 h2 h2
    · exact hi a b (hs ha) (hs hb) (h1.trans h2.symm)
    · exact (hx (hi x b hxs (hs hb) h ▸ hb)).elim
    · exact (hx (hi x a hxs (hs ha) h.symm ▸ ha)).elim
    · exact hi a b (hs ha) (hs hb) h

/-- A natural number does not contain a copy of its successor. -/
theorem not_succ_leC (hk : k ∈ (omega : V)) : ¬ succ k ≼ᶜ k :=
  omega_induction (P := fun k => ¬ succ k ≼ᶜ k) (by prove_def)
    (fun ⟨f, hf, _⟩ => notMem_empty _ (hf.app_mem (mem_succ.2 (.inr rfl))))
    (fun k _ ih h => ih (by
      rw [succ_eq_union (succ k), succ_eq_union k] at h
      rw [succ_eq_union k]; exact LeC.of_insert (fun h1 => mem_irrefl (succ k)
        (by rwa [← succ_eq_union] at h1)) h)) hk

theorem subset_of_leC (hk : k ∈ (omega : V)) (hm : m ∈ (omega : V)) (h : k ≼ᶜ m) : k ⊆ m :=
  ((isOrd_of_mem_omega hm).mem_or_subset (isOrd_of_mem_omega hk)).elim (fun h1 =>
    (not_succ_leC hm ((leC_of_subset fun _ hz => (mem_succ.1 hz).elim
      ((isOrd_of_mem_omega hk).1 _ h1 _) (· ▸ h1)).trans h)).elim) id

theorem eq_of_equ (hk : k ∈ (omega : V)) (hm : m ∈ (omega : V)) (h : Equ k m) : k = m :=
  Subset.antisymm (subset_of_leC hk hm h.1) (subset_of_leC hm hk h.2)

/-- The size of a disjoint union of finite sets. -/
theorem equ_union_addN (hs : Equ s k) (ht : IsFin t)
    (hd : ∀ z, z ∈ t → z ∉ s) : ∃ m, m ∈ (omega : V) ∧ Equ t m ∧ Equ (s ∪ t) (addN k m) := by
  refine (fins_induction (X := t) (P := fun t => (∀ z, z ∈ t → z ∉ s) →
    ∃ m, m ∈ (omega : V) ∧ Equ t m ∧ Equ (s ∪ t) (addN k m)) (fun _ => ⟨∅, empty_mem_omega, .refl _,
      by rwa [show s ∪ ∅ = s from ext fun z => by simp, addN_zero]⟩)
      (fun t x _ _ ih hd => ?_) ht) hd
  obtain ⟨m, hm, h1, h2⟩ := ih fun z hz => hd z (mem_union.2 (.inl hz))
  by_cases hx : x ∈ t
  · rw [show t ∪ upair x x = t from ext fun z => by
      rw [mem_singleton_union]; exact ⟨fun h => h.elim id (· ▸ hx), .inl⟩]
    exact ⟨m, hm, h1, h2⟩
  · have h3 : ∀ {t k}, x ∉ t → Equ t k → Equ (t ∪ upair x x) (succ k) := fun {t k} hx h => by
      rw [succ_eq_union]
      refine h.union (equ_singleton x k) (fun z hz h => ?_) fun z hz h => ?_
      · rw [mem_upair, or_self] at h; exact hx (h ▸ hz)
      · rw [mem_upair, or_self] at h; exact mem_irrefl k (h ▸ hz)
    refine ⟨succ m, succ_mem_omega hm, h3 hx h1, ?_⟩
    rw [addN_succ, show s ∪ (t ∪ upair x x) = (s ∪ t) ∪ upair x x from
      ext fun z => by simp [or_assoc] ]
    exact h3 (fun h => (mem_union.1 h).elim (hd x (mem_singleton_union.2 (.inr rfl))) hx) h2

theorem exists_equ (ht : IsFin t) : ∃ m, m ∈ (omega : V) ∧ Equ t m := by
  obtain ⟨m, hm, h, -⟩ := equ_union_addN (.refl ∅) ht fun z _ => notMem_empty z
  exact ⟨m, hm, h⟩

theorem prod_union (s t x : V) : prod s (t ∪ x) = prod s t ∪ prod s x := ext fun z => by
  simp only [mem_union, mem_prod]
  constructor
  · rintro ⟨a, b, ha, hb | hb, rfl⟩
    exacts [.inl ⟨a, b, ha, hb, rfl⟩, .inr ⟨a, b, ha, hb, rfl⟩]
  · rintro (⟨a, b, ha, hb, rfl⟩ | ⟨a, b, ha, hb, rfl⟩)
    exacts [⟨a, b, ha, .inl hb, rfl⟩, ⟨a, b, ha, .inr hb, rfl⟩]

theorem equ_prod_singleton (s x : V) : Equ (prod s (upair x x)) s := by
  constructor
  · refine leC_of (F := pfst) (fun z hz => ?_) fun z w hz hw h => ?_
    · obtain ⟨a, b, ha, -, rfl⟩ := mem_prod.1 hz; rwa [pfst_opair]
    · obtain ⟨a, b, -, hb, rfl⟩ := mem_prod.1 hz
      obtain ⟨a', b', -, hb', rfl⟩ := mem_prod.1 hw
      rw [mem_upair, or_self] at hb hb'
      rw [pfst_opair, pfst_opair] at h; rw [h, hb, hb']
  · exact leC_of (F := fun a => opair a x) (fun a ha => opair_mem_prod.2 ⟨ha, by simp⟩)
      fun a b _ _ h => (opair_inj.1 h).1

/-- The size of a product of finite sets. -/
theorem equ_prod_mulN (hk : k ∈ (omega : V)) (hs : Equ s k) (hsf : IsFin s) (ht : IsFin t) :
    ∃ m, m ∈ (omega : V) ∧ Equ t m ∧ Equ (prod s t) (mulN k m) := by
  refine fins_induction (X := t) (P := fun t =>
    ∃ m, m ∈ (omega : V) ∧ Equ t m ∧ Equ (prod s t) (mulN k m)) ⟨∅, empty_mem_omega, .refl _, ?_⟩
      (fun t x _ _ ⟨m, hm, h1, h2⟩ => ?_) ht
  · rw [mulN_zero, show prod s ∅ = ∅ from ext fun z => by simp [mem_prod] ]; exact .refl _
  · by_cases hx : x ∈ t
    · rw [show t ∪ upair x x = t from ext fun z => by
        rw [mem_singleton_union]; exact ⟨fun h => h.elim id (· ▸ hx), .inl⟩]
      exact ⟨m, hm, h1, h2⟩
    · have hd : ∀ z, z ∈ t → z ∉ upair x x := fun z hz h => by
        rw [mem_upair, or_self] at h; exact hx (h ▸ hz)
      have hm' : Equ (t ∪ upair x x) (succ m) := by
        rw [succ_eq_union]
        exact h1.union (equ_singleton x m) hd fun z hz h => by
          rw [mem_upair, or_self] at h; exact mem_irrefl m (h ▸ hz)
      refine ⟨succ m, succ_mem_omega hm, hm', ?_⟩
      have h3 := (equ_prod_singleton s x).trans hs
      obtain ⟨n, hn, h4, h5⟩ := equ_union_addN h2 (hsf.prod (isFin_singleton x))
        fun z hz hz' => by
          obtain ⟨a, b, -, hb, rfl⟩ := mem_prod.1 hz
          exact hd b (opair_mem_prod.1 hz').2 hb
      obtain rfl := eq_of_equ hn hk (h4.symm.trans h3)
      rwa [prod_union, mulN_succ _ hm]

end Finite

/-! ### The size in an ordered field -/

section Count

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- The function `c` gives the sizes of the finite sets of `V` in the ordered field `K`. -/
structure IsCount (c : V → K) : Prop where
  empty : c ∅ = 0
  singleton : ∀ x, c (upair x x) = 1
  union : ∀ {s t}, IsFin s → IsFin t → (∀ z, z ∈ t → z ∉ s) → c (s ∪ t) = c s + c t
  prod : ∀ {s t}, IsFin s → IsFin t → c (prod s t) = c s * c t
  le_iff : ∀ {s t}, IsFin s → IsFin t → (c s ≤ c t ↔ s ≼ᶜ t)

end Count

variable (V) in
/-- **The size of the finite sets of `V`** in an ordered field. -/
theorem exists_isCount : ∃ (K : Type u) (_ : Field K) (_ : LinearOrder K)
    (_ : IsStrictOrderedRing K) (c : V → K), IsCount c := by
  classical
  obtain ⟨K, _, _, _, ι, hι, hι0⟩ := exists_orderedField (NatOf V)
    (fun _ _ h => NatOf.eq_zero_of_add h) NatOf.exists_add
  let c : V → K := fun s => if h : ∃ m, m ∈ (omega : V) ∧ Equ s m then
    ι (⟨h.choose, h.choose_spec.1⟩ : NatOf V) else 0
  have hc : ∀ {s m}, (hm : m ∈ (omega : V)) → Equ s m → c s = ι (⟨m, hm⟩ : NatOf V) :=
      fun {s m} hm h => by
    have h1 : ∃ m, m ∈ (omega : V) ∧ Equ s m := ⟨m, hm, h⟩
    have h2 := eq_of_equ h1.choose_spec.1 hm (h1.choose_spec.2.symm.trans h)
    exact (dite_eq_left h1).trans (congrArg ι (Subtype.ext h2))
  have hle : ∀ {a b : NatOf V}, ι a ≤ ι b ↔ a.1 ≼ᶜ b.1 := fun {a b} => by
    obtain ⟨d, h | h⟩ := NatOf.exists_add a b
    · subst h
      refine ⟨fun _ => leC_of_subset (subset_addN _ _), fun _ => ?_⟩
      rw [map_add]; exact le_add_of_nonneg_right (hι0 d)
    · subst h
      by_cases hd : d = 0
      · rw [hd, add_zero]; exact ⟨fun _ => .refl _, fun _ => le_rfl⟩
      · refine ⟨fun h => ?_, fun h => ?_⟩
        · rw [map_add] at h
          exact (hd (hι ((le_antisymm (by simpa using h) (hι0 d)).trans (map_zero ι).symm))).elim
        · refine (not_succ_leC b.2 (LeC.trans (leC_of_subset ?_) h)).elim
          have h1 : ∃ j, j ∈ (omega : V) ∧ d.1 = succ j := (omega_cases d.2).resolve_left
            fun h => hd (Subtype.ext h)
          obtain ⟨j, hj', hj⟩ := h1
          change succ b.1 ⊆ addN b.1 d.1
          rw [hj, addN_succ]
          have h2 := isOrd_of_mem_omega (addN_mem b.2 hj')
          have h3 := ((isOrd_of_mem_omega b.2).subset_iff h2).1 (subset_addN _ _)
          exact fun z hz => mem_succ.2 ((mem_succ.1 hz).elim (fun h => .inl (subset_addN _ _ _ h))
            fun h => h ▸ h3)
  have hadd : ∀ a b : NatOf V, ι (a + b) = ι a + ι b := map_add ι
  have hmul : ∀ a b : NatOf V, ι (a * b) = ι a * ι b := map_mul ι
  refine ⟨K, inferInstance, inferInstance, inferInstance, c, ?_, fun x => ?_,
    fun {s t} hs ht hd => ?_, fun {s t} hs ht => ?_, fun {s t} hs ht => ?_⟩
  · exact (hc empty_mem_omega (.refl _)).trans (map_zero ι)
  · refine (hc (succ_mem_omega empty_mem_omega) ?_).trans (map_one ι)
    rw [succ_eq_union, show (∅ : V) ∪ upair ∅ ∅ = upair ∅ ∅ from ext fun z => by simp]
    exact equ_singleton x ∅
  · obtain ⟨k, hk, h1⟩ := exists_equ hs
    obtain ⟨m, hm, h2, h3⟩ := equ_union_addN h1 ht hd
    rw [hc hk h1, hc hm h2, hc (addN_mem hk hm) h3]
    exact hadd ⟨k, hk⟩ ⟨m, hm⟩
  · obtain ⟨k, hk, h1⟩ := exists_equ hs
    obtain ⟨m, hm, h2, h3⟩ := equ_prod_mulN hk h1 hs ht
    rw [hc hk h1, hc hm h2, hc (mulN_mem hk hm) h3]
    exact hmul ⟨k, hk⟩ ⟨m, hm⟩
  · obtain ⟨k, hk, h1⟩ := exists_equ hs
    obtain ⟨m, hm, h2⟩ := exists_equ ht
    rw [hc hk h1, hc hm h2]
    refine (hle (a := ⟨k, hk⟩) (b := ⟨m, hm⟩)).trans ?_
    exact ⟨fun h => h1.1.trans (h.trans h2.2), fun h => h1.2.trans (h.trans h2.1)⟩

end SetModel
