module

public import Larson2012.Basic.SetTheory.DefinableInAttr
public import Larson2012.Basic.SetTheory.ElementarySubmodelDefs
public import Larson2012.Basic.SetTheory.SeqClosure
public meta import Larson2012.Basic.SetTheory.DefinableInAttr

/-!
# Definability inside a set, and the Tarski-Vaught criterion

`IsElemSub X M` speaks about all formulas of the model `V`, and `V` can have formulas that are not
formulas of the language of set theory. So the predicates that are defined in `(M, ∈)` by a formula
of `V` need a calculus of their own.

* `isElemSub_of_exists`: the Tarski-Vaught criterion.
* `DefP M X P`: on the set `M`, the predicate `P` is defined in `(M, ∈)` by a formula of `V` with a
  parameter in `X`. `DefF M X F`: the operation `F` on `M` has a graph of this kind.
* `prove_in` proves such statements, for `M = V_l` and `X ≺ V_l`, where `l` is a limit ordinal.
* `IsElemSub.exists_mem`, `IsElemSub.app_mem_of_defF`: a set `X ≺ V_l` contains a witness for each
  definable property that has one in `V_l`, and it is closed under definable operations.
-/

@[expose] public section

open FirstOrder FirstOrder.Language Larson2012

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ} {M X l : V}

/-! ### The Tarski-Vaught criterion -/

/-- An elementary submodel contains a witness for each formula, with parameters in it, that has a
witness. -/
theorem _root_.Larson2012.IsElemSub.exists_snoc (hX : IsElemSub X M) {c s x : V}
    (hc : c ∈ Vs (omega : V)) (hs : s ∈ FinSeq X) (hx : x ∈ M) (h : snoc s x ∈ Sat M c) :
    ∃ y, y ∈ X ∧ snoc s y ∈ Sat M c := by
  have h0 : ∀ {k : V}, k ∈ (omega : V) → k ∈ Vs (omega : V) := ord_mem_Vs isLim_omega
  have hp : ∀ {x y : V}, x ∈ Vs omega → y ∈ Vs omega → opair x y ∈ Vs omega :=
    opair_mem_Vs isLim_omega
  have h1 := empty_mem_omega (V := V)
  have h2 := succ_mem_omega (succ_mem_omega h1)
  have hsM := FinSeq_subset hX.1 s hs
  -- the negation of `c`, and its universal quantification
  let c' : V := opair (succ (succ (succ ∅))) (opair (succ (succ ∅)) (opair c ∅))
  have hc' : c' ∈ Vs (omega : V) := hp (h0 (succ_mem_omega h2)) (hp (h0 h2) (hp hc (h0 h1)))
  by_contra hcon
  push Not at hcon
  have h3 : s ∈ Sat X c' := (mem_Sat_all hs).2 fun y hy => by
    have hs' := snoc_mem_FinSeq hs hy
    exact (mem_Sat_imp hs').2 fun h' => (hcon y hy ((hX.2.2 c hc _ hs').1 h')).elim
  have h4 := (mem_Sat_all hsM).1 ((hX.2.2 c' hc' s hs).1 h3) x hx
  have hs' := snoc_mem_FinSeq hsM hx
  exact not_mem_Sat_empty hs' ((mem_Sat_imp hs').1 h4 h)

/-- **The Tarski-Vaught criterion.** A nonempty subset of `M` is an elementary submodel if it
contains a witness for each formula, with parameters in it, that has a witness in `M`. -/
theorem isElemSub_of_exists (hXM : X ⊆ M) (h0 : X ≠ ∅)
    (h : ∀ c, c ∈ Vs (omega : V) → ∀ s, s ∈ FinSeq X → ∀ x, x ∈ M → snoc s x ∈ Sat M c →
      ∃ y, y ∈ X ∧ snoc s y ∈ Sat M c) : IsElemSub X M := by
  refine ⟨hXM, h0, fun c => ?_⟩
  have h1 : ∀ {t a : V}, opair t a ∈ Vs (omega : V) → a ∈ Vs (omega : V) := fun h' => by
    have hT := isTrans_Vs (isOrd_omega (V := V))
    exact hT _ (hT _ h' _ (mem_upair.2 (.inr rfl))) _ (mem_upair.2 (.inr rfl))
  have h2 : ∀ {t a : V}, opair t a ∈ Vs (omega : V) → t ∈ Vs (omega : V) := fun h' => by
    have hT := isTrans_Vs (isOrd_omega (V := V))
    exact hT _ (hT _ h' _ (mem_upair.2 (.inr rfl))) _ (mem_upair.2 (.inl rfl))
  refine tc_induction (P := fun c => c ∈ Vs (omega : V) → ∀ s, s ∈ FinSeq X →
    (s ∈ Sat X c ↔ s ∈ Sat M c)) (fun c ih hc s hs => ?_) c
  have hsM := FinSeq_subset hXM s hs
  by_cases h3 : ∃ i j, c = opair ∅ (opair i j)
  · obtain ⟨i, j, rfl⟩ := h3
    rw [mem_Sat_eq hs, mem_Sat_eq hsM]
  by_cases h4 : ∃ i j, c = opair (succ ∅) (opair i j)
  · obtain ⟨i, j, rfl⟩ := h4
    rw [mem_Sat_mem hs, mem_Sat_mem hsM]
  by_cases h5 : ∃ a b, c = opair (succ (succ ∅)) (opair a b)
  · obtain ⟨a, b, rfl⟩ := h5
    rw [mem_Sat_imp hs, mem_Sat_imp hsM, ih a mem_tc_opair_left (h2 (h1 hc)) s hs,
      ih b mem_tc_opair_right (h1 (h1 hc)) s hs]
  by_cases h6 : ∃ a, c = opair (succ (succ (succ ∅))) a
  · obtain ⟨a, rfl⟩ := h6
    have ha := h1 hc
    rw [mem_Sat_all hs, mem_Sat_all hsM]
    refine ⟨fun h7 x hx => ?_, fun h7 x hx =>
      (ih a mem_tc_opair ha _ (snoc_mem_FinSeq hs hx)).2 (h7 x (hXM x hx))⟩
    by_contra h8
    have h0 : ∀ {k : V}, k ∈ (omega : V) → k ∈ Vs (omega : V) := ord_mem_Vs isLim_omega
    have h9 := empty_mem_omega (V := V)
    have hsx := snoc_mem_FinSeq hsM hx
    obtain ⟨y, hy, h10⟩ := h (opair (succ (succ ∅)) (opair a ∅))
      (opair_mem_Vs isLim_omega (h0 (succ_mem_omega (succ_mem_omega h9)))
        (opair_mem_Vs isLim_omega ha (h0 h9))) s hs x hx
      ((mem_Sat_imp hsx).2 fun h' => (h8 h').elim)
    have hsy := snoc_mem_FinSeq hsM (hXM y hy)
    exact not_mem_Sat_empty hsy ((mem_Sat_imp hsy).1 h10
      ((ih a mem_tc_opair ha _ (snoc_mem_FinSeq hs hy)).1 (h7 y hy)))
  · have h7 : ∀ {N : V}, s ∉ Sat N c := fun {N} h' => by
      rw [Sat, recT_eq, mem_sep] at h'
      rcases h'.2 with ⟨i, j, h', -⟩ | ⟨i, j, h', -⟩ | ⟨a, b, h', -⟩ | ⟨a, h', -⟩
      · exact h3 ⟨i, j, h'⟩
      · exact h4 ⟨i, j, h'⟩
      · exact h5 ⟨a, b, h'⟩
      · exact h6 ⟨a, h'⟩
    exact iff_of_false h7 h7

/-! ### Finite tuples of variables -/

/-- The finite sequence `t`, followed by the values `v 0, …, v (n - 1)`. -/
noncomputable def sqf (t : V) : ∀ {n : ℕ}, (Fin n → V) → V
  | 0, _ => t
  | n + 1, v => snoc (sqf t fun i : Fin n => v i.castSucc) (v (Fin.last n))

/-- The `k`-th successor of `m`. -/
noncomputable def shf (m : V) : ℕ → V
  | 0 => m
  | k + 1 => succ (shf m k)

theorem shf_mem_omega {m : V} (hm : m ∈ (omega : V)) : ∀ k, shf m k ∈ (omega : V)
  | 0 => hm
  | k + 1 => succ_mem_omega (shf_mem_omega hm k)

theorem shf_mem_shf (m : V) : ∀ {i k : ℕ}, i < k → shf m i ∈ shf m k
  | _, _ + 1, h => mem_succ.2 ((Nat.lt_succ_iff_lt_or_eq.1 h).imp (shf_mem_shf m) fun h =>
    congrArg (shf m) h)

theorem isFunc_sqf {t m : V} (ht : IsFunc t m M) : ∀ {n : ℕ} {v : Fin n → V}, (∀ i, v i ∈ M) →
    IsFunc (sqf t v) (shf m n) M
  | 0, _, _ => ht
  | _ + 1, _, h => isFunc_snoc (isFunc_sqf ht fun i => h i.castSucc) (h _)

theorem app_sqf {t m : V} (ht : IsFunc t m M) : ∀ {n : ℕ} {v : Fin n → V}, (∀ i, v i ∈ M) →
    ∀ i : Fin n, app (sqf t v) (shf m i) = v i
  | n + 1, v, h, i => by
    refine Fin.lastCases ?_ (fun i => ?_) i
    · exact app_snoc_last (isFunc_sqf ht fun i => h i.castSucc) (h _)
    · exact (app_snoc_of_mem (isFunc_sqf ht fun i => h i.castSucc) (h _)
        (shf_mem_shf m i.isLt)).trans (app_sqf ht (fun i => h i.castSucc) i)

theorem sqf_snoc (t : V) (v : Fin n → V) (x : V) :
    sqf t (Fin.snoc v x : Fin (n + 1) → V) = snoc (sqf t v) x := by simp [sqf]

/-- On the tuples of elements of `M` that satisfy `A`, the predicate `P` is defined in `(M, ∈)` by a
formula of the model. The formula can depend on the length `m` of a sequence `t` of further
values. -/
def TupOn (M : V) (A P : (Fin n → V) → Prop) : Prop :=
  ∀ m, m ∈ (omega : V) → ∃ c, c ∈ Vs (omega : V) ∧ ∀ t, IsFunc t m M → ∀ v : Fin n → V,
    (∀ i, v i ∈ M) → A v → (sqf t v ∈ Sat M c ↔ P v)

namespace TupOn

variable {A P Q : (Fin n → V) → Prop}

private theorem nat_mem {k : V} (hk : k ∈ (omega : V)) : k ∈ Vs (omega : V) :=
  ord_mem_Vs isLim_omega hk

private theorem one_mem : (succ ∅ : V) ∈ (omega : V) := succ_mem_omega empty_mem_omega

theorem congr (h : TupOn M A P) (h' : ∀ v : Fin n → V, (∀ i, v i ∈ M) → A v → (Q v ↔ P v)) :
    TupOn M A Q := fun m hm => by
  obtain ⟨c, hc, h⟩ := h m hm
  exact ⟨c, hc, fun t ht v hv hA => (h t ht v hv hA).trans (h' v hv hA).symm⟩

theorem eq (i j : Fin n) : TupOn M A fun v => v i = v j := fun m hm =>
  ⟨opair ∅ (opair (shf m i) (shf m j)), opair_mem_Vs isLim_omega (nat_mem empty_mem_omega)
    (opair_mem_Vs isLim_omega (nat_mem (shf_mem_omega hm i)) (nat_mem (shf_mem_omega hm j))),
    fun t ht v hv _ => by
      rw [mem_Sat_eq (mem_FinSeq.2 ⟨_, shf_mem_omega hm n, isFunc_sqf ht hv⟩), app_sqf ht hv,
        app_sqf ht hv]⟩

theorem mem (i j : Fin n) : TupOn M A fun v => v i ∈ v j := fun m hm =>
  ⟨opair (succ ∅) (opair (shf m i) (shf m j)), opair_mem_Vs isLim_omega (nat_mem one_mem)
    (opair_mem_Vs isLim_omega (nat_mem (shf_mem_omega hm i)) (nat_mem (shf_mem_omega hm j))),
    fun t ht v hv _ => by
      rw [mem_Sat_mem (mem_FinSeq.2 ⟨_, shf_mem_omega hm n, isFunc_sqf ht hv⟩), app_sqf ht hv,
        app_sqf ht hv]⟩

theorem false : TupOn M A fun _ => False := fun _ hm =>
  ⟨∅, nat_mem empty_mem_omega, fun _ ht _ hv _ => iff_of_false
    (not_mem_Sat_empty (mem_FinSeq.2 ⟨_, shf_mem_omega hm n, isFunc_sqf ht hv⟩)) id⟩

theorem imp (hP : TupOn M A P) (hQ : TupOn M A Q) : TupOn M A fun v => P v → Q v := fun m hm => by
  obtain ⟨c, hc, h⟩ := hP m hm
  obtain ⟨d, hd, h'⟩ := hQ m hm
  refine ⟨opair (succ (succ ∅)) (opair c d), opair_mem_Vs isLim_omega
    (nat_mem (succ_mem_omega one_mem)) (opair_mem_Vs isLim_omega hc hd), fun t ht v hv hA => ?_⟩
  rw [mem_Sat_imp (mem_FinSeq.2 ⟨_, shf_mem_omega hm n, isFunc_sqf ht hv⟩), h t ht v hv hA,
    h' t ht v hv hA]

theorem not (hP : TupOn M A P) : TupOn M A fun v => ¬ P v := hP.imp false

theorem and (hP : TupOn M A P) (hQ : TupOn M A Q) : TupOn M A fun v => P v ∧ Q v :=
  (hP.imp hQ.not).not.congr fun _ _ _ => by tauto

/-- A conjunction, where the first part can be used to define the second one. -/
theorem and_of (hP : TupOn M A P) (hQ : TupOn M (fun v => A v ∧ P v) Q) :
    TupOn M A fun v => P v ∧ Q v := fun m hm => by
  obtain ⟨c, hc, h⟩ := hP m hm
  obtain ⟨d, hd, h'⟩ := hQ m hm
  have h2 := succ_mem_omega (one_mem (V := V))
  have hp : ∀ {x y : V}, x ∈ Vs omega → y ∈ Vs omega → opair x y ∈ Vs omega :=
    opair_mem_Vs isLim_omega
  refine ⟨opair (succ (succ ∅)) (opair (opair (succ (succ ∅)) (opair c (opair (succ (succ ∅))
    (opair d ∅)))) ∅), hp (nat_mem h2) (hp (hp (nat_mem h2) (hp hc (hp (nat_mem h2)
      (hp hd (nat_mem empty_mem_omega))))) (nat_mem empty_mem_omega)), fun t ht v hv hA => ?_⟩
  have hs := mem_FinSeq.2 ⟨_, shf_mem_omega hm n, isFunc_sqf ht hv⟩
  have h3 := not_mem_Sat_empty hs
  rw [mem_Sat_imp hs, mem_Sat_imp hs, mem_Sat_imp hs, h t ht v hv hA]
  by_cases hPv : P v
  · rw [h' t ht v hv ⟨hA, hPv⟩]; tauto
  · tauto

theorem or (hP : TupOn M A P) (hQ : TupOn M A Q) : TupOn M A fun v => P v ∨ Q v :=
  (hP.not.imp hQ).congr fun _ _ _ => by tauto

theorem iff (hP : TupOn M A P) (hQ : TupOn M A Q) : TupOn M A fun v => P v ↔ Q v :=
  ((hP.imp hQ).and (hQ.imp hP)).congr fun _ _ _ => by tauto

theorem all {Q : (Fin n → V) → V → Prop}
    (h : TupOn M (fun w : Fin (n + 1) → V => A (Fin.init w))
      fun w => Q (Fin.init w) (w (Fin.last n))) :
    TupOn M A fun v => ∀ x, x ∈ M → Q v x := fun m hm => by
  obtain ⟨c, hc, h⟩ := h m hm
  refine ⟨opair (succ (succ (succ ∅))) c, opair_mem_Vs isLim_omega
    (nat_mem (succ_mem_omega (succ_mem_omega one_mem))) hc, fun t ht v hv hA => ?_⟩
  rw [mem_Sat_all (mem_FinSeq.2 ⟨_, shf_mem_omega hm n, isFunc_sqf ht hv⟩)]
  refine forall_congr' fun x => forall_congr' fun hx => ?_
  rw [← sqf_snoc, h t ht (Fin.snoc v x) (Fin.lastCases (by simpa using hx)
    fun i => by simpa using hv i) (by simpa using hA)]
  simp

theorem ex {Q : (Fin n → V) → V → Prop}
    (h : TupOn M (fun w : Fin (n + 1) → V => A (Fin.init w))
      fun w => Q (Fin.init w) (w (Fin.last n))) :
    TupOn M A fun v => ∃ x, x ∈ M ∧ Q v x :=
  (TupOn.all (Q := fun v x => ¬ Q v x) h.not).not.congr fun _ _ _ => by push Not; rfl

theorem upair (hM : IsTrans M) (i j k : Fin n) :
    TupOn M A fun v => v i = SetModel.upair (v j) (v k) := by
  refine (TupOn.all (Q := fun v y => y ∈ v i ↔ y = v j ∨ y = v k)
    (iff (mem (Fin.last n) i.castSucc) (or (eq (Fin.last n) j.castSucc)
      (eq (Fin.last n) k.castSucc)))).congr fun v hv _ => ?_
  refine ⟨fun h y _ => by rw [h, mem_upair], fun h => ext fun y => ?_⟩
  by_cases hy : y ∈ M
  · rw [h y hy, mem_upair]
  · refine iff_of_false (fun h' => hy (hM _ (hv i) y h')) fun h' => hy ?_
    rcases mem_upair.1 h' with rfl | rfl
    · exact hv j
    · exact hv k

theorem opair (hM : IsTrans M) (i j k : Fin n) :
    TupOn M A fun v => v i = SetModel.opair (v j) (v k) := by
  refine (TupOn.ex (Q := fun v s => ∃ d, d ∈ M ∧ (s = SetModel.upair (v j) (v j) ∧
    d = SetModel.upair (v j) (v k)) ∧ v i = SetModel.upair s d)
    (TupOn.ex (Q := fun w d => (w (Fin.last n) = SetModel.upair (w j.castSucc) (w j.castSucc) ∧
      d = SetModel.upair (w j.castSucc) (w k.castSucc)) ∧
        w i.castSucc = SetModel.upair (w (Fin.last n)) d)
      (((TupOn.upair hM (Fin.last n).castSucc j.castSucc.castSucc j.castSucc.castSucc).and
        (TupOn.upair hM (Fin.last (n + 1)) j.castSucc.castSucc k.castSucc.castSucc)).and
          (TupOn.upair hM i.castSucc.castSucc (Fin.last n).castSucc (Fin.last (n + 1)))))).congr
    fun v hv _ => ⟨fun h => ?_, ?_⟩
  · have h1 : ∀ y, y ∈ v i → y ∈ M := hM _ (hv i)
    exact ⟨_, h1 _ (by rw [h, SetModel.opair, mem_upair]; exact .inl rfl), _,
      h1 _ (by rw [h, SetModel.opair, mem_upair]; exact .inr rfl), ⟨rfl, rfl⟩, h⟩
  · rintro ⟨s, -, d, -, ⟨rfl, rfl⟩, h⟩
    exact h

end TupOn

/-- A definable property of the elements of an elementary submodel that has a witness has one in the
submodel. -/
theorem _root_.Larson2012.IsElemSub.exists_tup (hX : IsElemSub X M) {A : (Fin (n + 1) → V) → Prop}
    {Q : (Fin n → V) → V → Prop} (h : TupOn M A fun w => Q (Fin.init w) (w (Fin.last n)))
    {v : Fin n → V} (hv : ∀ i, v i ∈ X) (hA : ∀ x, A (Fin.snoc v x)) (h' : ∃ x, x ∈ M ∧ Q v x) :
    ∃ x, x ∈ X ∧ Q v x := by
  obtain ⟨x, hx, h'⟩ := h'
  obtain ⟨c, hc, h⟩ := h ∅ empty_mem_omega
  have h0 : ∀ {N : V}, IsFunc ∅ ∅ N :=
    ⟨fun _ h => (notMem_empty _ h).elim, fun _ h => (notMem_empty _ h).elim⟩
  have h1 : ∀ x, x ∈ M → (snoc (sqf ∅ v) x ∈ Sat M c ↔ Q v x) := fun x hx => by
    rw [← sqf_snoc, h ∅ h0 _ (Fin.lastCases (by simpa using hx) fun i => by
      simpa using hX.1 _ (hv i)) (hA x)]
    simp
  obtain ⟨y, hy, h2⟩ := hX.exists_snoc hc
    (mem_FinSeq.2 ⟨_, shf_mem_omega empty_mem_omega n, isFunc_sqf h0 hv⟩) hx ((h1 x hx).2 h')
  exact ⟨y, hy, (h1 y (hX.1 y hy)).1 h2⟩

/-! ### Predicates and operations defined with a parameter -/

/-- The predicate `P` on `M` is defined in `(M, ∈)` by a formula of the model with the parameter
`r`. -/
def DefAt (M r : V) (P : V → Prop) : Prop :=
  ∀ m, m ∈ (omega : V) → ∃ c, c ∈ Vs (omega : V) ∧ ∀ t, IsFunc t m M → ∀ z, z ∈ M →
    (snoc (snoc t r) z ∈ Sat M c ↔ P z)

/-- The predicate `P` on `M` is defined in `(M, ∈)` by a formula of the model with a parameter in
`X`. -/
def DefP (M X : V) (P : V → Prop) : Prop := ∃ r, r ∈ X ∧ DefAt M r P

/-- The operation `F` maps `M` to `M`, and its graph is defined in `(M, ∈)` by a formula of the
model with a parameter in `X`. -/
def DefF (M X : V) (F : V → V) : Prop :=
  (∀ z, z ∈ M → F z ∈ M) ∧ DefP M X fun p => psnd p = F (pfst p)

theorem defAt_iff {r : V} (hr : r ∈ M) {P : V → Prop} : DefAt M r P ↔
    TupOn M (fun v : Fin 2 → V => v 0 = r) fun v => P (v 1) := by
  refine forall_congr' fun m => forall_congr' fun hm => exists_congr fun c =>
    and_congr_right fun _ => forall_congr' fun t => forall_congr' fun ht =>
      ⟨fun h v hv h0 => ?_, fun h z hz => ?_⟩
  · have := h (v 1) (hv 1)
    rw [← h0] at this
    exact this
  · have := h ![r, z] (fun i => by fin_cases i <;> assumption) rfl
    exact this

/-- A predicate that is defined with the parameter `r`, at a variable `v j` of a tuple, when another
variable is `r`. -/
theorem DefAt.tupOn {r : V} {P : V → Prop} (h : DefAt M r P) {A : (Fin n → V) → Prop}
    (i j : Fin n) (hA : ∀ v, A v → v i = r) : TupOn M A fun v => P (v j) := by
  have h1 : TupOn M (fun w : Fin (n + 2) → V => (A (Fin.init (Fin.init w)) ∧
      w (Fin.last n).castSucc = w i.castSucc.castSucc) ∧
        w (Fin.last (n + 1)) = w j.castSucc.castSucc) fun w => P (w (Fin.last (n + 1))) := by
    intro m hm
    obtain ⟨c, hc, h⟩ := h (shf m n) (shf_mem_omega hm n)
    refine ⟨c, hc, fun t ht w hw hA' => ?_⟩
    have h2 : w (Fin.last n).castSucc = r := hA'.1.2.trans (hA _ hA'.1.1)
    have h3 := h (sqf t fun i : Fin n => w i.castSucc.castSucc)
      (isFunc_sqf ht fun i => hw i.castSucc.castSucc) (w (Fin.last (n + 1))) (hw _)
    rw [← h2] at h3
    exact h3
  refine (TupOn.ex (Q := fun v a => a = v i ∧ ∃ b, b ∈ M ∧ (b = v j ∧ P b)) ?_).congr
    fun v hv _ => ⟨fun h => ⟨v i, hv i, rfl, v j, hv j, rfl, h⟩, ?_⟩
  · refine (TupOn.eq (Fin.last n) i.castSucc).and_of (TupOn.ex
      (Q := fun w b => b = w j.castSucc ∧ P b) ?_)
    exact (TupOn.eq (Fin.last (n + 1)) j.castSucc.castSucc).and_of h1
  · rintro ⟨a, -, -, b, -, rfl, h⟩
    exact h

section Calculus

variable (hl : IsLim l) (hX : IsElemSub X (Vs l)) {P Q : V → Prop} {F G : V → V}

/-- An elementary submodel of `V_l` is closed under pairs. -/
theorem _root_.Larson2012.IsElemSub.opair_mem (hl : IsLim l) (hX : IsElemSub X (Vs l)) {x y : V}
    (hx : x ∈ X) (hy : y ∈ X) : opair x y ∈ X := by
  obtain ⟨z, hz, h⟩ := hX.exists_tup (n := 2) (A := fun _ => True)
    (Q := fun v z => z = opair (v 0) (v 1))
    (TupOn.opair (isTrans_Vs hl.1) (Fin.last 2) (0 : Fin 2).castSucc (1 : Fin 2).castSucc)
    (v := ![x, y]) (fun i => by fin_cases i <;> assumption) (fun _ => trivial)
    ⟨_, opair_mem_Vs hl (hX.1 x hx) (hX.1 y hy), rfl⟩
  exact h ▸ hz

/-- The parameter of a definition can be replaced by a pair that contains it. -/
theorem DefAt.lift (hl : IsLim l) {p q r : V} (hr : r ∈ Vs l) (h : DefAt (Vs l) p P)
    (h' : r = opair p q ∨ r = opair q p) : DefAt (Vs l) r P := by
  have hM := isTrans_Vs hl.1
  have h1 : p ∈ Vs l ∧ q ∈ Vs l := by
    have h2 : ∀ {a b : V}, opair a b ∈ Vs l → a ∈ Vs l ∧ b ∈ Vs l := fun h =>
      ⟨hM _ (hM _ h _ (mem_upair.2 (.inr rfl))) _ (mem_upair.2 (.inl rfl)),
        hM _ (hM _ h _ (mem_upair.2 (.inr rfl))) _ (mem_upair.2 (.inr rfl))⟩
    rcases h' with rfl | rfl
    · exact h2 hr
    · exact (h2 hr).symm
  rw [defAt_iff hr]
  -- the two components `a`, `b` of `r`
  rcases h' with rfl | rfl
  · refine (TupOn.ex (Q := fun v a => ∃ b, b ∈ Vs l ∧ (v 0 = opair a b ∧ P (v 1)))
      (TupOn.ex (Q := fun w b => w 0 = opair (w (Fin.last 2)) b ∧ P (w 1))
        ((TupOn.opair hM (0 : Fin 4) 2 3).and_of
          (h.tupOn (2 : Fin 4) 1 fun w hw => ?_)))).congr
        fun v _ hv => ⟨fun h => ⟨p, h1.1, q, h1.2, hv, h⟩, fun ⟨_, _, _, _, _, h⟩ => h⟩
    exact (opair_inj.1 (hw.2.symm.trans hw.1)).1
  · refine (TupOn.ex (Q := fun v a => ∃ b, b ∈ Vs l ∧ (v 0 = opair a b ∧ P (v 1)))
      (TupOn.ex (Q := fun w b => w 0 = opair (w (Fin.last 2)) b ∧ P (w 1))
        ((TupOn.opair hM (0 : Fin 4) 2 3).and_of
          (h.tupOn (3 : Fin 4) 1 fun w hw => ?_)))).congr
        fun v _ hv => ⟨fun h => ⟨q, h1.2, p, h1.1, hv, h⟩, fun ⟨_, _, _, _, _, h⟩ => h⟩
    exact (opair_inj.1 (hw.2.symm.trans hw.1)).2

include hl hX

/-- Two definitions have a common parameter. -/
theorem DefP.common (hP : DefP (Vs l) X P) (hQ : DefP (Vs l) X Q) :
    ∃ r, r ∈ X ∧ DefAt (Vs l) r P ∧ DefAt (Vs l) r Q := by
  obtain ⟨p, hp, h1⟩ := hP
  obtain ⟨q, hq, h2⟩ := hQ
  have h3 := hX.opair_mem hl hp hq
  exact ⟨_, h3, h1.lift hl (hX.1 _ h3) (.inl rfl), h2.lift hl (hX.1 _ h3) (.inr rfl)⟩

omit hl hX in
theorem DefP.congr (hP : DefP M X P) (h : ∀ z, z ∈ M → (Q z ↔ P z)) : DefP M X Q := by
  obtain ⟨r, hr, h1⟩ := hP
  refine ⟨r, hr, fun m hm => ?_⟩
  obtain ⟨c, hc, h1⟩ := h1 m hm
  exact ⟨c, hc, fun t ht z hz => (h1 t ht z hz).trans (h z hz).symm⟩

omit hl hX in
theorem DefF.congr (hF : DefF M X F) (hM : ∀ p, p ∈ M → pfst p ∈ M)
    (h : ∀ z, z ∈ M → G z = F z) : DefF M X G :=
  ⟨fun z hz => h z hz ▸ hF.1 z hz, hF.2.congr fun p hp => by rw [h _ (hM p hp)]⟩

omit hl in
/-- A predicate that a formula with the parameter `r` defines. -/
theorem DefP.of_tupOn {r : V} (hr : r ∈ X)
    (h : TupOn (Vs l) (fun v : Fin 2 → V => v 0 = r) fun v => P (v 1)) : DefP (Vs l) X P :=
  ⟨r, hr, (defAt_iff (hX.1 r hr)).2 h⟩

theorem DefP.imp (hP : DefP (Vs l) X P) (hQ : DefP (Vs l) X Q) :
    DefP (Vs l) X fun z => P z → Q z := by
  obtain ⟨r, hr, h1, h2⟩ := hP.common hl hX hQ
  exact .of_tupOn hX hr
    (((defAt_iff (hX.1 r hr)).1 h1).imp ((defAt_iff (hX.1 r hr)).1 h2))

omit hl in
theorem DefP.not (hP : DefP (Vs l) X P) : DefP (Vs l) X fun z => ¬ P z := by
  obtain ⟨r, hr, h1⟩ := hP
  exact .of_tupOn hX hr ((defAt_iff (hX.1 r hr)).1 h1).not

theorem DefP.and (hP : DefP (Vs l) X P) (hQ : DefP (Vs l) X Q) :
    DefP (Vs l) X fun z => P z ∧ Q z :=
  ((hP.imp hl hX (hQ.not hX)).not hX).congr fun _ _ => by tauto

theorem DefP.or (hP : DefP (Vs l) X P) (hQ : DefP (Vs l) X Q) :
    DefP (Vs l) X fun z => P z ∨ Q z :=
  ((hP.not hX).imp hl hX hQ).congr fun _ _ => by tauto

theorem DefP.iff (hP : DefP (Vs l) X P) (hQ : DefP (Vs l) X Q) :
    DefP (Vs l) X fun z => P z ↔ Q z :=
  ((hP.imp hl hX hQ).and hl hX (hQ.imp hl hX hP)).congr fun _ _ => by tauto

omit hl in
theorem DefP.const (p : Prop) : DefP (Vs l) X fun _ => p := by
  obtain ⟨r, hr⟩ := nonempty_iff.1 hX.2.1
  have h : DefP (Vs l) X fun _ => False := .of_tupOn hX hr .false
  by_cases hp : p
  · exact (h.not hX).congr fun _ _ => by simp [hp]
  · exact h.congr fun _ _ => by simp [hp]

omit hX in
theorem pfst_mem_Vs {z : V} (hz : z ∈ Vs l) : pfst z ∈ Vs l := by
  by_cases h : ∃ a b, z = opair a b
  · obtain ⟨a, b, rfl⟩ := h
    have hM := isTrans_Vs hl.1
    rw [pfst_opair]
    exact hM _ (hM _ hz (upair a a) (by simp [opair])) _ (by simp)
  · rw [pfst_of_ne h]; exact ord_mem_Vs hl (empty_mem_lim hl)

omit hX in
theorem psnd_mem_Vs {z : V} (hz : z ∈ Vs l) : psnd z ∈ Vs l := by
  by_cases h : ∃ a b, z = opair a b
  · obtain ⟨a, b, rfl⟩ := h
    have hM := isTrans_Vs hl.1
    rw [psnd_opair]
    exact hM _ (hM _ hz (upair a b) (by simp [opair])) _ (by simp)
  · rw [psnd_of_ne h]; exact ord_mem_Vs hl (empty_mem_lim hl)

omit hX in
/-- A definable predicate of the pair `⟨v i, v j⟩`. -/
theorem DefAt.tupOn_pair {r : V} (h : DefAt (Vs l) r P)
    {A : (Fin n → V) → Prop} (k i j : Fin n) (hA : ∀ v, A v → v k = r) :
    TupOn (Vs l) A fun v => P (opair (v i) (v j)) := by
  refine (TupOn.ex (Q := fun v p => p = opair (v i) (v j) ∧ P p)
    ((TupOn.opair (isTrans_Vs hl.1) (Fin.last n) i.castSucc j.castSucc).and
      (h.tupOn k.castSucc (Fin.last n) fun w hw => hA _ hw))).congr fun v hv _ =>
    ⟨fun h => ⟨_, opair_mem_Vs hl (hv i) (hv j), rfl, h⟩, ?_⟩
  rintro ⟨p, -, rfl, h⟩
  exact h

omit hX in
/-- The graph of a definable operation, at two variables of a tuple. -/
theorem DefAt.tupOn_graph {r : V} (h : DefAt (Vs l) r fun p => psnd p = F (pfst p))
    {A : (Fin n → V) → Prop} (k i j : Fin n) (hA : ∀ v, A v → v k = r) :
    TupOn (Vs l) A fun v => v j = F (v i) :=
  (h.tupOn_pair hl k i j hA).congr fun v _ _ => by simp

/-- A relation that a formula with the parameter `r` defines, as a predicate of pairs. -/
theorem DefP.of_pair {Q : V → V → Prop} {r : V} (hr : r ∈ X)
    (h : ∀ A : (Fin 4 → V) → Prop, (∀ v, A v → v 0 = r) →
      TupOn (Vs l) A fun v => Q (v 2) (v 3)) :
    DefP (Vs l) X fun p => Q (pfst p) (psnd p) := by
  have hM := isTrans_Vs hl.1
  have h1 : DefP (Vs l) X fun p => ∃ a, a ∈ Vs l ∧ ∃ b, b ∈ Vs l ∧ p = opair a b :=
    .of_tupOn hX hr (.ex (Q := fun v a => ∃ b, b ∈ Vs l ∧ v 1 = opair a b)
      (.ex (Q := fun w b => w 1 = opair (w 2) b) (.opair hM (1 : Fin 4) 2 3)))
  have h2 : DefP (Vs l) X fun p => ∃ a, a ∈ Vs l ∧ ∃ b, b ∈ Vs l ∧ (p = opair a b ∧ Q a b) :=
    .of_tupOn hX hr (.ex (Q := fun v a => ∃ b, b ∈ Vs l ∧ (v 1 = opair a b ∧ Q a b))
      (.ex (Q := fun w b => w 1 = opair (w 2) b ∧ Q (w 2) b)
        (.and (.opair hM (1 : Fin 4) 2 3) (h _ fun _ h => h))))
  refine (h2.or hl hX ((h1.not hX).and hl hX (.const hX (Q ∅ ∅)))).congr fun p hp => ?_
  by_cases h3 : ∃ a b, p = opair a b
  · obtain ⟨a, b, rfl⟩ := h3
    have ha := pfst_mem_Vs hl hp
    have hb := psnd_mem_Vs hl hp
    rw [pfst_opair] at ha
    rw [psnd_opair] at hb
    rw [pfst_opair, psnd_opair]
    refine ⟨fun h => .inl ⟨a, ha, b, hb, rfl, h⟩, ?_⟩
    rintro (⟨a', -, b', -, h, h'⟩ | ⟨h, -⟩)
    · obtain ⟨rfl, rfl⟩ := opair_inj.1 h; exact h'
    · exact (h ⟨a, ha, b, hb, rfl⟩).elim
  · rw [pfst_of_ne h3, psnd_of_ne h3]
    refine ⟨fun h => .inr ⟨fun ⟨a, _, b, _, h'⟩ => h3 ⟨a, b, h'⟩, h⟩, ?_⟩
    rintro (⟨a, -, b, -, h, -⟩ | ⟨-, h⟩)
    · exact (h3 ⟨a, b, h⟩).elim
    · exact h

/-- Composition with a definable operation. -/
theorem DefP.comp (hP : DefP (Vs l) X P) (hF : DefF (Vs l) X F) :
    DefP (Vs l) X fun z => P (F z) := by
  obtain ⟨r, hr, h1, h2⟩ := hP.common hl hX hF.2
  refine .of_tupOn hX hr ((TupOn.ex (Q := fun v y => y = F (v 1) ∧ P y)
    ((h2.tupOn_graph hl (0 : Fin 3) 1 2 fun _ h => h).and
      (h1.tupOn (0 : Fin 3) 2 fun _ h => h))).congr
        fun v hv _ => ⟨fun h => ⟨F (v 1), hF.1 _ (hv 1), rfl, h⟩, ?_⟩)
  rintro ⟨y, -, rfl, h⟩
  exact h

theorem DefP.ex {P : V → V → Prop} (h : DefP (Vs l) X fun z => P (pfst z) (psnd z)) :
    DefP (Vs l) X fun z => ∃ u, u ∈ Vs l ∧ P z u := by
  obtain ⟨r, hr, h⟩ := h
  refine .of_tupOn hX hr ((TupOn.ex
    (Q := fun v u => P (pfst (opair (v 1) u)) (psnd (opair (v 1) u)))
    (h.tupOn_pair hl (0 : Fin 3) 1 2 fun _ h => h)).congr fun v _ _ => by simp)

theorem DefP.all {P : V → V → Prop} (h : DefP (Vs l) X fun z => P (pfst z) (psnd z)) :
    DefP (Vs l) X fun z => ∀ u, u ∈ Vs l → P z u :=
  ((DefP.ex hl hX (P := fun z u => ¬ P z u) (h.not hX)).not hX).congr fun _ _ => by
    push Not; rfl

theorem DefF.id : DefF (Vs l) X fun z => z := by
  obtain ⟨r, hr⟩ := nonempty_iff.1 hX.2.1
  exact ⟨fun z hz => hz, .of_pair hl hX (Q := fun a b => b = a) hr fun _ _ => .eq 3 2⟩

theorem DefF.const {a : V} (ha : a ∈ X) : DefF (Vs l) X fun _ => a :=
  ⟨fun _ _ => hX.1 a ha, .of_pair hl hX (Q := fun _ b => b = a) ha fun A hA =>
    (TupOn.eq (3 : Fin 4) 0).congr fun v _ hv => by rw [hA v hv]⟩

theorem DefF.comp (hG : DefF (Vs l) X G) (hF : DefF (Vs l) X F) :
    DefF (Vs l) X fun z => G (F z) := by
  obtain ⟨r, hr, h1, h2⟩ := hG.2.common hl hX hF.2
  refine ⟨fun z hz => hG.1 _ (hF.1 z hz), .of_pair hl hX (Q := fun a b => b = G (F a)) hr
    fun A hA => (TupOn.ex (Q := fun v c => c = F (v 2) ∧ v 3 = G c)
      ((h2.tupOn_graph hl (0 : Fin 5) 2 4 fun v hv => hA _ hv).and
        (h1.tupOn_graph hl (0 : Fin 5) 4 3 fun v hv => hA _ hv))).congr
          fun v hv _ => ⟨fun h => ⟨F (v 2), hF.1 _ (hv 2), rfl, h⟩, ?_⟩⟩
  rintro ⟨y, -, rfl, h⟩
  exact h

theorem DefF.pair (hF : DefF (Vs l) X F) (hG : DefF (Vs l) X G) :
    DefF (Vs l) X fun z => SetModel.opair (F z) (G z) := by
  obtain ⟨r, hr, h1, h2⟩ := hF.2.common hl hX hG.2
  refine ⟨fun z hz => opair_mem_Vs hl (hF.1 z hz) (hG.1 z hz), .of_pair hl hX
    (Q := fun a b => b = SetModel.opair (F a) (G a)) hr fun A hA => (TupOn.ex
      (Q := fun v c => ∃ d, d ∈ Vs l ∧ ((c = F (v 2) ∧ d = G (v 2)) ∧ v 3 = SetModel.opair c d))
      (TupOn.ex (Q := fun w d => (w 4 = F (w 2) ∧ d = G (w 2)) ∧ w 3 = SetModel.opair (w 4) d)
        (((h1.tupOn_graph hl (0 : Fin 6) 2 4 fun v hv => hA _ hv).and
          (h2.tupOn_graph hl (0 : Fin 6) 2 5 fun v hv => hA _ hv)).and
            (.opair (isTrans_Vs hl.1) (3 : Fin 6) 4 5)))).congr fun v hv _ =>
              ⟨fun h => ⟨_, hF.1 _ (hv 2), _, hG.1 _ (hv 2), ⟨rfl, rfl⟩, h⟩, ?_⟩⟩
  rintro ⟨c, -, d, -, ⟨rfl, rfl⟩, h⟩
  exact h

theorem DefF.fst (hF : DefF (Vs l) X F) : DefF (Vs l) X fun z => pfst (F z) := by
  obtain ⟨r, hr⟩ := nonempty_iff.1 hX.2.1
  refine DefF.comp hl hX (G := pfst) ⟨fun z hz => pfst_mem_Vs hl hz, ?_⟩ hF
  -- `z` is the first component of the pair `⟨z, w⟩` or the empty set
  have h : DefP (Vs l) X fun p => (∃ w, w ∈ Vs l ∧ pfst p = opair (psnd p) w) ∨
      ((¬ ∃ a, a ∈ Vs l ∧ ∃ b, b ∈ Vs l ∧ pfst p = opair a b) ∧ ¬ ∃ a, a ∈ Vs l ∧ a ∈ psnd p) :=
    .of_pair hl hX (Q := fun x y => (∃ w, w ∈ Vs l ∧ x = opair y w) ∨
      ((¬ ∃ a, a ∈ Vs l ∧ ∃ b, b ∈ Vs l ∧ x = opair a b) ∧ ¬ ∃ a, a ∈ Vs l ∧ a ∈ y)) hr
        fun A _ => .or (.ex (Q := fun v w => v 2 = opair (v 3) w)
          (.opair (isTrans_Vs hl.1) (2 : Fin 5) 3 4)) (.and (.not (.ex
            (Q := fun v a => ∃ b, b ∈ Vs l ∧ v 2 = opair a b) (.ex
              (Q := fun w b => w 2 = opair (w 4) b)
                (.opair (isTrans_Vs hl.1) (2 : Fin 6) 4 5))))
                  (.not (.ex (Q := fun v a => a ∈ v 3) (.mem (4 : Fin 5) 3))))
  refine h.congr fun p hp => ?_
  have h2 := pfst_mem_Vs hl hp
  have h3 := psnd_mem_Vs hl hp
  by_cases h1 : ∃ a b, pfst p = opair a b
  · obtain ⟨a, b, h1⟩ := h1
    have ha := pfst_mem_Vs hl (h1 ▸ h2)
    have hb := psnd_mem_Vs hl (h1 ▸ h2)
    rw [pfst_opair] at ha
    rw [psnd_opair] at hb
    rw [h1, pfst_opair]
    refine ⟨fun h => .inl ⟨b, hb, by rw [h]⟩, ?_⟩
    rintro (⟨w, -, h⟩ | ⟨h, -⟩)
    · exact (opair_inj.1 h).1.symm
    · exact (h ⟨a, ha, b, hb, rfl⟩).elim
  · rw [pfst_of_ne h1, eq_empty_iff]
    refine ⟨fun h => .inr ⟨fun ⟨a, _, b, _, h'⟩ => h1 ⟨a, b, h'⟩, fun ⟨a, _, h'⟩ => h a h'⟩, ?_⟩
    rintro (⟨w, -, h⟩ | ⟨-, h⟩) z hz
    · exact h1 ⟨_, _, h⟩
    · exact h ⟨z, isTrans_Vs hl.1 _ h3 z hz, hz⟩

theorem DefF.snd (hF : DefF (Vs l) X F) : DefF (Vs l) X fun z => psnd (F z) := by
  obtain ⟨r, hr⟩ := nonempty_iff.1 hX.2.1
  refine DefF.comp hl hX (G := psnd) ⟨fun z hz => psnd_mem_Vs hl hz, ?_⟩ hF
  have h : DefP (Vs l) X fun p => (∃ w, w ∈ Vs l ∧ pfst p = opair w (psnd p)) ∨
      ((¬ ∃ a, a ∈ Vs l ∧ ∃ b, b ∈ Vs l ∧ pfst p = opair a b) ∧ ¬ ∃ a, a ∈ Vs l ∧ a ∈ psnd p) :=
    .of_pair hl hX (Q := fun x y => (∃ w, w ∈ Vs l ∧ x = opair w y) ∨
      ((¬ ∃ a, a ∈ Vs l ∧ ∃ b, b ∈ Vs l ∧ x = opair a b) ∧ ¬ ∃ a, a ∈ Vs l ∧ a ∈ y)) hr
        fun A _ => .or (.ex (Q := fun v w => v 2 = opair w (v 3))
          (.opair (isTrans_Vs hl.1) (2 : Fin 5) 4 3)) (.and (.not (.ex
            (Q := fun v a => ∃ b, b ∈ Vs l ∧ v 2 = opair a b) (.ex
              (Q := fun w b => w 2 = opair (w 4) b)
                (.opair (isTrans_Vs hl.1) (2 : Fin 6) 4 5))))
                  (.not (.ex (Q := fun v a => a ∈ v 3) (.mem (4 : Fin 5) 3))))
  refine h.congr fun p hp => ?_
  have h2 := pfst_mem_Vs hl hp
  have h3 := psnd_mem_Vs hl hp
  by_cases h1 : ∃ a b, pfst p = opair a b
  · obtain ⟨a, b, h1⟩ := h1
    have ha := pfst_mem_Vs hl (h1 ▸ h2)
    have hb := psnd_mem_Vs hl (h1 ▸ h2)
    rw [pfst_opair] at ha
    rw [psnd_opair] at hb
    rw [h1, psnd_opair]
    refine ⟨fun h => .inl ⟨a, ha, by rw [h]⟩, ?_⟩
    rintro (⟨w, -, h⟩ | ⟨h, -⟩)
    · exact (opair_inj.1 h).2.symm
    · exact (h ⟨a, ha, b, hb, rfl⟩).elim
  · rw [psnd_of_ne h1, eq_empty_iff]
    refine ⟨fun h => .inr ⟨fun ⟨a, _, b, _, h'⟩ => h1 ⟨a, b, h'⟩, fun ⟨a, _, h'⟩ => h a h'⟩, ?_⟩
    rintro (⟨w, -, h⟩ | ⟨-, h⟩) z hz
    · exact h1 ⟨_, _, h⟩
    · exact h ⟨z, isTrans_Vs hl.1 _ h3 z hz, hz⟩

theorem DefP.mem (hF : DefF (Vs l) X F) (hG : DefF (Vs l) X G) :
    DefP (Vs l) X fun z => F z ∈ G z := by
  obtain ⟨r, hr⟩ := nonempty_iff.1 hX.2.1
  refine (DefP.comp hl hX (P := fun p => pfst p ∈ psnd p) (.of_pair hl hX
    (Q := fun a b => a ∈ b) hr fun _ _ => .mem 2 3) (hF.pair hl hX hG)).congr fun z _ => by simp

theorem DefP.eq (hF : DefF (Vs l) X F) (hG : DefF (Vs l) X G) :
    DefP (Vs l) X fun z => F z = G z := by
  obtain ⟨r, hr⟩ := nonempty_iff.1 hX.2.1
  refine (DefP.comp hl hX (P := fun p => pfst p = psnd p) (.of_pair hl hX
    (Q := fun a b => a = b) hr fun _ _ => .eq 2 3) (hF.pair hl hX hG)).congr fun z _ => by simp

theorem DefP.ne (hF : DefF (Vs l) X F) (hG : DefF (Vs l) X G) :
    DefP (Vs l) X fun z => F z ≠ G z := (DefP.eq hl hX hF hG).not hX

/-- An existential quantifier bounded by the value of a definable operation. -/
theorem DefP.bex {P : V → V → Prop} (hF : DefF (Vs l) X F)
    (h : DefP (Vs l) X fun z => P (pfst z) (psnd z)) :
    DefP (Vs l) X fun z => ∃ u, u ∈ F z ∧ P z u := by
  refine (DefP.ex hl hX (P := fun z u => u ∈ F z ∧ P z u) ((DefP.mem hl hX (.snd hl hX (.id hl hX))
    (hF.comp hl hX (.fst hl hX (.id hl hX)))).and hl hX h)).congr fun z hz => ?_
  exact exists_congr fun u => ⟨fun h => ⟨isTrans_Vs hl.1 _ (hF.1 z hz) u h.1, h⟩, fun h => h.2⟩

/-- A universal quantifier bounded by the value of a definable operation. -/
theorem DefP.ball {P : V → V → Prop} (hF : DefF (Vs l) X F)
    (h : DefP (Vs l) X fun z => P (pfst z) (psnd z)) :
    DefP (Vs l) X fun z => ∀ u, u ∈ F z → P z u :=
  ((DefP.bex hl hX (P := fun z u => ¬ P z u) hF (h.not hX)).not hX).congr fun _ _ => by
    push Not; rfl

/-- An operation is definable if membership in its values is. -/
theorem DefF.of_mem (hF : ∀ z, z ∈ Vs l → F z ∈ Vs l)
    (h : DefP (Vs l) X fun p => psnd p ∈ F (pfst p)) : DefF (Vs l) X F := by
  refine ⟨hF, (DefP.all hl hX (P := fun p w => w ∈ psnd p ↔ w ∈ F (pfst p)) (.iff hl hX
    (.mem hl hX (.snd hl hX (.id hl hX)) (.snd hl hX (.fst hl hX (.id hl hX)))) ?_)).congr
      fun p hp => ⟨fun h w _ => by rw [h], fun h => ext fun w => ?_⟩⟩
  · exact (DefP.comp hl hX h (.pair hl hX (.fst hl hX (.fst hl hX (.id hl hX)))
      (.snd hl hX (.id hl hX)))).congr fun z _ => by simp
  · by_cases hw : w ∈ Vs l
    · exact h w hw
    · exact iff_of_false (fun h' => hw (isTrans_Vs hl.1 _ (psnd_mem_Vs hl hp) w h'))
        fun h' => hw (isTrans_Vs hl.1 _ (hF _ (pfst_mem_Vs hl hp)) w h')

/-! ### Witnesses in elementary submodels -/

omit hl in
/-- An elementary submodel of `V_l` contains a witness for each property that is defined with a
parameter in it and has a witness in `V_l`. -/
theorem _root_.Larson2012.IsElemSub.exists_mem (h : DefP (Vs l) X P) (h' : ∃ u, u ∈ Vs l ∧ P u) :
    ∃ u, u ∈ X ∧ P u := by
  obtain ⟨r, hr, h⟩ := h
  exact hX.exists_tup (Q := fun _ u => P u) (v := fun _ : Fin 1 => r)
    (((defAt_iff (hX.1 r hr)).1 h).congr fun v _ _ => by rfl) (fun _ => hr) (fun x => rfl) h'

/-- An elementary submodel of `V_l` is closed under the operations that are defined with a parameter
in it. -/
theorem _root_.Larson2012.IsElemSub.app_mem_of_defF (hF : DefF (Vs l) X F) {z : V} (hz : z ∈ X) :
    F z ∈ X := by
  obtain ⟨u, hu, h⟩ := hX.exists_mem (P := fun u => u = F z)
    (.eq hl hX (.id hl hX) (.comp hl hX hF (.const hl hX hz))) ⟨_, hF.1 z (hX.1 z hz), rfl⟩
  exact h ▸ hu

end Calculus

end SetModel
