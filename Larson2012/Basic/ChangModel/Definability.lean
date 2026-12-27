module

public import Larson2012.Basic.ChangModel.Basic
public import SetModel.Determinacy.AxiomOfDeterminacy

/-!
# Definability in the Chang model, and dependent choice

* `IsODS z`: the set `z` is ordinal definable from a countable sequence of ordinals. Every element
  of the Chang model has this property in the sense of the Chang model (`Chang.isODS`).
* `rowS t k`: the `k`-th row of the sequence `t`. A sequence of `ω`-sequences of ordinals is coded
  by one `ω`-sequence of ordinals (`exists_rowS`).
* `dc_chang`: the Chang model satisfies the axiom of dependent choice. A sequence of codes of the
  elements of a sequence of elements of the Chang model is given by one `ω`-sequence of ordinals.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

section ZF

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

/-! ### Sequences of sequences -/

/-- The `k`-th row of the sequence `t`: the sequence `n ↦ t(⟨k, n⟩)`. -/
noncomputable def rowS (t k : V) : V := lam omega fun n => app t (pr k n)

@[defn] protected theorem DT.rowS {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DT fun c => rowS (f c) (g c) := by unfold Larson2012.rowS; prove_def

@[defnu] protected theorem UT.rowS {f g : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : UT f)
    (hg : UT g) : UT fun A c => rowS (f A c) (g A c) := by unfold Larson2012.rowS; prove_up

theorem isFn_rowS (t k : V) : IsFn (rowS t k) omega := isFn_lam _

theorem app_rowS {t k m : V} (hm : m ∈ (omega : V)) : app (rowS t k) m = app t (pr k m) :=
  app_lam hm

theorem _root_.SetModel.EndEmb.map_rowS {W U : Type*} [L.Structure W] [L.Structure U] [IsZF W]
    [IsZF U] (e : EndEmb W U) (t k : W) : e (rowS t k) = rowS (e t) (e k) := by
  unfold rowS
  rw [← e.map_omega]
  exact e.map_lam (F' := fun n => app (e t) (pr (e k) n)) fun w _ => by rw [e.map_app, e.map_pr]

/-- A sequence of `ω`-sequences of elements of `β` is given by one `ω`-sequence of elements of
`β`. -/
theorem exists_rowS {β : V} (h0 : ∃ x, x ∈ β) {F : V → V}
    (hF : DT fun c : Fin 1 → V => F (c 0)) (h : ∀ k, k ∈ (omega : V) → IsFunc (F k) omega β) :
    ∃ t, IsFunc t omega β ∧ ∀ k, k ∈ (omega : V) → rowS t k = F k := by
  obtain ⟨x₀, hx₀⟩ := h0
  have hF' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => F (f c) := fun hf =>
    hF.subst (t := fun _ => _) fun _ => hf
  obtain ⟨t, ht, h1⟩ := exists_fn_of_unique
      (R := fun j y => (j = ∅ ∧ y = x₀) ∨ ∃ k m, k ∈ (omega : V) ∧ m ∈ (omega : V) ∧ j = pr k m ∧
        y = app (F k) m) (omega : V) (fun j hj => by
      by_cases h2 : j = ∅
      · exact ⟨x₀, .inl ⟨h2, rfl⟩⟩
      · obtain ⟨k, m, hk, hm, rfl⟩ := exists_pr hj h2
        exact ⟨_, .inr ⟨k, m, hk, hm, rfl, rfl⟩⟩) (fun j _ y z hy hz => by
      rcases hy with ⟨rfl, rfl⟩ | ⟨k, m, hk, hm, rfl, rfl⟩ <;>
        rcases hz with ⟨h2, rfl⟩ | ⟨k', m', hk', hm', h2, rfl⟩
      · rfl
      · exact (pr_ne hk' hm' h2.symm).elim
      · exact (pr_ne hk hm h2).elim
      · obtain ⟨rfl, rfl⟩ := pr_inj hk hm hk' hm' h2; rfl) (by prove_def)
  refine ⟨t, ht.isFunc fun j hj => ?_, fun k hk => ?_⟩
  · rcases h1 j hj with ⟨-, h2⟩ | ⟨k, m, hk, hm, -, h2⟩
    · rwa [h2]
    · rw [h2]; exact (h k hk).app_mem hm
  · refine (isFn_rowS t k).ext (h k hk).isFn fun m hm => ?_
    rw [app_rowS hm]
    rcases h1 _ (pr_mem hk hm) with ⟨h2, -⟩ | ⟨k', m', hk', hm', h2, h3⟩
    · exact (pr_ne hk hm h2).elim
    · obtain ⟨rfl, rfl⟩ := pr_inj hk hm hk' hm' h2; exact h3

/-! ### Definability from a sequence of ordinals -/

/-- The set `z` is ordinal definable from an `ω`-sequence of ordinals. -/
def IsODS (z : V) : Prop := ∃ β s, IsOrd β ∧ IsFunc s omega β ∧ IsOD s z

@[defn] protected theorem DP.isODS {f : (Fin n → V) → V} (hf : DT f) :
    DP fun c => IsODS (f c) := by unfold Larson2012.IsODS; prove_def

@[defnu] protected theorem UP.isODS {f : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : UT f) :
    UP fun A c => IsODS (f A c) := by unfold Larson2012.IsODS; prove_up

namespace IsODS

variable {z : V}

theorem of_isOD (h : IsOD ∅ z) : IsODS z :=
  ⟨succ ∅, lam omega fun _ => ∅, isOrd_empty.succ, (isFn_lam _).isFunc fun a ha => by
    rw [app_lam ha]; simp, h.of_empty⟩

theorem ord {α : V} (hα : IsOrd α) : IsODS α := of_isOD (.ord hα)

theorem seq {β s : V} (hβ : IsOrd β) (hs : IsFunc s omega β) : IsODS s := ⟨β, s, hβ, hs, .self s⟩

/-- One sequence serves for finitely many sets. -/
theorem exists_seq : ∀ {k : ℕ} {c : Fin k → V}, (∀ i, IsODS (c i)) →
    ∃ β s, IsOrd β ∧ IsFunc s omega β ∧ ∀ i, IsOD s (c i)
  | 0, _, _ => ⟨succ ∅, lam omega fun _ => ∅, isOrd_empty.succ, (isFn_lam _).isFunc fun a ha => by
      rw [app_lam ha]; simp, fun i => i.elim0⟩
  | k + 1, c, h => by
    classical
    obtain ⟨β, s, hβ, hs, h1⟩ := exists_seq (c := Fin.init c) fun i => h i.castSucc
    obtain ⟨γ, t, hγ, ht, h2⟩ := h (Fin.last k)
    have hs' : IsFunc s omega (β ∪ γ) := hs.isFn.isFunc fun a ha =>
      mem_union.2 (.inl (hs.app_mem ha))
    have ht' : IsFunc t omega (β ∪ γ) := ht.isFn.isFunc fun a ha =>
      mem_union.2 (.inr (ht.app_mem ha))
    obtain ⟨w, hw, h3⟩ := exists_rowS (β := β ∪ γ) (F := fun k => if k = ∅ then s else t)
      ⟨_, hs'.app_mem empty_mem_omega⟩ (by prove_def) fun k _ => by
        by_cases hk : k = ∅
        · rw [ite_eq_left hk]; exact hs'
        · rw [ite_eq_right hk]; exact ht'
    have h4 : ∀ {k}, k ∈ (omega : V) → IsOD w (rowS w k) := fun hk =>
      .op₂ (F := fun _ x y => rowS x y) (by prove_up) (.self w) (.ord (isOrd_of_mem_omega hk))
    have h5 : IsOD w s := by
      have := h4 empty_mem_omega
      rwa [h3 _ empty_mem_omega, ite_eq_left rfl] at this
    have h6 : IsOD w t := by
      have h7 : succ (∅ : V) ∈ (omega : V) := succ_mem_omega empty_mem_omega
      have := h4 h7
      rwa [h3 _ h7, ite_eq_right (succ_ne_empty _)] at this
    exact ⟨_, w, hβ.union hγ, hw, Fin.lastCases (h6.trans h2) fun i => h5.trans (h1 i)⟩

/-- **Closure under uniformly definable functions.** -/
theorem of_UT {k : ℕ} {f : ∀ A : ZModel.{u}, (Fin k → A) → A} (hf : UT f) {c : Fin k → V}
    (hc : ∀ i, IsODS (c i)) : IsODS (f ⟨V⟩ c) :=
  let ⟨β, s, hβ, hs, h⟩ := exists_seq hc; ⟨β, s, hβ, hs, .of_UT hf h⟩

theorem op₂ {F : ∀ A : ZModel.{u}, A → A → A} (hF : UT fun A (c : Fin 2 → A) => F A (c 0) (c 1))
    {x y : V} (hx : IsODS x) (hy : IsODS y) : IsODS (F ⟨V⟩ x y) :=
  of_UT hF (c := ![x, y]) fun i => by fin_cases i <;> [exact hx; exact hy]

/-- Finite sequences of sets that are definable from sequences of ordinals. -/
theorem of_mem_FinSeq {M s : V} (hM : ∀ x, x ∈ M → IsODS x) (hs : s ∈ FinSeq M) : IsODS s :=
  FinSeq_induction (of_isOD .empty)
    (fun _ _ hx ih => op₂ (F := fun _ s x => snoc s x) (by prove_up) ih (hM _ hx)) hs

end IsODS

/-- Every element of `L(β^ω)` is ordinal definable from an `ω`-sequence of ordinals. -/
theorem isODS_of_inL {β z : V} (hβ : IsOrd β) (h : InL (funcs omega β) z) : IsODS z := by
  have hX : IsODS (funcs omega β) := IsODS.of_UT (f := fun A (c : Fin 1 → A) => funcs omega (c 0))
    (by prove_up) (c := ![β]) fun i => by fin_cases i; exact .ord hβ
  have hbase : ∀ z, z ∈ tc (upair (funcs omega β) (funcs omega β)) → IsODS z := fun z hz => by
    have hγ : IsOrd (omega ∪ β) := isOrd_omega.union hβ
    let T : V := upair (funcs omega β) (funcs omega β) ∪ (funcs omega β ∪ (prod omega β ∪
      (repl (prod (omega ∪ β) (omega ∪ β)) (fun p => upair (pfst p) (psnd p)) ∪ (omega ∪ β))))
    have hT : ∀ z, z ∈ T ↔ z = funcs omega β ∨ IsFunc z omega β ∨
        (∃ a b, a ∈ (omega : V) ∧ b ∈ β ∧ z = opair a b) ∨
        (∃ a b, a ∈ omega ∪ β ∧ b ∈ omega ∪ β ∧ z = upair a b) ∨ z ∈ omega ∪ β := fun z => by
      have h1 : z ∈ repl (prod (omega ∪ β) (omega ∪ β)) (fun p => upair (pfst p) (psnd p)) ↔
          ∃ a b, a ∈ omega ∪ β ∧ b ∈ omega ∪ β ∧ z = upair a b := by
        rw [mem_repl]
        constructor
        · rintro ⟨p, hp, rfl⟩
          obtain ⟨a, b, ha, hb, rfl⟩ := mem_prod.1 hp
          exact ⟨a, b, ha, hb, by rw [pfst_opair, psnd_opair]⟩
        · rintro ⟨a, b, ha, hb, rfl⟩
          exact ⟨_, opair_mem_prod.2 ⟨ha, hb⟩, by rw [pfst_opair, psnd_opair]⟩
      rw [mem_union, mem_union, mem_union, mem_union, mem_upair, or_self, mem_funcs, mem_prod, h1]
    have h1 : z ∈ T := tc_subset (fun y hy w hw => ?_)
      (fun w hw => (hT w).2 (.inl (by simpa using hw))) z hz
    · rcases (hT z).1 h1 with rfl | h | ⟨a, b, ha, hb, rfl⟩ | ⟨a, b, ha, hb, rfl⟩ | h
      · exact hX
      · exact .seq hβ h
      · exact .op₂ (F := fun _ x y => opair x y) (by prove_up) (.ord (isOrd_omega.mem ha))
          (.ord (hβ.mem hb))
      · exact .op₂ (F := fun _ x y => upair x y) (by prove_up) (.ord (hγ.mem ha)) (.ord (hγ.mem hb))
      · exact .ord (hγ.mem h)
    · rw [hT] at hy ⊢
      rcases hy with rfl | hy | ⟨a, b, ha, hb, rfl⟩ | ⟨a, b, ha, hb, rfl⟩ | hy
      · exact .inr (.inl (mem_funcs.1 hw))
      · obtain ⟨a, b, ha, hb, rfl⟩ := mem_prod.1 (hy.1 w hw)
        exact .inr (.inr (.inl ⟨a, b, ha, hb, rfl⟩))
      · unfold opair at hw
        have ha' : a ∈ omega ∪ β := mem_union.2 (.inl ha)
        have hb' : b ∈ omega ∪ β := mem_union.2 (.inr hb)
        rcases mem_upair.1 hw with rfl | rfl
        · exact .inr (.inr (.inr (.inl ⟨a, a, ha', ha', rfl⟩)))
        · exact .inr (.inr (.inr (.inl ⟨a, b, ha', hb', rfl⟩)))
      · refine .inr (.inr (.inr (.inr ?_)))
        rcases mem_upair.1 hw with rfl | rfl
        · exact ha
        · exact hb
      · exact .inr (.inr (.inr (.inr (hγ.1 y hy w hw))))
  obtain ⟨α, hα, hz⟩ := h
  refine IsOrd.induction (P := fun α => ∀ z, z ∈ Lv (funcs omega β) α → IsODS z)
    (fun α hα ih z hz => ?_) hα (by prove_def) z hz
  rcases mem_Lv.1 hz with hz | ⟨ξ, hξ, hz⟩
  · exact hbase z hz
  · obtain ⟨hzM, c, hc, s, hs, h1⟩ := mem_PDef.1 hz
    have h2 : z = sep (Lv (funcs omega β) ξ) fun x => snoc s x ∈ Sat (Lv (funcs omega β) ξ) c :=
      SetModel.ext fun x => by
      rw [mem_sep]
      exact ⟨fun hx => ⟨hzM x hx, (h1 x (hzM x hx)).1 hx⟩, fun hx => (h1 x hx.1).2 hx.2⟩
    rw [h2]
    refine IsODS.of_UT (f := fun _ d =>
      sep (Lv (d 0) (d 1)) fun x => snoc (d 2) x ∈ Sat (Lv (d 0) (d 1)) (d 3)) (by prove_up)
      (c := ![funcs omega β, ξ, s, c]) fun i => ?_
    fin_cases i
    · exact hX
    · exact .ord (hα.mem hξ)
    · exact .of_mem_FinSeq (ih ξ hξ) hs
    · exact .of_isOD (.of_mem_Vs_omega hc)

theorem InChang.isODS {z : V} (h : InChang z) : IsODS z :=
  let ⟨_, hβ, h⟩ := h; isODS_of_inL hβ h

/-! ### The Chang model from inside -/

theorem Chang.exists_ord {α : V} (hα : IsOrd α) : ∃ β : Chang V, Chang.emb V β = α :=
  ⟨⟨α, .ord hα⟩, rfl⟩

/-- Every `ω`-sequence of ordinals is an element of the Chang model. -/
theorem Chang.exists_seq {β s : V} (hβ : IsOrd β) (hs : IsFunc s omega β) :
    ∃ t : Chang V, Chang.emb V t = s := ⟨⟨s, .seq hβ hs⟩, rfl⟩

theorem Chang.map_funcs {β : Chang V} (hβ : IsOrd β) :
    Chang.emb V (funcs omega β) = funcs omega (Chang.emb V β) := by
  have h := (Chang.emb V).map_funcs_of_forall (x := omega) (y := β) fun f hf => by
    rw [(Chang.emb V).map_omega] at hf
    exact Chang.exists_seq ((Chang.emb V).isOrd_iff.2 hβ) hf
  rwa [(Chang.emb V).map_omega] at h

/-- "Every set is in the Chang model" holds in the Chang model. -/
theorem Chang.forall_inChang (x : Chang V) : InChang x := by
  obtain ⟨β, hβ, h⟩ := x.property
  obtain ⟨β, rfl⟩ := Chang.exists_ord hβ
  have hβ' : IsOrd β := (Chang.emb V).isOrd_iff.1 hβ
  refine ⟨β, hβ', ((Chang.emb V).inL_iff fun α hα => Chang.exists_ord hα).1 ?_⟩
  rwa [Chang.map_funcs hβ']

/-- **In the Chang model every set is ordinal definable from an `ω`-sequence of ordinals.** -/
theorem Chang.isODS (x : Chang V) : IsODS x := (Chang.forall_inChang x).isODS

end ZF

/-! ### Dependent choice -/

/-- **The Chang model satisfies the axiom of dependent choice** when the axiom of choice holds in
the universe. -/
theorem dc_chang {V : Type u} [L.Structure V] [IsZFC V] : DC (Chang V) := by
  intro S R x₀ hx₀ hS
  let e := Chang.emb V
  -- the first successor of `b` that is definable from `r`
  obtain ⟨F, hF⟩ : ∃ F : Chang V → Chang V → Chang V,
    F = fun r b => pick r fun y => y ∈ S ∧ opair b y ∈ R := ⟨_, rfl⟩
  have hFd : ∀ {m : ℕ} {f g : (Fin m → Chang V) → Chang V}, DT f → DT g →
      DT fun c => F (f c) (g c) :=
    fun hf hg => by subst hF; prove_def
  have hF1 : ∀ b, b ∈ S → ∃ β, IsOrd β ∧
      ∃ r, IsFunc r omega β ∧ F r b ∈ S ∧ opair b (F r b) ∈ R := fun b hb => by
    obtain ⟨y, hy, hby⟩ := hS b hb
    obtain ⟨β, r, hβ, hr, h1⟩ := Chang.isODS y
    subst hF
    exact ⟨β, hβ, r, hr, (pick_spec (P := r) (𝒜 := fun y => y ∈ S ∧ opair b y ∈ R)
      ⟨y, h1, hy, hby⟩).1⟩
  -- the sequences can be taken in one set
  obtain ⟨Bs, hBs⟩ := exists_collection (F := fun b β => IsOrd β ∧
      ∃ r, IsFunc r omega β ∧ F r b ∈ S ∧ opair b (F r b) ∈ R) S hF1 (by prove_def)
  obtain ⟨B, hB, hB0, hF2⟩ : ∃ B : Chang V, IsOrd B ∧ ∅ ∈ B ∧
      ∀ b, b ∈ S → ∃ r, IsFunc r omega B ∧ F r b ∈ S ∧ opair b (F r b) ∈ R := by
    have h1 : IsOrd (sUnion (sep Bs IsOrd)) := isOrd_sUnion fun α hα => ((mem_sep).1 hα).2
    refine ⟨succ (sUnion (sep Bs IsOrd)), h1.succ, (isOrd_empty.mem_succ_iff h1).2 fun z hz =>
      (notMem_empty z hz).elim, fun b hb => ?_⟩
    obtain ⟨β, h2, h3, r, hr, h4⟩ := hBs b hb
    exact ⟨r, hr.isFn.isFunc fun a ha => mem_succ.2 (.inl (mem_sUnion.2
      ⟨β, (mem_sep).2 ⟨h2, h3⟩, hr.app_mem ha⟩)), h4⟩
  have hB' : IsOrd (e B) := e.isOrd_iff.2 hB
  -- the pairs of a sequence and an element of `S`, with the step from one to the next
  obtain ⟨Q, hQ⟩ : ∃ Q : Chang V, ∀ r b r' b', opair (opair r b) (opair r' b') ∈ Q ↔
      ((r ∈ funcs omega B ∧ b ∈ S) ∧ r' ∈ funcs omega B ∧ b' ∈ S) ∧ b' = F r' b ∧ opair b b' ∈ R :=
    ⟨sep (prod (prod (funcs omega B) S) (prod (funcs omega B) S)) fun p =>
      psnd (psnd p) = F (pfst (psnd p)) (psnd (pfst p)) ∧ opair (psnd (pfst p)) (psnd (psnd p)) ∈ R,
      fun r b r' b' => by rw [mem_sep]; simp [opair_mem_prod]⟩
  have h0 : (lam omega fun _ => ∅) ∈ funcs omega B := mem_funcs.2
    ((isFn_lam _).isFunc fun a ha => by rw [app_lam ha]; exact hB0)
  obtain ⟨f, hf, hf0, hf1⟩ :=
    exists_dc (S := e (prod (funcs omega B) S)) (s₀ := e (opair (lam omega fun _ => ∅) x₀))
      (R := fun _ p q => opair p q ∈ e Q) (by prove_def)
      (e.mem_iff.2 (opair_mem_prod.2 ⟨h0, hx₀⟩)) fun k _ p hp => by
      obtain ⟨p, hp', rfl⟩ := e.mem_map.1 hp
      obtain ⟨r, b, hr, hb, rfl⟩ := mem_prod.1 hp'
      obtain ⟨r', hr', h1, h2⟩ := hF2 b hb
      exact ⟨e (opair r' (F r' b)), e.mem_iff.2 (opair_mem_prod.2 ⟨mem_funcs.2 hr', h1⟩), by
        rw [← e.map_opair, e.mem_iff, hQ]; exact ⟨⟨⟨hr, hb⟩, mem_funcs.2 hr', h1⟩, rfl, h2⟩⟩
  have hf2 : ∀ m, m ∈ (omega : Chang V) → ∃ r b r' b', app f (e m) = e (opair r b) ∧
      app f (e (succ m)) = e (opair r' b') ∧ r' ∈ funcs omega B ∧ b ∈ S ∧ b' = F r' b ∧
        opair b b' ∈ R := fun m hm => by
      obtain ⟨p, hp, h1⟩ := e.mem_map.1 (hf.app_mem (e.mem_omega_iff.2 hm))
      obtain ⟨q, hq, h2⟩ := e.mem_map.1 (hf.app_mem (e.mem_omega_iff.2 (succ_mem_omega hm)))
      obtain ⟨r, b, hr, hb, rfl⟩ := mem_prod.1 hp
      obtain ⟨r', b', hr', hb', rfl⟩ := mem_prod.1 hq
      have h3 := hf1 _ (e.mem_omega_iff.2 hm)
      rw [← e.map_succ, h1, h2, ← e.map_opair, e.mem_iff, hQ] at h3
      exact ⟨r, b, r', b', h1, h2, hr', hb, h3.2⟩
  -- one sequence codes the sequences, and the sequence of the elements is defined from it by
  -- recursion
  have hB0' : ∅ ∈ e B := by rw [← e.map_empty]; exact e.mem_iff.2 hB0
  obtain ⟨z, hz, hz'⟩ := exists_rowS (β := e B) ⟨_, hB0'⟩ (F := fun k => pfst (app f k))
    (by prove_def) fun k hk => by
      obtain ⟨p, hp, h1⟩ := e.mem_map.1 (hf.app_mem hk)
      obtain ⟨r, b, hr, hb, rfl⟩ := mem_prod.1 hp
      rw [h1, e.map_opair, pfst_opair, ← e.map_omega]; exact e.isFunc_iff.2 (mem_funcs.1 hr)
  obtain ⟨z, rfl⟩ := Chang.exists_seq hB' hz
  obtain ⟨g, hg, hg0, hg1⟩ :=
    exists_rec_omega x₀ (T := fun k b => F (rowS z (succ k)) b) (by prove_def)
  have key : ∀ k, k ∈ (omega : V) → app (e g) k = psnd (app f k) := fun k hk => by
    refine omega_induction (P := fun k => app (e g) k = psnd (app f k)) (by prove_def)
      ?_ (fun k hk ih => ?_) hk
    · rw [hf0, e.map_opair, psnd_opair, ← e.map_empty, ← e.map_app, hg0]
    · obtain ⟨m, hm, rfl⟩ := e.exists_omega hk
      obtain ⟨r, b, r', b', h1, h2, -, -, h3, -⟩ := hf2 m hm
      have h4 : app g m = b := e.inj (by rw [e.map_app, ih, h1, e.map_opair, psnd_opair])
      have h5 : rowS z (succ m) = r' := e.inj (by
        have hm' := succ_mem_omega hm
        rw [e.map_rowS, hz' _ (e.mem_omega_iff.2 hm'), h2, e.map_opair, pfst_opair])
      rw [← e.map_succ, ← e.map_app, hg1 m hm, h2, e.map_opair, psnd_opair, h4, h5, h3]
  have hg2 : ∀ m, m ∈ (omega : Chang V) → ∀ r b, app f (e m) = e (opair r b) → app g m = b :=
      fun m hm r b h1 =>
    e.inj (by rw [e.map_app, key _ (e.mem_omega_iff.2 hm), h1, e.map_opair, psnd_opair])
  refine ⟨g, hg.isFunc fun m hm => ?_, hg0, fun m hm => ?_⟩
  · obtain ⟨r, b, -, -, h1, -, -, hb, -⟩ := hf2 m hm
    rwa [hg2 m hm r b h1]
  · obtain ⟨r, b, r', b', h1, h2, -, -, -, h3⟩ := hf2 m hm
    rwa [hg2 m hm r b h1, hg2 _ (succ_mem_omega hm) r' b' h2]

end Larson2012
