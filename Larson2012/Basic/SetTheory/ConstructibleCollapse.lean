module

public import SetModel.Determinacy.ContinuouslyIllfounded
public import SetModel.SetTheory.ConstructibleChoice
public import SetModel.SetTheory.Mostowski
public import SetModel.SetTheory.Collapse
public import SetModel.SetTheory.WoodinLimit
public import SetModel.Forcing.Evaluate
public import Larson2012.Basic.SetTheory.FiniteSequences

/-!
# Collapses in `L(X)`

Let `v` be a map of a set `S` onto a set `Y`. If `S` and the relation `v(a) ∈ v(b)` on `S` belong to
`L(X)`, then the transitive collapse of `Y` belongs to `L(X)`, because `L(X)` can form the collapse
of the relation (`inL_clp`). Each subset of `V_ω` belongs to `L(r)` for some real `r`
(`exists_real_inL`), because `L(∅)` contains an injection of `V_ω` into `ω`. So the transitive
collapse of a countable set belongs to `L(r)` for some real `r` (`exists_real_inL_clp`).

A set `C` of the triples `⟨k, ⟨⟨f, p⟩, ⟨g, q⟩⟩⟩`, where `p` and `q` are finite sequences of elements
of the natural number `k`, codes a relation `OrderRel ξ C` on the pairs `⟨f, s⟩` of an element of a
set `S` and a finite sequence of elements of the ordinal `ξ`, and `L(X)` contains the coded relation
if it contains `S` and `C` (`inL_orderRel`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] {n : ℕ}

section ZF

variable [IsZF V] {X : V}

/-- The transitive collapse of `Y` can be computed in `L(X)` from a presentation of `(Y, ∈)`. -/
theorem inL_clp {S E Y : V} {v : V → V} (hS : InL X S) (hE : InL X E)
    (hv : ∀ a, a ∈ S → v a ∈ Y) (hv' : ∀ y, y ∈ Y → ∃ a, a ∈ S ∧ v a = y)
    (h : ∀ a b, a ∈ S → b ∈ S → (v a ∈ v b ↔ opair a b ∈ E))
    (hvd : DT fun c : Fin 1 → V => v (c 0) := by prove_def) : InL X (clp Y) := by
  let e := InL.emb X
  let S' : classSub (InL X) := ⟨S, hS⟩
  let E' : classSub (InL X) := ⟨E, hE⟩
  have hv1 : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => v (f c) := fun hf =>
    hvd.subst (t := fun _ => _) fun _ => hf
  have hSe : ∀ {a}, a ∈ S → ∃ a', a' ∈ S' ∧ a = e a' := fun ha =>
    (e.mem_map (x := S')).1 ha
  have hSe' : ∀ {a}, a ∈ S' → e a ∈ S := fun ha => (e.mem_iff (y := S')).2 ha
  have hR : ∀ {a b}, a ∈ S' → b ∈ S' → (opair a b ∈ E' ↔ v (e a) ∈ v (e b)) := fun ha hb => by
    rw [h _ _ (hSe' ha) (hSe' hb), ← e.map_opair]
    exact (e.mem_iff (y := E')).symm
  obtain ⟨c, hc⟩ := exists_collapse (S := S') (R := fun a b => opair a b ∈ E') (by prove_def)
    fun B hB ⟨x, hx⟩ => by
      obtain ⟨u, hu, hmin⟩ := exists_disjoint (x := repl (e B) v)
        (nonempty_iff.2 ⟨_, mem_repl_of_mem (e.mem_iff.2 hx) hvd⟩)
      obtain ⟨a', ha', rfl⟩ := (mem_repl hvd).1 hu
      obtain ⟨a, ha, rfl⟩ := e.mem_map.1 ha'
      exact ⟨a, ha, fun b hb hba => hmin _ ((hR (hB b hb) (hB a ha)).1 hba)
        (mem_repl_of_mem (e.mem_iff.2 hb) hvd)⟩
  have key : ∀ y, ∀ a, a ∈ S → v a = y → app (c : V) a = col Y y := fun y => by
    refine mem_induction (P := fun y => ∀ a, a ∈ S → v a = y → app (c : V) a = col Y y)
      (by prove_def) (fun y ih a haS hay => ext fun z => ?_) y
    obtain ⟨a, ha, rfl⟩ := hSe haS
    rw [show app (c : V) (e a) = e (app c a) from (e.map_app c a).symm, e.mem_map, mem_col]
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨b, hb, hba, rfl⟩ := (hc a ha z).1 hz
      have h1 := (hR hb ha).1 hba
      exact ⟨_, hay ▸ h1, hv _ (hSe' hb), (e.map_app c b).trans (ih _ (hay ▸ h1) _ (hSe' hb) rfl)⟩
    · rintro ⟨w, hw, hwY, rfl⟩
      obtain ⟨b', hb', rfl⟩ := hv' w hwY
      obtain ⟨b, hb, rfl⟩ := hSe hb'
      exact ⟨_, (hc a ha _).2 ⟨b, hb, (hR hb ha).2 (hay ▸ hw), rfl⟩,
        (ih _ hw _ hb' rfl).symm.trans (e.map_app c b).symm⟩
  have h1 : e (repl S' (app c)) = clp Y := by
    rw [e.map_repl (F' := app (c : V)) fun a _ => e.map_app c a]
    refine ext fun z => ?_
    rw [mem_repl, mem_clp]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨v a, hv a ha, key _ a ha rfl⟩
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨a, ha, rfl⟩ := hv' y hy
      exact ⟨a, ha, (key _ a ha rfl).symm⟩
  exact h1 ▸ (repl S' (app c)).property

/-! ### Relations coded by a relation on finite sequences of natural numbers -/

/-- The relation on the pairs `⟨f, s⟩` of a set `f` and a finite sequence `s` of elements of `ξ`
that is coded by the set `C` of triples `⟨k, ⟨⟨f, p⟩, ⟨g, q⟩⟩⟩`, where `p` and `q` are finite
sequences of elements of the natural number `k`: the pairs `⟨f, u ∘ p⟩` and `⟨g, u ∘ q⟩` are related
for the increasing sequences `u` of length `k`. -/
def OrderRel (ξ C a b : V) : Prop :=
  ∃ k, k ∈ (omega : V) ∧ ∃ u, u ∈ FinSeq ξ ∧ (IsInc u k ξ ∧ ∃ p, p ∈ FinSeq k ∧ ∃ q, q ∈ FinSeq k ∧
    (psnd a = cmp u p ∧ psnd b = cmp u q ∧
      opair k (opair (opair (pfst a) p) (opair (pfst b) q)) ∈ C))

@[defn] protected theorem DP.orderRel {f g h k : (Fin n → V) → V} (hf : DT f) (hg : DT g)
    (hh : DT h) (hk : DT k) : DP fun c => OrderRel (f c) (g c) (h c) (k c) := by
  unfold OrderRel; prove_def

theorem EndEmb.isInc_iff {W : Type*} [L.Structure W] [IsZF W] (e : EndEmb W V) {u k κ : W} :
    IsInc (e u) (e k) (e κ) ↔ IsInc u k κ := by
  unfold IsInc
  rw [e.isFunc_iff, e.forall_mem]
  refine and_congr_right fun _ => forall_congr' fun j => imp_congr_right fun _ => ?_
  rw [e.forall_mem]
  exact forall_congr' fun i => imp_congr_right fun _ => by
    rw [← e.map_app, ← e.map_app, e.mem_iff]

theorem EndEmb.orderRel_iff {W : Type*} [L.Structure W] [IsZF W] (e : EndEmb W V)
    {κ C a b : W} : OrderRel (e κ) (e C) (e a) (e b) ↔ OrderRel κ C a b := by
  unfold OrderRel
  rw [← e.map_omega, e.exists_mem]
  refine exists_congr fun k => and_congr_right fun _ => ?_
  rw [← e.map_FinSeq, e.exists_mem]
  refine exists_congr fun u => and_congr_right fun _ => and_congr e.isInc_iff ?_
  rw [← e.map_FinSeq, e.exists_mem]
  refine exists_congr fun p => and_congr_right fun _ => ?_
  rw [e.exists_mem]
  refine exists_congr fun q => and_congr_right fun _ => ?_
  simp only [← e.map_pfst, ← e.map_psnd, ← e.map_cmp, ← e.map_opair, e.eq_iff, e.mem_iff]

/-- The relation coded by an element of `L(X)` belongs to `L(X)`. -/
theorem inL_orderRel {S ξ C : V} (hS : InL X S) (hξ : IsOrd ξ) (hC : InL X C) :
    InL X (sep (prod (prod S (FinSeq ξ)) (prod S (FinSeq ξ)))
      fun w => OrderRel ξ C (pfst w) (psnd w)) := by
  let e := InL.emb X
  let S' : classSub (InL X) := ⟨S, hS⟩
  let ξ' : classSub (InL X) := ⟨ξ, InL.ord X hξ⟩
  let C' : classSub (InL X) := ⟨C, hC⟩
  have h1 : e (sep (prod (prod S' (FinSeq ξ')) (prod S' (FinSeq ξ')))
      fun w => OrderRel ξ' C' (pfst w) (psnd w)) =
      sep (prod (prod S (FinSeq ξ)) (prod S (FinSeq ξ)))
        fun w => OrderRel ξ C (pfst w) (psnd w) := by
    rw [e.map_sep (P' := fun w => OrderRel ξ C (pfst w) (psnd w)) fun w _ => ?_]
    · simp only [e.map_prod, e.map_FinSeq]; rfl
    · rw [← e.map_pfst, ← e.map_psnd]
      exact e.orderRel_iff (κ := ξ') (C := C')
  exact h1 ▸ (sep (prod (prod S' (FinSeq ξ')) (prod S' (FinSeq ξ')))
    fun w => OrderRel ξ' C' (pfst w) (psnd w)).property

end ZF

section ZFC

variable [IsZFC V]

/-- Each subset of `V_ω` is constructible from a real. -/
theorem exists_real_inL {C : V} (hC : C ⊆ Vs omega) : ∃ r, r ∈ Rl V ∧ InL r C := by
  classical
  -- an injection of `V_ω` into `ω` in `L(∅)`
  have hZ : IsZFC (classSub (InL (∅ : V))) := isZFC_inL_of_HD (HD.ord
    ((InL.emb (∅ : V)).isOrd_iff.1 isOrd_empty))
  obtain ⟨g, hg⟩ := Vs_omega_leC (V := classSub (InL (∅ : V)))
  have hg' : IsInj (g : V) (Vs omega) omega := by
    rw [← (InL.emb (∅ : V)).map_Vs_omega, ← (InL.emb (∅ : V)).map_omega]
    exact (InL.emb (∅ : V)).isInj_iff.2 hg
  let r : V := lam omega fun k => if k ∈ repl C (app (g : V)) then succ ∅ else ∅
  have hr : ∀ x, x ∈ Vs omega → (app r (app (g : V) x) = succ ∅ ↔ x ∈ C) := fun x hx => by
    rw [app_lam (hg'.1.app_mem hx)]
    split_ifs with h
    · refine iff_of_true rfl ?_
      obtain ⟨y, hy, h1⟩ := (mem_repl (by prove_def)).1 h
      exact hg'.2 x y hx (hC y hy) h1 ▸ hy
    · refine iff_of_false (fun h1 => ?_) fun h1 => h (mem_repl_of_mem h1 (by prove_def))
      have h2 : (∅ : V) ∈ succ ∅ := mem_succ.2 (.inr rfl)
      rw [← h1] at h2
      exact notMem_empty ∅ h2
  refine ⟨r, mem_Rl.2 ((isFn_lam _).isFunc fun k hk => ?_), ?_⟩
  · rw [app_lam hk]
    split_ifs
    · exact succ_mem_omega empty_mem_omega
    · exact empty_mem_omega
  · let e := InL.emb r
    let g' : classSub (InL r) := ⟨g, InL.trans (InL.ord r isOrd_empty) g.property⟩
    have h1 : e (sep (Vs omega) fun x => app (InL.base r) (app g' x) = succ ∅) = C := by
      rw [e.map_sep (P' := fun x => app r (app (g : V) x) = succ ∅) fun x _ => ?_, e.map_Vs_omega]
      · exact ext fun x => by
          rw [mem_sep]
          exact ⟨fun h => (hr x h.1).1 h.2, fun h => ⟨hC x h, (hr x (hC x h)).2 h⟩⟩
      · rw [← e.eq_iff, e.map_app, e.map_app, e.map_succ, e.map_empty]; rfl
    exact h1 ▸ (sep (Vs omega) fun x => app (InL.base r) (app g' x) = succ ∅).property

/-- The transitive collapse of a countable set is constructible from a real: the real codes the
membership relation between the terms of an enumeration of the set. -/
theorem exists_real_inL_clp {Y : V} (hY : Y ≼ᶜ omega) : ∃ r, r ∈ Rl V ∧ InL r (clp Y) := by
  by_cases h0 : ∃ y, y ∈ Y
  · obtain ⟨y₀, hy₀⟩ := h0
    obtain ⟨e, -, he, he'⟩ := exists_enum_omega y₀ hY
    have heY : ∀ i, i ∈ (omega : V) → app e i ∈ Y := fun i hi =>
      (he i hi).elim id fun h => h ▸ hy₀
    have hω : ∀ i, i ∈ (omega : V) → i ∈ Vs (omega : V) := fun i => ord_mem_Vs isLim_omega
    obtain ⟨r, hr, h⟩ := exists_real_inL (C := sep (prod omega omega) fun w =>
        app e (pfst w) ∈ app e (psnd w)) fun w hw => by
      obtain ⟨i, j, hi, hj, rfl⟩ := mem_prod.1 ((mem_sep).1 hw).1
      exact opair_mem_Vs isLim_omega (hω i hi) (hω j hj)
    refine ⟨r, hr, inL_clp (v := app e) (InL.ord r isOrd_omega) h heY he' fun i j hi hj => ?_⟩
    rw [mem_sep, opair_mem_prod, pfst_opair, psnd_opair, and_iff_right ⟨hi, hj⟩]
  · obtain ⟨r, hr, -⟩ := exists_real_inL (V := V) (C := ∅) fun z hz => (notMem_empty z hz).elim
    refine ⟨r, hr, ?_⟩
    rw [show clp Y = ∅ from eq_empty_iff.2 fun z hz => by
      obtain ⟨y, hy, -⟩ := mem_clp.1 hz
      exact h0 ⟨y, hy⟩]
    exact InL.ord r isOrd_empty

end ZFC

end SetModel
