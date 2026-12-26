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
`L(X)`, then the values of the transitive collapse of `Y` belong to `L(X)`, because `L(X)` can form
the collapse of the relation (`inL_col`). Each subset of `V_ω` belongs to `L(r)` for some real `r`
(`exists_real_inL`), because `L(∅)` contains an injection of `V_ω` into `ω`.

A relation `C` on the pairs of a natural number and a finite sequence of natural numbers codes a
relation `OrderRel κ C` on the pairs of a natural number and a finite sequence of elements of the
ordinal `κ`, and `L(X)` contains the coded relation if it contains `C` (`inL_orderRel`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] {n : ℕ}

section ZF

variable [IsZF V] {X : V}

/-- The transitive collapse of `Y` can be computed in `L(X)` from a presentation of `(Y, ∈)`. -/
theorem inL_col {S E Y : V} {v : V → V} (hS : InL X S) (hE : InL X E)
    (hv : ∀ a, a ∈ S → v a ∈ Y) (hv' : ∀ y, y ∈ Y → ∃ a, a ∈ S ∧ v a = y)
    (h : ∀ a b, a ∈ S → b ∈ S → (v a ∈ v b ↔ opair a b ∈ E))
    (hvd : DT fun c : Fin 1 → V => v (c 0) := by prove_def) {y : V} (hy : y ∈ Y) :
    InL X (col Y y) := by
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
  obtain ⟨a', ha', rfl⟩ := hv' y hy
  obtain ⟨a, ha, rfl⟩ := hSe ha'
  exact key _ _ ha' rfl ▸ (e.map_app c a).symm ▸ (app c a).property

/-! ### Relations coded by a relation on finite sequences of natural numbers -/

/-- The relation on the pairs of a natural number and a finite sequence of elements of `κ` that is
coded by the relation `C` on the pairs of a natural number and a finite sequence of natural numbers:
the sequences are the compositions of an increasing sequence with sequences related by `C`. -/
def OrderRel (κ C a b : V) : Prop :=
  ∃ k, k ∈ (omega : V) ∧ ∃ u, u ∈ FinSeq κ ∧ (IsInc u k κ ∧ ∃ p, p ∈ FinSeq k ∧ ∃ q, q ∈ FinSeq k ∧
    (psnd a = cmp u p ∧ psnd b = cmp u q ∧ opair (opair (pfst a) p) (opair (pfst b) q) ∈ C))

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

/-- The relation coded by an element of `L(r)` belongs to `L(r)`. -/
theorem inL_orderRel {κ C r : V} (hκ : IsOrd κ) (hC : InL r C) :
    InL r (sep (prod (prod omega (FinSeq κ)) (prod omega (FinSeq κ)))
      fun w => OrderRel κ C (pfst w) (psnd w)) := by
  let e := InL.emb r
  let κ' : classSub (InL r) := ⟨κ, InL.ord r hκ⟩
  let C' : classSub (InL r) := ⟨C, hC⟩
  have h1 : e (sep (prod (prod omega (FinSeq κ')) (prod omega (FinSeq κ')))
      fun w => OrderRel κ' C' (pfst w) (psnd w)) =
      sep (prod (prod omega (FinSeq κ)) (prod omega (FinSeq κ)))
        fun w => OrderRel κ C (pfst w) (psnd w) := by
    rw [e.map_sep (P' := fun w => OrderRel κ C (pfst w) (psnd w)) fun w _ => ?_]
    · simp only [e.map_prod, e.map_omega, e.map_FinSeq]; rfl
    · rw [← e.map_pfst, ← e.map_psnd]
      exact e.orderRel_iff (κ := κ') (C := C')
  exact h1 ▸ (sep (prod (prod omega (FinSeq κ')) (prod omega (FinSeq κ')))
    fun w => OrderRel κ' C' (pfst w) (psnd w)).property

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

end ZFC

end SetModel
