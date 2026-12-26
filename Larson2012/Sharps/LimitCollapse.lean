module

public import Larson2012.Sharps.LimitModel
public import Larson2012.Wellfoundedness.Closure

/-!
# The limit model for a Woodin cardinal

* `IsLimModel.exists_emb`: the limit model `N` of Section 7 embeds elementarily in `Ult(V, G)`.
* `IsLimModel.exists_collapse`: if `α` is a Woodin cardinal, then `N` is isomorphic to a transitive
  class of `V[G]`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

namespace IsLimModel

variable {V : Type u} [L.Structure V] [IsZFC V] {d α : V} {h : Suits none α}
  {G : Generic (towF none α h)} {h' : ∀ i, i ∈ (omega : V) → Suits (some omega) (app d i)}
  {G' : ∀ i hi, Generic (towF (some omega) (app d i) (h' i hi))} {N : Type u} [L.Structure N]
  {jN : V ↪ₑ[L] N} {k : ∀ i hi, (uf (G' i hi)).Ult ↪ₑ[L] N}

theorem gen_mono (hd : IsWoodinSeq d) (hN : IsLimModel G h' G' N jN k) {i l b : V}
    (hi : i ∈ (omega : V)) (hl : l ∈ (omega : V)) (hil : i ⊆ l) (hb : b ∈ G' i hi) :
    b ∈ G' l hl := by
  obtain ⟨h1, h2⟩ := (hN.trace i hi b).1 hb
  refine (hN.trace l hl b).2 ⟨h1, ?_⟩
  rcases ((isOrd_of_mem_omega hi).subset_iff (isOrd_of_mem_omega hl)).1 hil with h3 | rfl
  · exact tow_subset_tow (isOrd_woodinSeq hd hl) (woodinSeq_mono hd hl i h3) b h2
  · exact h2

/-- Finitely many elements of `N` are classes of functions of one of the ultrapowers. -/
theorem exists_index (hd : IsWoodinSeq d) (hN : IsLimModel G h' G' N jN k) {n : ℕ} (x : Fin n → N) :
    ∃ l hl, ∀ t, ∃ f b, b ∈ G' l hl ∧ IsFn f b ∧ x t = k l hl (cl (G' l hl) f) := by
  induction n with
  | zero => exact ⟨∅, empty_mem_omega, fun t => t.elim0⟩
  | succ n ih =>
    obtain ⟨i, hi, h1⟩ := ih (Fin.init x)
    obtain ⟨j, hj, v, hv⟩ := hN.surj (x (Fin.last n))
    obtain ⟨f, rfl⟩ := (uf (G' j hj)).cls_surjective v
    have hl := isOrd_omega.union_mem hi hj
    refine ⟨i ∪ j, hl, fun t => Fin.lastCases ?_ (fun t => ?_) t⟩
    · refine ⟨f.val, _, hN.gen_mono hd hj hl (fun z hz => mem_union.2 (.inr hz)) f.dm_mem, f.isFn,
        ?_⟩
      rw [hN.factor j _ hj hl _ _ (fun z hz => mem_union.2 (.inr hz)) f.dm_mem f.isFn]
      exact hv.trans (congrArg (k j hj) (cl_eq_cls f.dm_mem f.isFn).symm)
    · obtain ⟨f, b, hb, hf, h2⟩ := h1 t
      refine ⟨f, b, hN.gen_mono hd hi hl (fun z hz => mem_union.2 (.inl hz)) hb, hf, ?_⟩
      rw [hN.factor i _ hi hl _ _ (fun z hz => mem_union.2 (.inl hz)) hb hf]
      exact h2

/-- The limit model embeds in the generic ultrapower by `G`. -/
theorem exists_emb (hd : IsWoodinSeq d) (hN : IsLimModel G h' G' N jN k) :
    ∃ m : N ↪ₑ[L] (uf G).Ult, ∀ i hi f b, b ∈ G' i hi → IsFn f b →
      m (k i hi (cl (G' i hi) f)) = cl G f := by
  have h1 : ∀ x : N, ∃ f, ∃ i hi b, b ∈ G' i hi ∧ IsFn f b ∧ x = k i hi (cl (G' i hi) f) :=
    fun x => by
      obtain ⟨i, hi, h1⟩ := hN.exists_index hd ![x]
      obtain ⟨f, b, h2⟩ := h1 0
      exact ⟨f, i, hi, b, h2⟩
  choose F hF using h1
  have hG : ∀ i hi b, b ∈ G' i hi → b ∈ G := fun i hi b hb => ((hN.trace i hi b).1 hb).1
  -- the value does not depend on the representative
  have h2 : ∀ x l hl f b, b ∈ G' l hl → IsFn f b → x = k l hl (cl (G' l hl) f) →
      cl G (F x) = cl G f := fun x l hl f b hb hf h3 => by
    obtain ⟨i, hi, b', hb', hf', h4⟩ := hF x
    have hm := isOrd_omega.union_mem hi hl
    have hbm := hN.gen_mono hd hl hm (fun z hz => mem_union.2 (.inr hz)) hb
    have hbm' := hN.gen_mono hd hi hm (fun z hz => mem_union.2 (.inl hz)) hb'
    have h5 : cl (G' _ hm) (F x) = cl (G' _ hm) f := (k _ hm).injective (by
      rw [hN.factor i _ hi hm _ _ (fun z hz => mem_union.2 (.inl hz)) hb' hf',
        hN.factor l _ hl hm _ _ (fun z hz => mem_union.2 (.inr hz)) hb hf, ← h3, ← h4])
    obtain ⟨c, hc, h6⟩ := (cl_eq_iff hbm' hbm hf' hf).1 h5
    exact (cl_eq_iff (hG _ _ _ hbm') (hG _ _ _ hbm) hf' hf).2 ⟨c, hG _ _ _ hc, h6⟩
  refine ⟨elemOf (fun x => cl G (F x)) fun n φ x => ?_, fun i hi f b hb hf =>
    h2 _ i hi f b hb hf rfl⟩
  obtain ⟨l, hl, h3⟩ := hN.exists_index hd x
  choose f b hb hf h4 using h3
  rw [show (fun t => cl G (F (x t))) = fun t =>
      liftUlt (J := uf (G' l hl)) (J' := uf G) (hG l hl) (cl (G' l hl) (f t)) from funext fun t =>
        (h2 _ l hl _ _ (hb t) (hf t) (h4 t)).trans (liftUlt_cl (hG l hl) (hb t) (hf t)).symm,
    show x = fun t => k l hl (cl (G' l hl) (f t)) from funext h4]
  exact (realize_emb (liftUlt _) φ _).trans (realize_emb (k l hl) φ _).symm

/-- The elements of `N` with a representative in a level of `V` form a set of `V[G]` in the collapse
of `Ult(V, G)`. -/
theorem exists_level [IsZF N] (hd : IsWoodinSeq d) (hN : IsLimModel G h' G' N jN k)
    {m : N ↪ₑ[L] (uf G).Ult} (hm : ∀ i hi f b, b ∈ G' i hi → IsFn f b →
      m (k i hi (cl (G' i hi) f)) = cl G f) {π : (uf G).Ult → G.Ext} (hπ : IsCollOf G π) (x : N) :
    ∃ A : G.Ext, IsCov (fun y => π (m y)) A ∧ π (m x) ∈ A := by
  obtain ⟨i, hi, h1⟩ := hN.exists_index hd ![x]
  obtain ⟨f, b, hb, hf, h2⟩ := h1 0
  obtain ⟨l, hl, hfl, -⟩ := exists_add_omega (isOrd_rk f)
  replace hfl := (mem_Vs hl.1).2 hfl
  let S : V := bigU omega fun i => fnS (tow (some omega) (app d i)) (Vs l)
  have hS : ∀ f, f ∈ S ↔ ∃ i, i ∈ (omega : V) ∧ f ∈ fnS (tow (some omega) (app d i)) (Vs l) :=
    fun f => mem_bigU (by prove_def)
  obtain ⟨g, hg⟩ := hπ.amenable S
  let A : G.Ext := sep (ran g) fun y => ∃ f, f ∈ G.chkEmb S ∧ dom f ∈ G.gen ∧ opair f y ∈ g
  -- the set of the elements with a representative in `V_l`
  have hA : ∀ w, w ∈ A ↔ ∃ i hi f, f ∈ fnS (tow (some omega) (app d i)) (Vs l) ∧ dom f ∈ G' i hi ∧
      w = π (m (k i hi (cl (G' i hi) f))) := fun w => by
    rw [show w ∈ A ↔ _ from mem_sep]
    constructor
    · rintro ⟨-, f, hf, hfG, hfw⟩
      obtain ⟨f, hf', rfl⟩ := G.chkEmb.mem_map.1 hf
      rw [← G.chkEmb.map_dom] at hfG
      have h3 := G.chk_mem_gen.1 hfG
      obtain ⟨i, hi, h4⟩ := (hS f).1 hf'
      have h5 := mem_fnS.1 h4
      have h6 : dom f ∈ G' i hi := (hN.trace i hi _).2 ⟨h3, h5.1⟩
      refine ⟨i, hi, f, h4, h6, ?_⟩
      rw [hm i hi f _ h6 h5.2.1]
      exact (hg f hf' ⟨_, h3, h5.2.1⟩ w).1 hfw
    · rintro ⟨i, hi, f, hf, hfG, rfl⟩
      have h5 := mem_fnS.1 hf
      have h3 := ((hN.trace i hi _).1 hfG).1
      have hf' : f ∈ S := (hS f).2 ⟨i, hi, hf⟩
      have h6 := (hg f hf' ⟨_, h3, h5.2.1⟩ _).2 rfl
      rw [hm i hi f _ hfG h5.2.1]
      exact ⟨mem_ran.2 ⟨_, h6⟩, _, G.chkEmb.mem_iff.2 hf', by
        rw [← G.chkEmb.map_dom]; exact G.chk_mem_gen.2 h3, h6⟩
  refine ⟨A, ⟨fun w hw => ?_, fun y z hy hz => ?_⟩,
    (hA _).2 ⟨i, hi, f, mem_fnS.2 ⟨?_, ?_, fun x hx => app_mem_Vs hl hfl⟩, ?_, ?_⟩⟩
  · obtain ⟨i, hi, f, -, -, h3⟩ := (hA w).1 hw
    exact ⟨_, h3⟩
  · obtain ⟨i, hi, f, hf, hfG, h3⟩ := (hA _).1 hy
    have hyf : y = k i hi (cl (G' i hi) f) := m.injective (hπ.injective h3)
    obtain ⟨j, hj, h4⟩ := hN.exists_index hd ![z]
    obtain ⟨f₁, b₁, hb₁, hf₁, h5⟩ := h4 0
    have hl' := isOrd_omega.union_mem hi hj
    have h6 := hN.gen_mono hd hi hl' (fun z hz => mem_union.2 (.inl hz)) hfG
    have h7 := hN.gen_mono hd hj hl' (fun z hz => mem_union.2 (.inr hz)) hb₁
    have h8 := mem_fnS.1 hf
    have hff : f ∈ fnS (tow (some omega) (app d (i ∪ j))) (Vs l) :=
      mem_fnS.2 ⟨((hN.trace _ hl' _).1 h6).2, h8.2⟩
    have hz' : z = k _ hl' (cl (G' _ hl') f₁) := by
      rw [hN.factor j _ hj hl' _ _ (fun z hz => mem_union.2 (.inr hz)) hb₁ hf₁]; exact h5
    have hy' : y = k _ hl' (cl (G' _ hl') f) := by
      rw [hN.factor i _ hi hl' _ _ (fun z hz => mem_union.2 (.inl hz)) hfG h8.2.1]; exact hyf
    have h9 : cl (G' _ hl') f₁ ∈ cl (G' _ hl') f :=
      (UP.map_iff (P := fun _ c => c 0 ∈ c 1) (by prove_up) (k _ hl') ![_, _]).1
        (by rw [hz', hy'] at hz; exact hz)
    rw [cl_eq_cls h7 hf₁, cl_eq_cls h6 h8.2.1] at h9
    obtain ⟨f₂, h10, h11⟩ :=
      exists_fnS_of_mem (isTrans_Vs hl.1) ⟨∅, ord_mem_Vs hl (empty_mem_lim hl)⟩
      (f := ⟨f, _, h6, h8.2.1⟩) hff h9
    refine (hA _).2 ⟨_, hl', f₂.val, h10, ?_, ?_⟩
    · have := f₂.dm_mem
      rwa [← f₂.isFn.dom_eq] at this
    · rw [hz', cl_eq_cls h7 hf₁, cl_eq_cls f₂.dm_mem f₂.isFn]
      exact congrArg (fun u => π (m (k _ hl' u))) h11.symm
  · rw [hf.dom_eq]; exact (hN.trace i hi b).1 hb |>.2
  · rw [hf.dom_eq]; exact hf
  · rw [hf.dom_eq]; exact hb
  · rw [← h2]; rfl

/-- **Section 7**, `N` for a transitive collapse of `Ult(V, G)`: the limit model is isomorphic to a
transitive class of `V[G]`. The embedding `j` of `V` in this class fixes the
hereditarily finite sets, and `β ≤ j(β)` for every ordinal `β`. -/
theorem exists_collapse [IsZF N] (hd : IsWoodinSeq d) (hN : IsLimModel G h' G' N jN k)
    {π : (uf G).Ult → G.Ext} (hπ : IsCollOf G π) :
    ∃ σ : EndEmb N G.Ext, (∀ x, x ∈ Vs (omega : V) → σ (jN x) = G.chkEmb x) ∧
      ∀ β, IsOrd β → G.chkEmb β ⊆ σ (jN β) := by
  obtain ⟨m, hm⟩ := hN.exists_emb hd
  have hmm : ∀ x y, m x ∈ m y ↔ x ∈ y := fun x y =>
    UP.map_iff (P := fun _ c => c 0 ∈ c 1) (by prove_up) m ![x, y]
  have hmj : ∀ x, m (jN x) = (uf G).j x := fun x => by
    obtain ⟨a, ha⟩ := (G' ∅ empty_mem_omega).exists_mem
    rw [← hN.comm ∅ empty_mem_omega, ← cl_const ha x, hm ∅ empty_mem_omega _ a ha (isFn_lam a),
      cl_const ((hN.trace _ _ _).1 ha).1 x]
  have hjj : ∀ x y, jN x ∈ jN y ↔ x ∈ y := fun x y => by rw [← hmm, hmj, hmj, j_mem_j_iff]
  have hρ : ∀ x y, π (m x) ∈ π (m y) ↔ x ∈ y := fun x y => by rw [hπ.mem_iff, hmm]
  have h0 : ∀ x : N, ∃ A : G.Ext, IsCov (fun y => π (m y)) A ∧ π (m x) ∈ A := fun x =>
    hN.exists_level hd hm hπ x
  obtain ⟨σ, hσ⟩ := exists_covered_collapse (i := fun x => π (m x)) hρ
    (fun x y h => m.injective (hπ.injective h)) h0
  refine ⟨σ, fun x hx => ?_, fun β hβ => ?_⟩
  · obtain ⟨A, hA, h1⟩ := h0 (jN (Vs omega))
    have h4 : ∀ y, y ∈ Vs (omega : V) → π (m (jN y)) = G.chkEmb y := fun y hy => by
      rw [hmj, j_eq_wf_of_mem_Vs_omega hy,
        hπ.map_wf (Vs_mono isOrd_omega h.lim.1 (h.lim.1.1 _ h.omega_mem) y hy)]
    have h5 : ∀ y, y ∈ Vs (omega : V) → G.chkEmb y ∈ A := fun y hy => by
      rw [← h4 y hy]; exact hA.down _ _ h1 ((hjj _ _).2 hy)
    rw [hσ _ A hA (by rw [h4 x hx]; exact h5 x hx), h4 x hx]
    refine col_eq_self (x := G.chkEmb (Vs omega)) (G.chkEmb.isTrans_iff.2 (isTrans_Vs isOrd_omega))
      (G.chkEmb.forall_mem.2 h5) (G.chkEmb.subset_iff.2 (isTrans_Vs isOrd_omega x hx))
  · obtain ⟨A, hA, h1⟩ := h0 (jN (succ β))
    have h4 : ∀ γ, γ ∈ succ β → π (m (jN γ)) ∈ A := fun γ hγ =>
      hA.down _ _ h1 ((hjj _ _).2 hγ)
    let i := G.chkEmb
    obtain ⟨c, -, hc⟩ := hπ.exists_jmap (succ β)
    have h5 : ∀ γ, γ ∈ succ β → σ (jN γ) = col A (app c (i γ)) := fun γ hγ => by
      rw [hσ _ A hA (h4 γ hγ), hc γ hγ, hmj]
    by_contra hcon
    obtain ⟨x, hx, hxy, hmin⟩ := exists_minimal (x := i (succ β))
      (P := fun x => ¬ x ⊆ col A (app c x))
      ⟨i β, i.mem_iff.2 (by simp), by rwa [← h5 β (by simp)]⟩
    obtain ⟨γ, hγ, rfl⟩ := i.mem_map.1 hx
    rw [← h5 γ hγ] at hxy
    refine hxy fun z hz => ?_
    obtain ⟨ξ, hξ, rfl⟩ := i.mem_map.1 hz
    have hγO := hβ.succ.mem hγ
    have hξβ := hβ.succ.trans hξ hγ
    have h6 : i ξ ⊆ σ (jN ξ) := by
      by_contra h7
      exact hmin _ hz (i.mem_iff.2 hξβ) (by rwa [← h5 ξ hξβ])
    have h7 : IsOrd (jN γ) := (UP.map_iff (P := fun _ c => IsOrd (c 0)) (by prove_up) jN ![γ]).2 hγO
    exact (i.isOrd_iff.2 (hγO.mem hξ)).mem_of_subset_of_mem (σ.isOrd_iff.2 h7) h6
      (σ.mem_iff.2 ((hjj _ _).2 hξ))
end IsLimModel

end Larson2012
