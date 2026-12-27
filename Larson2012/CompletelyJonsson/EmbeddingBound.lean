module

public import Larson2012.CompletelyJonsson.Basic

/-!
# Generic embeddings that map a cardinal into itself

* `j_mem_of_isComplJonsson`: if `α` is completely Jónsson, then every generic embedding `j` induced
  by `ℙ_{<α}` maps the ordinals below `α` to ordinals below `α`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] {α : V}

/-- For a completely Jónsson `α`, each generic embedding from `ℙ_{<α}` maps `α` into `α`. For
`ζ < α` and a condition `b`, the elements `X` of the stationary set of Definition 2.1 for `b` have
`|X ∩ α| = α`, so that `ζ = ot(X ∩ y)` for some `y ∈ X ∩ α`. By normality `y` is constant on a
stationary set, which forces `j(ζ) = y` by Exercise 1.13. -/
theorem j_mem_of_isComplJonsson (hα : IsComplJonsson α) {h : Suits none α}
    (G : Generic (towF none α h)) {ζ : V} (hζ : ζ ∈ α) :
    ∃ β, β ∈ α ∧ (uf G).j ζ = wf G β := by
  have hαO : IsOrd α := h.lim.1
  obtain ⟨p, hp⟩ := G.exists_mem
  obtain ⟨c, hc, -, β, hβ, h1, h2⟩ := gen_dense hp (D := fun c => ∃ β, β ∈ α ∧ β ⊆ sUnion c ∧
      ∀ X, X ∈ c → ζ = ot (X ∩ β)) fun b hb _ => by
    obtain ⟨hbα, hst⟩ := mem_tow_none.1 hb
    have hS := hα.2 b hb
    have hU := stat_sUnion hS
    obtain ⟨f, hf, hf'⟩ := exists_fn (R := fun X y => y ∈ X ∧ y ∈ α ∧ ζ = ot (X ∩ y))
      (jonssonSet α b) fun X hX => by
        have h3 := ((mem_sep (by prove_def)).1 hX).2.2
        have hO : ∀ x, x ∈ X ∩ α → IsOrd x := fun x hx => hαO.mem (mem_inter.1 hx).2
        have h4 : ζ ∈ ot (X ∩ α) := by rw [ot_inter_eq hα.1.1.isCard h3]; exact hζ
        obtain ⟨y, hy, h5⟩ := (mem_ot_iff hO).1 h4
        obtain ⟨hyX, hyα⟩ := mem_inter.1 hy
        refine ⟨y, hyX, hyα, h5.trans (congrArg ot (SetModel.ext fun z => ?_))⟩
        simp only [mem_inter]
        exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hαO.1 _ hyα _ h.2⟩, h.2⟩⟩
    obtain ⟨β, -, h3⟩ := lemma1_4 (a := jonssonSet α b) (by rw [Stat, hU]; exact hS)
      fun X hX => (hf' X hX).1
    rw [hU] at h3
    obtain ⟨g, hg⟩ := exists_closedSeq_const (X := Vs α) (x := ∅)
      (ord_subset_Vs_self hαO _ (empty_mem_lim h.lim))
    obtain ⟨X, hX, -, -⟩ := (isStatIn_iff.1 h3).2.2 g hg.1
    have hβα : β ∈ α := by
      obtain ⟨h4, h5⟩ := (mem_sep (by prove_def)).1 hX
      exact h5 ▸ (hf' X h4).2.1
    -- a level of `V_α` that contains `b` and `β`
    have hηα : succ (rk b ∪ β) ∈ α :=
      h.lim.2.2 _ (hαO.union_mem ((mem_Vs hαO).1 hbα) hβα)
    have hηO : IsOrd (succ (rk b ∪ β)) := hαO.mem hηα
    have hη0 : Vs (succ (rk b ∪ β)) ≠ ∅ := nonempty_iff.2 ⟨β, ord_subset_Vs_self hηO _
      (((hαO.mem hβα).mem_succ_iff ((isOrd_rk b).union (hαO.mem hβα))).2
        fun z hz => mem_union.2 (.inr hz))⟩
    have h6 := lemma1_3_1 hη0 (Vs_mono hηO hαO (hαO.1 _ hηα)) h3
    have hbη : b ∈ Vs (succ (rk b ∪ β)) := (mem_Vs hηO).2
      (((isOrd_rk b).mem_succ_iff ((isOrd_rk b).union (hαO.mem hβα))).2
        fun z hz => mem_union.2 (.inl hz))
    obtain ⟨h7, h8⟩ := mem_tow_of_isStatIn_Vs h.lim hηα (fun Z hZ => by
      obtain ⟨B, -, rfl⟩ := (mem_repl (by prove_def)).1 hZ
      exact mem_power.2 fun z hz => (mem_inter.1 hz).2) h6
    have hβη : β ⊆ Vs (succ (rk b ∪ β)) := fun z hz => ord_subset_Vs_self hηO _
      (mem_succ.2 (.inl (mem_union.2 (.inr hz))))
    have hbU : sUnion b ⊆ Vs (succ (rk b ∪ β)) := sUnion_subset_Vs hηO hbη
    refine ⟨_, h7, ⟨h8.symm ▸ hbU, fun Z hZ => ?_⟩, β, hβα, h8.symm ▸ hβη, fun Z hZ => ?_⟩
    · obtain ⟨B, hB, rfl⟩ := (mem_repl (by prove_def)).1 hZ
      have h9 := ((mem_sep (by prove_def)).1 ((mem_sep (by prove_def)).1 hB).1).2.1
      rwa [show B ∩ Vs (succ (rk b ∪ β)) ∩ sUnion b = B ∩ sUnion b from SetModel.ext fun z => by
        simp only [mem_inter]; exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hbU z h.2⟩, h.2⟩⟩]
    · obtain ⟨B, hB, rfl⟩ := (mem_repl (by prove_def)).1 hZ
      obtain ⟨h9, h10⟩ := (mem_sep (by prove_def)).1 hB
      have h11 := (hf' B h9).2.2
      rw [h10] at h11
      rw [h11]
      refine congrArg ot (SetModel.ext fun z => ?_)
      simp only [mem_inter]; exact ⟨fun h => ⟨⟨h.1, hβη z h.2⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
  refine ⟨β, hβ, (j_wf_iff_onLevel hc (hαO.mem hβ) h1).2.1.2 ?_⟩
  rw [show sep c (fun X => ζ = ot (X ∩ β)) = c from ext fun X => ⟨fun hX => ((mem_sep).1 hX).1,
    fun hX => (mem_sep).2 ⟨hX, h2 X hX⟩⟩]
  exact ⟨hc, rfl⟩

end Larson2012
