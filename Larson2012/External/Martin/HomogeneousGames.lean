module

public import Larson2012.Basic.HomogeneousSets.Bridges

/-!
# Games on homogeneously Suslin sets

* D. A. Martin, *Measurable cardinals and analytic games*, Fund. Math. 66 (1970), 287–291.
* I. Neeman, *Determinacy in L(ℝ)*, Handbook of Set Theory, Section 4.

Martin's proof for analytic games has the auxiliary game, in which one player also gives ordinals,
and the integration of a strategy for the other player. The theorem for homogeneously Suslin sets is
that of Neeman's Section 4, and the definition of these sets is due independently to Kechris and
Martin.

* `IsHomSuslin.isDet`: the games with a homogeneously Suslin payoff set are determined.

The argument is that of `SetModel.IsHomSys.isDet`, for the measures `μ_s` of Definition 8.5, which
project to each other only along the elements of the set. Let `T` be the tree of the measures
(`exists_tree_of_measures`). In the auxiliary game the player on `E` also builds a branch of `T`.
This game is determined, since it is closed for this player. A winning strategy of this player in
the auxiliary game gives a winning strategy in the game on `A`. If the other player wins the
auxiliary game, then this player plays in the game on `A` at the position `s` the move that the
auxiliary strategy makes at `(s, u)` for `μ_s`-almost all `u`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] {A : V}

/-- **Martin's theorem on homogeneously Suslin sets.** The games with a homogeneously Suslin payoff
set are determined. -/
theorem IsHomSuslin.isDet {ω₁ : V} (h1 : IsOmega1 ω₁) (hA : IsHomSuslin ω₁ A) (E : V) :
    IsDet omega E A := by
  obtain ⟨hAR, Z, μ, hU, hA⟩ := hA
  have hω : omega ∈ ω₁ := (h1.2 _).2 ⟨isOrd_omega, .refl _⟩
  have hκ : IsLim ω₁ := h1.smallCard.1.1
  have hωκ : omega ⊆ ω₁ := hκ.1.1 _ hω
  obtain ⟨T, htree, hres, hcoh, hlarge, hproj⟩ :=
    exists_tree_of_measures hκ hω (ord_mem_Vs hκ hω) hU
  have hAT : A = projM T omega Z := ext fun x => by
    rw [hproj]
    exact ⟨fun hx => ⟨mem_Rl.1 (hAR x hx), (hA x (hAR x hx)).1 hx⟩, fun ⟨h2, h3⟩ =>
      (hA x (mem_Rl.2 h2)).2 h3⟩
  rw [hAT]
  have h00 := empty_mem_omega (V := V)
  obtain ⟨W, r, -, hW, hW'⟩ :=
      exists_inductive_set T (Φ := fun p X => LoseStep E omega Z T p X)
        (by prove_def) fun p X X' hX hp =>
    ⟨fun hE a b ha hb hT => hX _ (hp.1 hE a b ha hb hT),
      fun hE => (hp.2 hE).imp fun a ha => ⟨ha.1, fun b hb hT => hX _ (ha.2 b hb hT)⟩⟩
  by_cases h0 : opair ∅ ∅ ∈ T ∧ opair (∅ : V) ∅ ∉ W
  · exact .inl (exists_wins_of_notMem h00 htree hW' h0.1 h0.2)
  refine .inr ?_
  -- the strategy in the auxiliary game
  obtain ⟨g, -, hg⟩ :=
    exists_fn (R := fun p a =>
      a ∈ (omega : V) ∧ (p ∈ W → dom (pfst p) ∉ E →
        ∀ b, b ∈ Z → nxt p a b ∈ T → nxt p a b ∈ W ∧ app r (nxt p a b) ∈ app r p)) T fun p _ => by
      by_cases hp : p ∈ W ∧ dom (pfst p) ∉ E
      · obtain ⟨a, ha, h2⟩ := (hW p hp.1).2.2 hp.2
        exact ⟨a, ha, fun _ _ b hb hT => (mem_sep).1 (h2 b hb hT)⟩
      · exact ⟨∅, h00, fun h2 h3 => (hp ⟨h2, h3⟩).elim⟩
  -- the strategy that is constant almost everywhere
  obtain ⟨σ, hσ, hσ'⟩ :=
      exists_fn (R := fun s a => a ∈ (omega : V) ∧ (Cohr Z μ s →
        sep (funcs (dom s) Z) (fun u => app g (opair s u) = a) ∈ app μ s))
        (FinSeq omega) fun s hs => by
    by_cases hc : Cohr Z μ s
    · obtain ⟨a, ha, h2⟩ := (hU s hs).exists_const hωκ (I := omega)
        (F := fun u => app g (opair s u)) ⟨_, hω, .refl _⟩
          ((hU s hs).ae_mono (hlarge s hs hc) fun u _ hu => (hg _ hu).1)
      exact ⟨a, ha, fun _ => h2⟩
    · exact ⟨∅, h00, fun h => (hc h).elim⟩
  refine ⟨σ, hσ.isFunc fun s hs => (hσ' s hs).1, fun x hx hfol =>
    mem_sdiff.2 ⟨mem_funcs.2 hx, fun hxA => ?_⟩⟩
  obtain ⟨-, htow, hc⟩ := (hproj x).1 hxA
  have hd : ∀ k, k ∈ (omega : V) → dom (rst x k) = k :=
    fun k hk => (hx.rst (mem_omega_subset hk)).dom_eq
  have hcx := (isMeasTower_iff_cohr hx fun s hs => (hU s hs).of_subset hωκ).1 htow
  have ha : ∀ n, n ∈ (omega : V) → app (lam omega fun i => app μ (rst x i)) n = app μ (rst x n) :=
    fun n hn => app_lam hn
  -- a play of the auxiliary game
  obtain ⟨t, htY, h3⟩ := hc.exists_thread (R := fun k u => opair (rst x k) u ∈ T ∧
      ∀ i, i ∈ k → i ∉ E → app g (opair (rst x i) (rst u i)) = app x i) fun k hk => by
    have h2 := hlarge _ (hx.rst_mem_FinSeq hk) (hcx k hk)
    have hUk := hU _ (hx.rst_mem_FinSeq hk)
    rw [ha k hk]
    rw [hd k hk] at h2 hUk
    refine hUk.ae_and hωκ h2 (hUk.ball ⟨k, hκ.1.trans hk hω, .refl _⟩
      (R := fun i u => i ∉ E → app g (opair (rst x i) (rst u i)) = app x i) fun i hi => ?_)
    by_cases hE : i ∈ E
    · exact hUk.ae_of_forall fun _ _ h => (h hE).elim
    have hiω := mem_omega_subset hk i hi
    have h4 := (hσ' _ (hx.rst_mem_FinSeq hiω)).2 (hcx i hiω)
    rw [← hfol i hiω (mem_sdiff.2 ⟨hiω, hE⟩), hd i hiω, ← ha i hiω] at h4
    have h5 := (htow.2 i k hk hi _ fun u hu => ((mem_sep).1 hu).1).1 h4
    rw [ha k hk] at h5
    exact hUk.ae_mono h5 fun u _ hu _ => ((mem_sep).1 hu).2
  have h3' : ∀ k, k ∈ (omega : V) → opair (rst x k) (rst t k) ∈ T ∧
      (k ∉ E → app g (opair (rst x k) (rst t k)) = app x k) := fun k hk => by
    refine ⟨(h3 k hk).1, fun hE => ?_⟩
    have h4 := (h3 _ (succ_mem_omega hk)).2 k (by simp) hE
    rwa [rst_rst fun z hz => mem_succ.2 (.inl hz)] at h4
  have hstep : ∀ k, k ∈ (omega : V) → opair (rst x k) (rst t k) ∈ W →
      opair (rst x (succ k)) (rst t (succ k)) ∈ W ∧
        app r (opair (rst x (succ k)) (rst t (succ k))) ∈ app r (opair (rst x k) (rst t k)) :=
        fun k hk hkW => by
    have h4 := (h3' _ (succ_mem_omega hk)).1
    rw [← nxt_rst hx htY hk] at h4 ⊢
    by_cases hE : k ∈ E
    · exact (mem_sep).1 ((hW _ hkW).2.1 (by rwa [pfst_opair, hd k hk]) _ _ (hx.app_mem hk)
        (htY.app_mem hk) h4)
    · have h5 := (hg _ (h3' k hk).1).2 hkW (by rwa [pfst_opair, hd k hk]) _ (htY.app_mem hk)
      rw [(h3' k hk).2 hE] at h5
      exact h5 h4
  have hWk : ∀ k, k ∈ (omega : V) → opair (rst x k) (rst t k) ∈ W := fun k hk => by
    refine omega_induction (P := fun k => opair (rst x k) (rst t k) ∈ W) (by prove_def)
      ?_ (fun k hk ih => (hstep k hk ih).1) hk
    have h4 := (h3' ∅ empty_mem_omega).1
    rw [rst_empty, rst_empty] at h4 ⊢
    by_contra hcon
    exact h0 ⟨h4, hcon⟩
  exact not_descending_from (F := fun k => app r (opair (rst x k) (rst t k))) (by prove_def)
    empty_mem_omega fun k hk _ => (hstep k hk (hWk k hk)).2

end Larson2012
