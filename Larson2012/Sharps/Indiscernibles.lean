module

public import Larson2012.Sharps.Height
public import Larson2012.Basic.SetTheory.ElementaryModels

/-!
# Order preserving maps of indiscernibles (Section 7)

Let `L_β(A)` and `L_β'(A)`, with the sets `I` and `I'` of indiscernibles, be models of the same
theory `B`, and let `σ` be an order preserving relation between `I` and `I'`. Then `σ`, together
with the identity on `A`, is an elementary correspondence between the two models (`IsEM.cor`).

* `exists_interp`: a finite sequence of elements of `A` and of a set `S` of ordinals is the
  assignment `interp e p` for an increasing sequence `e` from `S` and a sequence `p` of constants.
* `IsEM.exists_defBy`, `IsEM.exists_defBy_below`: the conditions of definability in terms of finite
  sequences of elements of `A` and of indiscernibles.
* `IsEM.of_defBy`: the converse.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

variable {V : Type u} [L.Structure V] [IsZF V] {A B β β' I I' S S' N e e' p q s σ x x' : V}

/-- The identity on `A`, as a set of pairs. -/
noncomputable def idR (A : V) : V := repl A fun a => opair a a

@[defn] protected theorem DT.idR {n : ℕ} {f : (Fin n → V) → V} (hf : DT f) :
    DT fun c => idR (f c) := by unfold Larson2012.idR; prove_def

theorem opair_mem_idR : opair x x' ∈ idR A ↔ x ∈ A ∧ x' = x := by
  rw [idR, mem_repl]
  constructor
  · rintro ⟨a, ha, h⟩
    obtain ⟨rfl, rfl⟩ := opair_inj.1 h
    exact ⟨ha, rfl⟩
  · rintro ⟨h, rfl⟩
    exact ⟨_, h, rfl⟩

/-- The set `σ` of pairs preserves the relation `∈` in both directions. -/
def PresMem (σ : V) : Prop := ∀ x x' y y', opair x x' ∈ σ → opair y y' ∈ σ → (x ∈ y ↔ x' ∈ y')

theorem presMem_idR (S : V) : PresMem (idR S) := fun x x' y y' h h' => by
  rw [(opair_mem_idR.1 h).2, (opair_mem_idR.1 h').2]

theorem idR_subset : idR S ⊆ prod S S := fun w hw => by
  rw [idR, mem_repl] at hw
  obtain ⟨a, ha, rfl⟩ := hw
  exact opair_mem_prod.2 ⟨ha, ha⟩

/-- **Two parallel assignments.** A finite sequence of pairs from the identity on `A` and from an
order preserving relation `σ` between sets of ordinals consists of the values of one sequence `p` of
constants under two increasing sequences `e` and `e'`. Every value of `e` and `e'` occurs. -/
theorem exists_interp_pair_onto (hA : ∀ a, a ∈ A → a ∉ (omega : V)) (hS : ∀ a, a ∈ S → IsOrd a)
    (hS' : ∀ a, a ∈ S' → IsOrd a) (hσ : σ ⊆ prod S S') (hm : PresMem σ)
    (hq : q ∈ FinSeq (idR A ∪ σ)) : ∃ N e e' p, N ∈ (omega : V) ∧ IsIncr e N S ∧
      IsIncr e' N S' ∧ p ∈ FinSeq (A ∪ N) ∧ interp e p = fsq q ∧ interp e' p = snq q ∧
        ∀ k, k ∈ N → ∃ i, i ∈ dom q ∧ app q i = opair (app e k) (app e' k) := by
  obtain ⟨hd, hq⟩ := mem_FinSeq_dom hq
  obtain ⟨E, hmE⟩ : ∃ E, ∀ ξ, ξ ∈ E ↔ ξ ∈ S ∧ ∃ i, i ∈ dom q ∧ app q i ∈ σ ∧ ξ = pfst (app q i) :=
    ⟨sep S fun ξ => ∃ i, i ∈ dom q ∧ app q i ∈ σ ∧ ξ = pfst (app q i), fun ξ =>
      mem_sep (by prove_def)⟩
  have hEO : ∀ a, a ∈ E → IsOrd a := fun a ha => hS a ((hmE a).1 ha).1
  -- the number of the ordinals that occur is finite
  have hN : ot E ∈ (omega : V) := by
    have h1 : repl (dom q) (fun i => pfst (app q i)) ∈
        fins (repl (dom q) fun i => pfst (app q i)) :=
      repl_mem_fins (self_mem_fins hd) fun i hi => (mem_repl (by prove_def)).2 ⟨i, hi, rfl⟩
    have h2 : E ⊆ repl (dom q) fun i => pfst (app q i) := fun ξ hξ => by
      obtain ⟨-, i, hi, -, rfl⟩ := (hmE ξ).1 hξ
      exact (mem_repl (by prove_def)).2 ⟨i, hi, rfl⟩
    have h3 := not_omega_leC_of_mem_fins (fins_of_subset h1 h2)
    rcases (isOrd_ot hEO).trichotomy isOrd_omega with h4 | h4 | h4
    · exact h4
    · exact (h3 (h4 ▸ ot_leC hEO)).elim
    · exact (h3 ((leC_of_subset ((isOrd_ot hEO).1 _ h4)).trans (ot_leC hEO))).elim
  obtain ⟨e, he, hec⟩ := exists_isIncr hEO (isOrd_of_mem_omega hN) (Subset.refl _)
  -- `σ` is a function
  have hun : ∀ x y y', opair x y ∈ σ → opair x y' ∈ σ → y = y' := fun x y y' h h' => by
    have h1 := hS' _ (opair_mem_prod.1 (hσ _ h)).2
    have h2 := hS' _ (opair_mem_prod.1 (hσ _ h')).2
    rcases h1.trichotomy h2 with h3 | h3 | h3
    · exact (mem_irrefl _ ((hm _ _ _ _ h h').2 h3)).elim
    · exact h3
    · exact (mem_irrefl _ ((hm _ _ _ _ h' h).2 h3)).elim
  obtain ⟨e', he', h1⟩ := exists_fn_of_unique (R := fun n ξ => opair (app e n) ξ ∈ σ) (ot E)
    (fun n hn => by
      obtain ⟨hS1, i, hi, h2, h3⟩ := (hmE _).1 (he.1.app_mem hn)
      obtain ⟨a, b, ha, hb, h4⟩ := mem_prod.1 (hσ _ h2)
      rw [h4, pfst_opair] at h3
      exact ⟨b, h3 ▸ h4 ▸ h2⟩) fun n _ => hun _
  obtain ⟨p, hp⟩ : ∃ p, p = lam (dom q) fun i => cases (app q i ∈ idR A) (pfst (app q i))
    (col E (pfst (app q i))) := ⟨_, rfl⟩
  have hpd : dom p = dom q := hp ▸ (isFn_lam _).dom_eq
  -- the two kinds of entries
  have key : ∀ i, i ∈ dom q → (app p i ∈ A ∧ pfst (app q i) = app p i ∧ psnd (app q i) = app p i) ∨
      (app p i ∈ ot E ∧ pfst (app q i) = app e (app p i) ∧ psnd (app q i) = app e' (app p i)) := by
    intro i hi
    have h2 : app p i = cases (app q i ∈ idR A) (pfst (app q i)) (col E (pfst (app q i))) := by
      rw [hp, app_lam hi]
    by_cases h3 : app q i ∈ idR A
    · rw [cases_pos h3] at h2
      obtain ⟨a, b, -, -, h4⟩ := mem_prod.1 (idR_subset _ h3)
      rw [h4, opair_mem_idR] at h3
      rw [h2, h4, pfst_opair, psnd_opair]
      exact .inl ⟨h3.1, rfl, h3.2⟩
    · rw [cases_neg h3] at h2
      have h4 := (mem_union.1 (hq.app_mem hi)).resolve_left h3
      obtain ⟨a, b, ha, hb, h5⟩ := mem_prod.1 (hσ _ h4)
      have h6 : a ∈ E := (hmE a).2 ⟨ha, i, hi, h4, by rw [h5, pfst_opair]⟩
      rw [h5, pfst_opair] at h2
      have h7 : app p i ∈ ot E := h2 ▸ col_mem_ot h6
      have h8 : a = app e (app p i) := col_inj_ot hEO h6 (he.1.app_mem h7) (by rw [hec _ h7, h2])
      refine .inr ⟨h7, by rw [h5, pfst_opair, ← h8], ?_⟩
      rw [h5, psnd_opair]
      exact hun a _ _ (h5 ▸ h4) (h8 ▸ h1 _ h7)
  refine ⟨ot E, e, e', p, hN, he.mono fun a ha => ((hmE a).1 ha).1,
    ⟨he'.isFunc fun n hn => (opair_mem_prod.1 (hσ _ (h1 n hn))).2, fun i j hj hij => ?_⟩,
    mem_FinSeq_of_isFunc hd ((hp ▸ isFn_lam _ : IsFn p (dom q)).isFunc fun i hi =>
      mem_union.2 ((key i hi).imp And.left And.left)), ?_, ?_, fun k hk => ?_⟩
  · have hi := (isOrd_of_mem_omega hN).1 _ hj _ hij
    exact (hm _ _ _ _ (h1 i hi) (h1 j hj)).1 (he.2 i j hj hij)
  · refine (isFn_interp e p).ext (hpd ▸ isFn_lam _) fun i hi => ?_
    have hi' := hpd ▸ hi
    rw [app_fsq_of_mem hi']
    rcases key i hi' with ⟨h2, h3, -⟩ | ⟨h2, h3, -⟩
    · rw [app_interp_real hi (hA _ h2), h3]
    · rw [app_interp_omega hi (mem_omega_subset hN _ h2), h3]
  · refine (isFn_interp e' p).ext (hpd ▸ isFn_lam _) fun i hi => ?_
    have hi' := hpd ▸ hi
    rw [app_snq_of_mem hi']
    rcases key i hi' with ⟨h2, -, h3⟩ | ⟨h2, -, h3⟩
    · rw [app_interp_real hi (hA _ h2), h3]
    · rw [app_interp_omega hi (mem_omega_subset hN _ h2), h3]
  · obtain ⟨-, i, hi, h2, h3⟩ := (hmE _).1 (he.1.app_mem hk)
    obtain ⟨a, b, -, -, h4⟩ := mem_prod.1 (hσ _ h2)
    rw [h4, pfst_opair] at h3
    exact ⟨i, hi, h4.trans (h3 ▸ hun a _ _ (h4 ▸ h2) (h3 ▸ h1 _ hk) ▸ rfl)⟩

theorem exists_interp_pair (hA : ∀ a, a ∈ A → a ∉ (omega : V)) (hS : ∀ a, a ∈ S → IsOrd a)
    (hS' : ∀ a, a ∈ S' → IsOrd a) (hσ : σ ⊆ prod S S') (hm : PresMem σ)
    (hq : q ∈ FinSeq (idR A ∪ σ)) : ∃ N e e' p, N ∈ (omega : V) ∧ IsIncr e N S ∧
      IsIncr e' N S' ∧ p ∈ FinSeq (A ∪ N) ∧ interp e p = fsq q ∧ interp e' p = snq q := by
  obtain ⟨N, e, e', p, h1, h2, h3, h4, h5, h6, -⟩ := exists_interp_pair_onto hA hS hS' hσ hm hq
  exact ⟨N, e, e', p, h1, h2, h3, h4, h5, h6⟩

/-- The sequence of the pairs of equal entries. -/
theorem exists_diag {M : V} (hs : s ∈ FinSeq M) :
    ∃ q, q ∈ FinSeq (idR M) ∧ fsq q = s ∧ snq q = s := by
  obtain ⟨hd, hs⟩ := mem_FinSeq_dom hs
  obtain ⟨q, hq⟩ : ∃ q, q = lam (dom s) fun i => opair (app s i) (app s i) := ⟨_, rfl⟩
  have h1 : dom q = dom s := hq ▸ (isFn_lam _).dom_eq
  have h2 : ∀ i, i ∈ dom s → app q i = opair (app s i) (app s i) := fun i hi => hq ▸ app_lam hi
  refine ⟨q, mem_FinSeq_of_isFunc hd ((hq ▸ isFn_lam _ : IsFn q (dom s)).isFunc fun i hi => ?_),
    ?_, ?_⟩
  · rw [h2 i hi]; exact opair_mem_idR.2 ⟨hs.app_mem hi, rfl⟩
  · refine (h1 ▸ isFn_fsq q).ext hs.isFn fun i hi => ?_
    rw [app_fsq_of_mem (h1.symm ▸ hi), h2 i hi, pfst_opair]
  · refine (h1 ▸ isFn_snq q).ext hs.isFn fun i hi => ?_
    rw [app_snq_of_mem (h1.symm ▸ hi), h2 i hi, psnd_opair]

/-- The assignments that one sequence `p` of constants gives under `e` and `e'` correspond, if the
values of `e` and `e'` do. -/
theorem exists_interp_eq {ρ : V} (hA : ∀ a, a ∈ A → a ∉ (omega : V)) (hAρ : idR A ⊆ ρ)
    (hN : N ∈ (omega : V)) (he : ∀ n, n ∈ N → opair (app e n) (app e' n) ∈ ρ)
    (hp : p ∈ FinSeq (A ∪ N)) :
    ∃ q, q ∈ FinSeq ρ ∧ fsq q = interp e p ∧ snq q = interp e' p := by
  obtain ⟨hd, hp⟩ := mem_FinSeq_dom hp
  obtain ⟨q, hq⟩ : ∃ q, q = lam (dom p) fun i => opair (app (interp e p) i) (app (interp e' p) i) :=
    ⟨_, rfl⟩
  have h1 : dom q = dom p := hq ▸ (isFn_lam _).dom_eq
  have h2 : ∀ i, i ∈ dom p → app q i = opair (app (interp e p) i) (app (interp e' p) i) :=
    fun i hi => hq ▸ app_lam hi
  refine ⟨q, mem_FinSeq_of_isFunc hd ((hq ▸ isFn_lam _ : IsFn q (dom p)).isFunc fun i hi => ?_),
    (h1 ▸ isFn_fsq q).ext (isFn_interp e p) fun i hi => ?_,
    (h1 ▸ isFn_snq q).ext (isFn_interp e' p) fun i hi => ?_⟩
  · rw [h2 i hi]
    rcases mem_union.1 (hp.app_mem hi) with h3 | h3
    · rw [app_interp_real hi (hA _ h3), app_interp_real hi (hA _ h3)]
      exact hAρ _ (opair_mem_idR.2 ⟨h3, rfl⟩)
    · have h4 := mem_omega_subset hN _ h3
      rw [app_interp_omega hi h4, app_interp_omega hi h4]
      exact he _ h3
  · rw [app_fsq_of_mem (h1.symm ▸ hi), h2 i hi, pfst_opair]
  · rw [app_snq_of_mem (h1.symm ▸ hi), h2 i hi, psnd_opair]

/-- A finite sequence of elements of `A` and of a set `S` of ordinals is the assignment `interp e p`
for an increasing sequence `e` from `S` and a sequence `p` of constants. -/
theorem exists_interp (hA : ∀ a, a ∈ A → a ∉ (omega : V)) (hS : ∀ a, a ∈ S → IsOrd a)
    (hs : s ∈ FinSeq (A ∪ S)) : ∃ N e p, N ∈ (omega : V) ∧ IsIncr e N S ∧ p ∈ FinSeq (A ∪ N) ∧
      interp e p = s := by
  obtain ⟨q, hq, h1, -⟩ := exists_diag hs
  obtain ⟨N, e, -, p, hN, he, -, hp, h2, -⟩ := exists_interp_pair hA hS hS idR_subset
    (presMem_idR S) (FinSeq_mono (fun w hw => by
      obtain ⟨a, b, -, -, rfl⟩ := mem_prod.1 (idR_subset _ hw)
      obtain ⟨h3, rfl⟩ := opair_mem_idR.1 hw
      exact mem_union.2 ((mem_union.1 h3).imp (fun h => opair_mem_idR.2 ⟨h, rfl⟩)
        fun h => opair_mem_idR.2 ⟨h, rfl⟩)) _ hq)
  exact ⟨N, e, p, hN, he, hp, h2.trans h1⟩

/-- **The elementary correspondence of an order preserving map of indiscernibles.** -/
theorem IsEM.cor (h : IsEM A B β I) (h' : IsEM A B β' I') (hA : ∀ a, a ∈ A → a ∉ (omega : V))
    (hσ : σ ⊆ prod I I') (hm : PresMem σ) : Cor (Lv A β) (Lv A β') (idR A ∪ σ) := by
  have hAL : ∀ γ, A ⊆ Lv A γ := fun γ => isTrans_Lv A γ _ (self_mem_Lv A γ)
  refine ⟨fun w hw => ?_, fun c hc q hq => ?_⟩
  · rcases mem_union.1 hw with hw | hw
    · obtain ⟨a, b, ha, hb, rfl⟩ := mem_prod.1 (idR_subset _ hw)
      exact opair_mem_prod.2 ⟨hAL _ _ ha, hAL _ _ hb⟩
    · obtain ⟨a, b, ha, hb, rfl⟩ := mem_prod.1 (hσ _ hw)
      exact opair_mem_prod.2 ⟨ord_subset_Lv A h.isOrd _ (h.subset _ ha),
        ord_subset_Lv A h'.isOrd _ (h'.subset _ hb)⟩
  · obtain ⟨N, e, e', p, hN, he, he', hp, h1, h2⟩ := exists_interp_pair hA h.isOrd_mem h'.isOrd_mem
      hσ hm hq
    rw [← h1, ← h2, ← h.theory N e c p hN he hc hp, h'.theory N e' c p hN he' hc hp]

/-- Every element of the model is definable from a finite sequence of elements of `A` and `I`. -/
theorem IsEM.exists_defBy (h : IsEM A B β I) (hA : ∀ a, a ∈ A → a ∉ (omega : V))
    (hx : x ∈ Lv A β) : ∃ d s, d ∈ Vs (omega : V) ∧ s ∈ FinSeq (A ∪ I) ∧ DefBy (Lv A β) d s x := by
  obtain ⟨N, e, c, p, hN, he, hc, hp, h1⟩ := h.definable x hx
  exact ⟨c, _, hc, interp_mem hA hN he.1 hp, hx, h1⟩

/-- If the index of the indiscernible `ι` is a limit ordinal, then every ordinal below `ι` is
definable from a finite sequence of elements of `A` and `I ∩ ι`. -/
theorem IsEM.exists_defBy_below (h : IsEM A B β I) (hA : ∀ a, a ∈ A → a ∉ (omega : V)) {ι : V}
    (hι : ι ∈ I) (hl : IsLim (ot (I ∩ ι))) (hx : x ∈ ι) :
    ∃ d s, d ∈ Vs (omega : V) ∧ s ∈ FinSeq (A ∪ (I ∩ ι)) ∧ DefBy (Lv A β) d s x := by
  obtain ⟨N, e, c, p, hN, he, hc, hp, h1⟩ := h.remarkable ι hι hl x hx
  exact ⟨c, _, hc, interp_mem hA hN he.1 hp, ord_subset_Lv A h.isOrd _
    (h.isOrd.1 _ (h.subset _ hι) _ hx), h1⟩

/-- An indiscernible with a limit index is the supremum of the smaller indiscernibles. -/
theorem IsEM.exists_between (h : IsEM A B β I) (hA : ∀ a, a ∈ A → a ∉ (omega : V)) {ι z : V}
    (hι : ι ∈ I) (hl : IsLim (ot (I ∩ ι))) (hz : z ∈ ι) : ∃ ι', ι' ∈ I ∧ ι' ∈ ι ∧ z ∈ ι' := by
  by_contra hcon
  push Not at hcon
  have hιO := h.isOrd_mem ι hι
  have hzO := hιO.mem hz
  have hO : ∀ a, a ∈ I ∩ ι → IsOrd a := fun a ha => h.isOrd_mem a (mem_inter.1 ha).1
  -- the least upper bound of the smaller indiscernibles
  obtain ⟨δ, hδ, h1, h2⟩ := hzO.succ.exists_least (P := fun δ => ∀ a, a ∈ I ∩ ι → a ∈ δ) fun a ha =>
    mem_succ.2 <| by
      rcases (hO a ha).trichotomy hzO with h' | h' | h'
      exacts [.inl h', .inr h', (hcon a (mem_inter.1 ha).1 (mem_inter.1 ha).2 h').elim]
  have hδz : δ ⊆ succ z := (hzO.succ.not_mem_iff hδ).1 fun h3 => h2 _ h3 fun a ha =>
    mem_succ.2 <| by
      rcases (hO a ha).trichotomy hzO with h' | h' | h'
      exacts [.inl h', .inr h', (hcon a (mem_inter.1 ha).1 (mem_inter.1 ha).2 h').elim]
  have h3 : ∀ x, x ∈ δ → ∃ a, a ∈ I ∩ ι ∧ x ∈ a := fun x hx => by
    have h4 := h2 x hx
    push Not at h4
    obtain ⟨a, ha, hax⟩ := h4
    obtain ⟨b, hb, hab, -⟩ := exists_mem_above hO hl ha
    exact ⟨b, hb, (hδ.mem hx).mem_of_subset_of_mem (hO b hb)
      (((hO a ha).not_mem_iff (hδ.mem hx)).1 hax) hab⟩
  have hδl : IsLim δ := by
    obtain ⟨ξ, hξ⟩ := hl.2.1
    obtain ⟨a, ha, -⟩ := mem_ot.1 hξ
    refine ⟨hδ, ⟨a, h1 a ha⟩, fun x hx => ?_⟩
    obtain ⟨b, hb, hxb⟩ := h3 x hx
    refine (hδ.mem hx).succ.mem_of_subset_of_mem hδ (fun y hy => ?_) (h1 b hb)
    exact (mem_succ.1 hy).elim ((hO b hb).1 _ hxb y) fun h => h ▸ hxb
  have hsz : succ z ⊆ ι := fun y hy => (mem_succ.1 hy).elim (hιO.1 _ hz y) fun h => h ▸ hz
  have hδI : δ ∈ I := h.closed hA (hδ.mem_of_subset_of_mem h.isOrd (Subset.trans hδz hsz)
    (h.subset _ hι)) hδl fun x hx => by
      obtain ⟨a, ha, hxa⟩ := h3 x hx
      exact ⟨a, (mem_inter.1 ha).1, h1 a ha, hxa⟩
  rcases hδ.mem_or_subset hιO with h4 | h4
  · exact mem_irrefl _ (h1 δ (mem_inter.2 ⟨hδI, h4⟩))
  · exact mem_irrefl _ (hδz _ (hδl.2.2 z (h4 z hz)))

/-- The conditions on a model `Γ(B, α)`, with definability from finite sequences of elements of `A`
and of indiscernibles. -/
theorem IsEM.of_defBy (hA : ∀ a, a ∈ A → a ∉ (omega : V)) (hβ : IsOrd β) (hZ : IsZFs (Lv A β))
    (hI : I ⊆ β)
    (hu : IsLim (ot I) → ∀ γ, γ ∈ β → ∃ ι, ι ∈ I ∧ γ ∈ ι)
    (ht : ∀ N e c p, N ∈ (omega : V) → IsIncr e N I → c ∈ Vs (omega : V) → p ∈ FinSeq (A ∪ N) →
      (opair c p ∈ B ↔ interp e p ∈ Sat (Lv A β) c))
    (hd : ∀ x, x ∈ Lv A β → ∃ d s, d ∈ Vs (omega : V) ∧ s ∈ FinSeq (A ∪ I) ∧ DefBy (Lv A β) d s x)
    (hr : ∀ ι, ι ∈ I → IsLim (ot (I ∩ ι)) → ∀ x, x ∈ ι → ∃ d s, d ∈ Vs (omega : V) ∧
      s ∈ FinSeq (A ∪ (I ∩ ι)) ∧ DefBy (Lv A β) d s x) : IsEM A B β I := by
  have hO : ∀ a, a ∈ I → IsOrd a := fun a ha => hβ.mem (hI a ha)
  refine ⟨hβ, hZ, hI, hu, ht, fun x hx => ?_, fun ι hι hl x hx => ?_⟩
  · obtain ⟨d, s, h1, h2, h3⟩ := hd x hx
    obtain ⟨N, e, p, hN, he, hp, rfl⟩ := exists_interp hA hO h2
    exact ⟨N, e, d, p, hN, he, h1, hp, h3.2⟩
  · obtain ⟨d, s, h1, h2, h3⟩ := hr ι hι hl x hx
    obtain ⟨N, e, p, hN, he, hp, rfl⟩ := exists_interp hA (fun a ha => hO a (mem_inter.1 ha).1) h2
    exact ⟨N, e, d, p, hN, he, h1, hp, h3.2⟩

end Larson2012
