module

public import Larson2012.External.Solovay.OuterMeasure
public import Larson2012.External.Solovay.RandomForcing
public import Larson2012.External.Solovay.Decision

/-!
# Lebesgue measurability in the Chang model of a collapse extension

Let `U` look like an extension of `W` by `Col(ω, <κ)`. A subset `A` of `2^ω` in the Chang model of
`U` is defined there from a parameter of `W`, for some such `W`. All `x ∈ 2^ω` except for a set of
small outer measure are random over `W`, and have a branch in one of finitely many trees of `W` that
decide whether the random real belongs to `A`. The union `S` of the trees that force that it belongs
to `A` is nearly a clopen set. So `A` is Lebesgue measurable (`CollapseLike.lebMeas`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

/-- The trees `R_i`, `i < ω`, of `U` whose common branches are random over `W`: the tree `R_i` is
the union of a finite subset `F_i` of the `i`-th dense set of `W`. -/
theorem exists_random_tree {W U : Type u} [L.Structure W] [L.Structure U] [IsZFC W] [IsZFC U]
    {e : EndEmb W U} {f m : U} (hf : EnumDense e (rndF W) f) (hm : m ∈ (omega : U)) :
    ∃ F T, (∀ i, i ∈ (omega : U) → app F i ∈ fins (app f i)) ∧ IsTr T ∧ Full T (pw m) ∧
      ∀ x, IsFunc x omega (succ (succ ∅)) → Thru x T →
        ∀ i, i ∈ (omega : U) → ∃ T', T' ∈ app F i ∧ Thru x T' := by
  have hTr : ∀ {i F}, i ∈ (omega : U) → F ∈ fins (app f i) → ∀ T, T ∈ F → IsTr T :=
    fun hi hF T hT => by
      obtain ⟨D, hD, h1⟩ := hf.2.1 _ hi
      have h2 := (mem_fins.1 hF).1 T hT
      rw [h1] at h2
      obtain ⟨T, hT', rfl⟩ := e.mem_map.1 h2
      exact isTr_map e (mem_rndF.1 (hD.1 T hT')).1
  obtain ⟨F, -, hF⟩ := exists_fn (R := fun i F => F ∈ fins (app f i) ∧
    Full (sUnion F) (prod (pw (succ i)) (pw m))) omega fun i hi => by
      obtain ⟨D, hD, h1⟩ := hf.2.1 i hi
      rw [h1]; exact exists_fins_full_of_dense hD hi hm
  obtain ⟨T, hT, h1, h2⟩ := exists_inter (R := lam omega fun i => sUnion (app F i)) hm
    fun i hi => by
      rw [app_lam hi]; exact ⟨isTr_sUnion (hTr hi (hF i hi).1), (hF i hi).2⟩
  refine ⟨F, T, fun i hi => (hF i hi).1, hT, h1, fun x hx hxT i hi => ?_⟩
  have h3 : Thru x (sUnion (app F i)) := fun n hn => by
    have := h2 x hx hxT i hi n hn; rwa [app_lam hi] at this
  exact h3.exists_mem (hF i hi).1 (hTr hi (hF i hi).1)

/-- **A tree is nearly a clopen set.** Let `S` be a tree and `R` a tree with a small complement,
such that all branches of `R` in the set `A ⊆ 2^ω`, and no others, are branches of `S`. Then the
symmetric difference of `A` and some clopen set has a small outer measure. -/
theorem exists_clopen_of_tree {V : Type u} [L.Structure V] [IsZFC V] {A R S k : V}
    (hk : k ∈ (omega : V)) (hA : A ⊆ cantor V) (hR : IsTr R) (hS : IsTr S)
    (h : Full R (prod (prod (pw (succ ∅)) (pw k)) (succ (succ ∅))))
    (hRS : ∀ x, IsFunc x omega (succ (succ ∅)) → Thru x R → (x ∈ A ↔ Thru x S)) :
    ∃ m s, m ∈ (omega : V) ∧ s ⊆ funcs m (succ (succ ∅)) ∧
      OutLe k ((A \ clopen m s) ∪ (clopen m s \ A)) := by
  have h1 := succ_mem_omega (empty_mem_omega (V := V))
  have ha := (isFin_pw h1).prod (isFin_pw hk)
  have h0 : opair (lam (succ ∅) fun _ => ∅) (lam k fun _ => ∅) ∈ prod (pw (succ (∅ : V))) (pw k) :=
    opair_mem_prod.2 ⟨zero_mem_pw _, zero_mem_pw _⟩
  obtain ⟨m, hm, h2⟩ := exists_stab hS (ha.prod (isFin_of_mem_omega (succ_mem_omega h1)))
    (opair_mem_prod.2 ⟨h0, mem_succ.2 (.inr rfl)⟩)
  let R' : V := sep (FinSeq (succ (succ ∅))) fun s => m ⊆ dom s → rst s m ∈ S → s ∈ S
  have hR' : ∀ s, s ∈ R' ↔ s ∈ FinSeq (succ (succ ∅)) ∧ (m ⊆ dom s → rst s m ∈ S → s ∈ S) :=
    fun s => mem_sep
  have hR'T : IsTr R' := by
    refine ⟨fun s hs => ((hR' s).1 hs).1, fun s hs n hn => ?_⟩
    obtain ⟨h3, h4⟩ := (hR' s).1 hs
    refine (hR' _).2 ⟨rst_mem_FinSeq_of_mem_omega h3 hn, fun h5 h6 => ?_⟩
    obtain ⟨h7, h8⟩ := rst_rst_of_subset_dom h5
    exact hS.2 s (h4 h7 (h8 ▸ h6)) n hn
  have h3 : Full R' (prod (prod (pw (succ ∅)) (pw k)) (succ (succ ∅))) := fun n hn => by
    have hd : ∀ {s}, s ∈ pw n → s ∉ R' → m ⊆ n ∧ rst s m ∈ S ∧ s ∉ S := fun {s} hs hs' => by
      by_contra h4
      refine hs' ((hR' s).2 ⟨mem_FinSeq.2 ⟨n, hn, mem_pw.1 hs⟩, fun h5 h6 => ?_⟩)
      by_contra h7
      rw [(mem_pw.1 hs).dom_eq] at h5
      exact h4 ⟨h5, h6, h7⟩
    by_cases hmn : m ⊆ n
    · refine LeC.trans (leC_of_subset (prod_mono (fun s hs => ?_) (Subset.refl _))) (h2 n hn hmn)
      obtain ⟨h4, h5⟩ := mem_sdiff.1 hs
      exact (mem_sep).2 ⟨h4, (hd h4 h5).2⟩
    · refine leC_of_subset fun z hz => ?_
      obtain ⟨s, y, hs, -, rfl⟩ := mem_prod.1 hz
      obtain ⟨h4, h5⟩ := mem_sdiff.1 hs
      exact (hmn (hd h4 h5).1).elim
  refine ⟨m, lev S m, hm, lev_subset, outLe_of_full hk (hR.inter hR'T) (h.inter ha h0 h3)
    fun x hx => ?_⟩
  have hc : ∀ x, x ∈ clopen m (lev S m) ↔ x ∈ cantor V ∧ rst x m ∈ lev S m := fun x => mem_sep
  have hxF : IsFunc x omega (succ (succ ∅)) := by
    rcases mem_union.1 hx with hx | hx
    · exact mem_funcs.1 (hA x (mem_sdiff.1 hx).1)
    · exact mem_funcs.1 ((hc x).1 (mem_sdiff.1 hx).1).1
  refine ⟨hxF, ?_⟩
  by_contra h4
  push Not at h4
  have h5 : Thru x R := fun n hn => (mem_inter.1 (h4 n hn)).1
  have h6 : x ∈ clopen m (lev S m) ↔ Thru x S := by
    refine (hc x).trans ⟨fun h6 n hn => ?_, fun h6 => ⟨mem_funcs.2 hxF, mem_lev.2 ⟨h6 m hm,
      mem_pw.2 (hxF.rst (mem_omega_subset hm))⟩⟩⟩
    have hnm := isOrd_omega.union_mem hn hm
    have h7 : m ⊆ n ∪ m := fun z hz => mem_union.2 (.inr hz)
    have h8 := ((hR' _).1 (mem_inter.1 (h4 _ hnm)).2).2
      (by rw [(hxF.rst (mem_omega_subset hnm)).dom_eq]; exact h7)
      (by rw [rst_rst h7]; exact (mem_lev.1 h6.2).1)
    have h9 := hS.2 _ h8 n hn
    rwa [rst_rst fun z hz => mem_union.2 (.inl hz)] at h9
  have h7 := (hRS x hxF h5).trans h6.symm
  rcases mem_union.1 hx with hx | hx
  · exact (mem_sdiff.1 hx).2 (h7.1 (mem_sdiff.1 hx).1)
  · exact (mem_sdiff.1 hx).2 (h7.2 (mem_sdiff.1 hx).1)

namespace CollapseLike

variable {W U : Type u} [L.Structure W] [L.Structure U] [IsZFC W] [IsZFC U] [Countable W]
  [Countable U] {e : EndEmb W U} {κ : W}

/-- **Lebesgue measurability** of the subsets of `2^ω` in the Chang model. -/
theorem lebMeas (h : CollapseLike e κ) {A : U} (hA : InChang A) (hAc : A ⊆ cantor U) :
    LebMeas A := by
  obtain ⟨W, _, _, _, e, κ, h, c, -, hAd⟩ := h.exists_definition hA
  have hω : omega ∈ κ := h.inacc.2.1
  have h2κ : succ (succ ∅) ∈ κ := h.inacc.isLim.1.1 _ hω _
    (succ_mem_omega (succ_mem_omega empty_mem_omega))
  have hP : (rndF W).P ∈ Vs κ := isTrans_mem_Vs h.inacc.isLim (fun T hT => mem_power.2
    (mem_rndF.1 hT).1.1) (power_mem_Vs h.inacc.isLim (FinSeq_mem_Vs h.inacc.isLim hω
      (ord_mem_Vs h.inacc.isLim h2κ)))
  obtain ⟨𝒯, 𝒯', h𝒯, h𝒯', h1, h2⟩ := h.exists_decision c hP (F := fun _ g _ => rndV g)
    (by prove_up) ∅
  have hd : ∀ {R : W → Prop}, (DP fun d : Fin 1 → W => R (d 0)) →
      ∀ {n : ℕ} {f : (Fin n → W) → W}, DT f → DP fun d => R (f d) := fun hR _ _ hf =>
    hR.subst (t := fun _ => _) fun _ => hf
  obtain ⟨f, hf⟩ := h.exists_enum_dense hP
  let D : W := sep (rndF W).P fun T => 𝒯 T ∨ 𝒯' T
  let D' : W := sep (rndF W).P 𝒯
  have hD : ∀ T, T ∈ D ↔ T ∈ (rndF W).P ∧ (𝒯 T ∨ 𝒯' T) := fun T =>
    mem_sep (h := (hd h𝒯 (.var _)).or (hd h𝒯' (.var _)))
  have hD' : ∀ T, T ∈ D' ↔ T ∈ (rndF W).P ∧ 𝒯 T := fun T => mem_sep (h := hd h𝒯 (.var _))
  obtain ⟨i₀, hi₀, h3⟩ := hf.2.2 D ⟨fun T hT => ((hD T).1 hT).1, fun T hT => by
    obtain ⟨r, hr, h3⟩ := h1 T hT; exact ⟨r, (hD r).2 ⟨hr.1, h3⟩, hr⟩⟩
  intro k hk
  have h1o := succ_mem_omega (empty_mem_omega (V := U))
  obtain ⟨m, hm, h4⟩ := exists_leC_pw (((isFin_pw h1o).prod (isFin_pw hk)).prod
    (isFin_of_mem_omega (succ_mem_omega h1o)))
  obtain ⟨F, R, hF, hR, hRf, hRx⟩ := exists_random_tree hf hm
  let S : U := sUnion (app F i₀ ∩ e D')
  have hFD : ∀ T, T ∈ app F i₀ → T ∈ e D := fun T hT => h3 ▸ (mem_fins.1 (hF i₀ hi₀)).1 T hT
  have hTr : ∀ T, T ∈ app F i₀ ∩ e D' → IsTr T := fun T hT => by
    obtain ⟨T, hT', rfl⟩ := e.mem_map.1 (mem_inter.1 hT).2
    exact isTr_map e (mem_rndF.1 ((hD' T).1 hT').1).1
  refine exists_clopen_of_tree hk hAc hR (isTr_sUnion hTr) (hRf.mono h4) fun x hx hxR => ?_
  -- the filter given by the random real `x`
  obtain ⟨p, g, hp, hg, hgx⟩ := exists_random_generic (e := e) hx fun D hD => by
    obtain ⟨i, hi, h5⟩ := hf.2.2 D hD
    obtain ⟨T, hT, h6⟩ := hRx x hx hxR i hi
    exact ⟨T, h5 ▸ (mem_fins.1 (hF i hi)).1 T hT, h6⟩
  have h5 : ∀ T, T ∈ (rndF W).P → Thru x (e T) → (𝒯 T → x ∈ A) ∧ (𝒯' T → x ∉ A) :=
    fun T hT hxT => by
      have h5 := h2 p g hp hp.emb hp.emb_val T (hp.mem_iff.1 ((hg _).2 ⟨e.mem_iff.2 hT, hxT⟩))
      rw [show hp.emb (rndV p.gen) = rndV (hp.emb p.gen) from map_rndV _ _, hp.emb_gen, hgx] at h5
      exact ⟨fun h6 => (hAd x).2 (h5.1 h6), fun h6 h7 => h5.2 h6 ((hAd x).1 h7)⟩
  constructor
  · intro hxA
    obtain ⟨T, hT, h6⟩ := hRx x hx hxR i₀ hi₀
    obtain ⟨T, hT', rfl⟩ := e.mem_map.1 (hFD T hT)
    obtain ⟨hTP, h7⟩ := (hD T).1 hT'
    have h8 := h7.resolve_right fun h7 => (h5 T hTP h6).2 h7 hxA
    exact fun n hn => mem_sUnion.2 ⟨_, mem_inter.2 ⟨hT, e.mem_iff.2 ((hD' T).2 ⟨hTP, h8⟩)⟩, h6 n hn⟩
  · intro hxS
    obtain ⟨T, hT, h6⟩ := hxS.exists_mem ((IsFin.of_mem_fins (hF i₀ hi₀)).subset
      fun T hT => (mem_inter.1 hT).1) hTr
    obtain ⟨T, hT', rfl⟩ := e.mem_map.1 (mem_inter.1 hT).2
    obtain ⟨hTP, h7⟩ := (hD' T).1 hT'
    exact (h5 T hTP h6).1 h7

end CollapseLike

end Larson2012
