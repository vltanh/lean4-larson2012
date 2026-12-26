module

public import Larson2012.External.Solovay.DenseSets
public import Larson2012.ForcingApplications.Defs
public import Larson2012.HomogeneousSets.Bridges
public import SetModel.Determinacy.MartinSteelInV

/-!
# The property of Baire in the Chang model of a collapse extension

Let `U` look like an extension of `W` by `Col(ω, <κ)`. A set `A` of reals of the Chang model of `U`
is defined there from a parameter of `W`, for some such `W`. Every real `x` that avoids the
countably many closed nowhere dense sets coded in `W` is a Cohen real over `W`, and `x ∈ A` if and
only if some condition `s ⊆ x` forces this. So `A` has the property of Baire
(`CollapseLike.hasBP`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

section ZF

variable {V : Type u} [L.Structure V] [IsZF V]

/-- Two finite initial segments of the same real are comparable. -/
theorem subset_or_subset_of_subset {s t x : V} (hx : x ∈ Rl V) (hs : s ∈ FinSeq (omega : V))
    (ht : t ∈ FinSeq (omega : V)) (hsx : s ⊆ x) (htx : t ⊆ x) : s ⊆ t ∨ t ⊆ s := by
  obtain ⟨h1, -⟩ := mem_FinSeq_dom hs
  obtain ⟨h2, -⟩ := mem_FinSeq_dom ht
  have h3 := rst_dom_eq_of_subset hs (mem_Rl.1 hx) hsx
  have h4 := rst_dom_eq_of_subset ht (mem_Rl.1 hx) htx
  rcases (isOrd_of_mem_omega h1).mem_or_subset (isOrd_of_mem_omega h2) with h | h
  · exact .inl (h3 ▸ h4 ▸ rst_mono ((isOrd_of_mem_omega h2).1 _ h))
  · exact .inr (h3 ▸ h4 ▸ rst_mono h)

/-- The set of the reals that extend a finite sequence is open. -/
theorem isOpenR_cone {s : V} (hs : s ∈ FinSeq (omega : V)) :
    IsOpenR (sep (Rl V) fun x => s ⊆ x) := by
  refine ⟨fun x hx => ((mem_sep).1 hx).1, fun x hx => ⟨dom s, (mem_FinSeq_dom hs).1, fun y hy h =>
    (mem_sep).2 ⟨hy, ?_⟩⟩⟩
  rw [← rst_dom_eq_of_subset hs (mem_Rl.1 ((mem_sep).1 hx).1) ((mem_sep).1 hx).2, ← h]
  exact rst_subset

end ZF

section ZFC

variable {V : Type u} [L.Structure V] [IsZFC V]

/-- The order of the forcing notion `Col(ω, X)`. -/
theorem le_colSeq_iff {X p q : V} :
    Le (colSeq X).P (colSeq X).R p q ↔ p ∈ FinSeq X ∧ q ∈ FinSeq X ∧ q ⊆ p :=
  le_sep_iff (V := V) (P := FinSeq X) (Q := fun p q => q ⊆ p) (by prove_def)

/-- The set of the reals that have no initial segment in a given dense set of finite sequences is
nowhere dense. -/
theorem isNwd_avoid {D : V} (hD : ∀ s, s ∈ FinSeq (omega : V) → ∃ t, t ∈ D ∧
    t ∈ FinSeq (omega : V) ∧ s ⊆ t) : IsNwd (openR V) (sep (Rl V) fun x => ∀ t, t ∈ D → ¬ t ⊆ x) := by
  rintro O hO ⟨x, hx⟩
  obtain ⟨hO, hO'⟩ := ((mem_sep).1 hO).2
  obtain ⟨n, hn, h1⟩ := hO' x hx
  have hxR := mem_Rl.1 (hO x hx)
  obtain ⟨t, htD, ht, h2⟩ := hD _ (hxR.rst_mem_FinSeq hn)
  obtain ⟨y, hy, hyt⟩ := exists_real_of_finSeq ht
  have hyt' : t ⊆ y := by rw [← hyt]; exact rst_subset
  refine ⟨_, (mem_sep).2 ⟨mem_power.2 (isOpenR_cone ht).1, isOpenR_cone ht⟩,
    ⟨y, (mem_sep).2 ⟨hy, hyt'⟩⟩, fun z hz => ?_, fun z hz hz' => ((mem_sep).1 hz').2 t htD
      ((mem_sep).1 hz).2⟩
  obtain ⟨hz, htz⟩ := (mem_sep).1 hz
  refine h1 z hz ?_
  have hs := hxR.rst_mem_FinSeq hn
  have h3 := rst_dom_eq_of_subset hs (mem_Rl.1 hz) (Subset.trans h2 htz)
  rwa [(hxR.rst (isOrd_omega.1 n hn)).dom_eq] at h3

end ZFC

namespace CollapseLike

variable {W U : Type u} [L.Structure W] [L.Structure U] [IsZFC W] [IsZFC U] [Countable W]
  [Countable U] {e : EndEmb W U} {κ : W}

/-- **The property of Baire** for the sets of reals of the Chang model. -/
theorem hasBP (h : CollapseLike e κ) {A : U} (hA : InChang A) :
    HasBP (Rl U) (openR U) A := by
  obtain ⟨W, _, _, _, e, κ, h, c, -, hAc⟩ := h.exists_definition hA
  let ℂ : ForcingNotion W := colSeq omega
  have heP : e ℂ.P = FinSeq omega := by
    rw [show ℂ.P = FinSeq omega from rfl, e.map_FinSeq, e.map_omega]
  have hle : ∀ p q, Le (e ℂ.P) (e ℂ.R) p q ↔ p ∈ FinSeq omega ∧ q ∈ FinSeq omega ∧ q ⊆ p :=
    fun p q => by
      constructor
      · intro h1
        obtain ⟨p, hp, rfl⟩ := e.mem_map.1 h1.1
        obtain ⟨q, hq, rfl⟩ := e.mem_map.1 h1.2.1
        rw [← heP]
        exact ⟨h1.1, h1.2.1, e.subset_iff.2 (le_colSeq_iff.1 (e.le_iff.1 h1)).2.2⟩
      · rw [← heP]
        rintro ⟨h1, h2, h3⟩
        obtain ⟨p, hp, rfl⟩ := e.mem_map.1 h1
        obtain ⟨q, hq, rfl⟩ := e.mem_map.1 h2
        exact e.le_iff.2 (le_colSeq_iff.2 ⟨hp, hq, e.subset_iff.1 h3⟩)
  have hω : omega ∈ κ := h.inacc.2.1
  have hℂ : ℂ.P ∈ Vs κ := FinSeq_mem_Vs h.inacc.isLim hω (ord_mem_Vs h.inacc.isLim hω)
  obtain ⟨𝒯, 𝒯', h𝒯, h𝒯', h1, h2⟩ := h.exists_decision c hℂ (F := fun _ g _ => sUnion g)
    (by prove_up) ∅
  have hd : ∀ {R : W → Prop}, (DP fun d : Fin 1 → W => R (d 0)) →
      ∀ {n : ℕ} {f : (Fin n → W) → W}, DT f → DP fun d => R (f d) := fun hR _ _ hf =>
    hR.subst (t := fun _ => _) fun _ => hf
  obtain ⟨f, hf⟩ := h.exists_enum_dense hℂ
  let S : W := sep ℂ.P 𝒯
  have hS : ∀ q, q ∈ S ↔ q ∈ ℂ.P ∧ 𝒯 q := fun q => mem_sep (h := hd h𝒯 (.var _))
  let O : U := sep (Rl U) fun x => ∃ s, s ∈ e S ∧ s ⊆ x
  have hO : ∀ x, x ∈ O ↔ x ∈ Rl U ∧ ∃ s, s ∈ e S ∧ s ⊆ x := fun x => mem_sep
  let N : U := lam omega fun k => sep (Rl U) fun x => ∀ t, t ∈ app f k → ¬ t ⊆ x
  have hN : ∀ k, k ∈ omega → app N k = sep (Rl U) fun x => ∀ t, t ∈ app f k → ¬ t ⊆ x :=
    fun k hk => app_lam hk
  have hN' : IsFn N omega := isFn_lam omega
  refine ⟨O, (mem_sep).2 ⟨mem_power.2 fun x hx => ((hO x).1 hx).1,
    fun x hx => ((hO x).1 hx).1, fun x hx => ?_⟩, N, hN', fun k hk => ?_, fun x hx h3 => ?_⟩
  · obtain ⟨hx, s, hs, hsx⟩ := (hO x).1 hx
    have hs' : s ∈ FinSeq (omega : U) := by
      rw [← heP]; exact e.subset_iff.2 (fun q hq => ((hS q).1 hq).1) s hs
    obtain ⟨n, hn, h3⟩ := (isOpenR_cone hs').2 x ((mem_sep).2 ⟨hx, hsx⟩)
    exact ⟨n, hn, fun y hy h4 => (hO y).2 ⟨hy, s, hs, ((mem_sep).1 (h3 y hy h4)).2⟩⟩
  · obtain ⟨D, hD, h3⟩ := hf.2.1 k hk
    rw [hN k hk, h3]
    refine isNwd_avoid fun s hs => ?_
    obtain ⟨s, hs', rfl⟩ := e.mem_map.1 (heP ▸ hs)
    obtain ⟨t, ht, h4⟩ := hD.2 s hs'
    exact ⟨e t, e.mem_iff.2 ht, ((hle _ _).1 (e.le_iff.2 h4)).1, ((hle _ _).1 (e.le_iff.2 h4)).2.2⟩
  -- the initial segments of `x` form a generic filter
  let g : U := sep (FinSeq omega) fun s => s ⊆ x
  have hg : ∀ s, s ∈ g ↔ s ∈ FinSeq omega ∧ s ⊆ x := fun s => mem_sep
  obtain ⟨k, hk⟩ : ∃ k : Generic ℂ, IsImg e k g := by
    refine hf.exists_generic (fun s hs => heP ▸ ((hg s).1 hs).1) (fun p hp q hq => ?_)
      (fun p hp q hq => ?_) fun i hi => ?_
    · obtain ⟨-, hq, h4⟩ := (hle _ _).1 hq
      exact (hg q).2 ⟨hq, Subset.trans h4 ((hg p).1 hp).2⟩
    · obtain ⟨hp', h4⟩ := (hg p).1 hp
      obtain ⟨hq', h5⟩ := (hg q).1 hq
      rcases subset_or_subset_of_subset hx hp' hq' h4 h5 with h6 | h6
      · exact ⟨q, hq, (hle _ _).2 ⟨hq', hp', h6⟩, (hle _ _).2 ⟨hq', hq', Subset.refl _⟩⟩
      · exact ⟨p, hp, (hle _ _).2 ⟨hp', hp', Subset.refl _⟩, (hle _ _).2 ⟨hp', hq', h6⟩⟩
    · have h4 := h3 i hi
      rw [hN i hi, mem_sep, and_iff_right hx] at h4
      push Not at h4
      obtain ⟨t, ht, h5⟩ := h4
      obtain ⟨D, hD, h6⟩ := hf.2.1 i hi
      exact ⟨t, ht, (hg t).2 ⟨heP ▸ e.subset_iff.2 hD.1 t (h6 ▸ ht), h5⟩⟩
  have hgx : sUnion g = x := by
    refine Subset.antisymm (fun z hz => ?_) fun z hz => ?_
    · obtain ⟨s, hs, hz⟩ := mem_sUnion.1 hz; exact ((hg s).1 hs).2 z hz
    · obtain ⟨a, ha, h4⟩ := (mem_Rl.1 hx).isFn.mem_iff.1 hz
      exact mem_sUnion.2 ⟨rst x (succ a), (hg _).2 ⟨(mem_Rl.1 hx).rst_mem_FinSeq
        (succ_mem_omega ha), rst_subset⟩, mem_rst_iff.2 ⟨hz, a, mem_succ.2 (.inr rfl), _, h4⟩⟩
  have h4 : ∀ q, q ∈ k → (𝒯 q → x ∈ A) ∧ (𝒯' q → x ∉ A) := fun q hq => by
    have h5 := h2 k g hk hk.emb hk.emb_val q hq
    rw [hk.emb.map_sUnion, hk.emb_gen, hgx] at h5
    exact ⟨fun h6 => (hAc x).2 (h5.1 h6), fun h6 h7 => h5.2 h6 ((hAc x).1 h7)⟩
  constructor
  · intro hxA
    obtain ⟨p, hp⟩ := k.exists_mem
    obtain ⟨q, hq, -, h5⟩ := k.meets_below (D := fun q => 𝒯 q ∨ 𝒯' q) (h𝒯.or h𝒯') hp
      fun q hq => h1 q hq.1
    refine (hO x).2 ⟨hx, e q, e.mem_iff.2 ((hS q).2 ⟨k.mem_P hq, h5.resolve_right fun h6 =>
      (h4 q hq).2 h6 hxA⟩), ((hg _).1 (hk.mem_iff.2 hq)).2⟩
  · intro hxO
    obtain ⟨-, s, hs, hsx⟩ := (hO x).1 hxO
    obtain ⟨q, hq, rfl⟩ := e.mem_map.1 hs
    obtain ⟨hqP, hq⟩ := (hS q).1 hq
    exact (h4 q (hk.mem_iff.1 ((hg _).2 ⟨heP ▸ e.mem_iff.2 hqP, hsx⟩))).1 hq

end CollapseLike

end Larson2012
