module

public import SetModel.Forcing.SymmetricChain
public import SetModel.Forcing.SymmetricCollapse

/-!
# Forcing a symmetric collapse for a chain of extensions

Let `l` be a strong limit cardinal of `V`, and let `g ∈ U` be a chain of `V`-generic filters `g_n`
for partial orders in `V_l` such that each `V_α`, `α < l`, is countable in some `V[g_n]`. The
partial order `chainP` of `U` consists of the `V`-generic filters for `Col(ω, <α)`, `α < l`, that
belong to some `V[g_n]`, ordered by extension. If `K` is generic over `U` for it, then the union of
the filters in `K` is a `V`-generic filter `H` for `Col(ω, <l)`, and the union of the models
`V[g_n]` is the union of the models `V[H ∩ Col(ω, <α)]`, `α < l`. This is the argument in the proof
of Theorem 6.2 of the paper, for a chain of extensions in place of the generic ultrapower.

The conditions are filters in the models `V[g_n]`, and not arbitrary filters of `U`, because `U` can
have reals that belong to no `V[g_n]`. The module `Larson2012.Basic.Forcing.CollapseFilters` treats
the partial order of Theorem 6.2 itself, for an inaccessible cardinal `δ` that is `ω₁` in `U`: there
all filters of `U` are conditions.
-/

@[expose] public section

namespace SetModel

universe u

open SymmetricCollapse

variable {V U : Type u} [L.Structure V] [L.Structure U] [IsZFC V] [IsZFC U] [Countable V]
  {e : EndEmb V U} {l q : V} {g : U}

/-- The pairs `(α, h)` such that `h` is a `V`-generic filter for `Col(ω, <α)` that belongs to an
extension by a filter of the chain `g`, and that is compatible with the condition `q`. -/
noncomputable def chainP (e : EndEmb V U) (l q : V) (g : U) : U := sep (HP e l) fun z =>
  (∃ n t : U, n ∈ (omega : U) ∧ t ∈ e (power (prod (colP l) (Vs l))) ∧
    psnd z = ev (app g n) (selN t)) ∧
    e q ∩ colS (pfst z) ∈ psnd z

omit [Countable V] in
theorem mem_chainP (h : IsChain e l g) (hl : IsOrd l) {z : U} : z ∈ chainP e l q g ↔
    ∃ α, α ∈ l ∧ ∃ (k : Generic (levyCol α)) (s : U), z = opair (e α) s ∧ IsImg e k s ∧
      q ∩ colS α ∈ k ∧ ∃ n, n ∈ (omega : U) ∧ InExt e (app g n) s := by
  rw [chainP, mem_sep, mem_HP hl]
  constructor
  · rintro ⟨⟨α, hα, k, s, rfl, hs⟩, ⟨n, t, hn, ht, h1⟩, h2⟩
    rw [psnd_opair] at h1 h2
    rw [pfst_opair, ← e.map_colS, ← e.map_inter, IsImg.mem_iff hs] at h2
    obtain ⟨t, -, rfl⟩ := e.mem_map.1 ht
    exact ⟨α, hα, k, s, rfl, hs, h2, n, hn, h1 ▸ inExt_selN _ t⟩
  · rintro ⟨α, hα, k, s, rfl, hs, h2, n, hn, h1⟩
    refine ⟨⟨α, hα, k, s, rfl, hs⟩, ?_, ?_⟩
    · obtain ⟨t, ht, h3⟩ := h.exists_selN hl hn h1 fun x hx => by
        obtain ⟨p, hp, rfl⟩ := (hs x).1 hx
        exact e.mem_iff.2 (colP_mono (hl.1 α hα) _ (k.mem_P hp))
      exact ⟨n, t, hn, ht, by rw [psnd_opair]; exact h3⟩
    · rw [pfst_opair, psnd_opair, ← e.map_colS, ← e.map_inter, IsImg.mem_iff hs]
      exact h2

/-- The order of the pairs `(α, h)`: extension of the filter. -/
noncomputable def chainR (e : EndEmb V U) (l q : V) (g : U) : U :=
  sep (prod (chainP e l q g) (chainP e l q g)) fun w =>
    pfst (psnd w) ⊆ pfst (pfst w) ∧ psnd (psnd w) ⊆ psnd (pfst w)

omit [Countable V] in
theorem le_chainR {z z' : U} : Le (chainP e l q g) (chainR e l q g) z' z ↔
    z' ∈ chainP e l q g ∧ z ∈ chainP e l q g ∧ pfst z ⊆ pfst z' ∧ psnd z ⊆ psnd z' := by
  unfold Le
  refine and_congr_right fun h1 => and_congr_right fun h2 => ?_
  rw [chainR, mem_sep, opair_mem_prod, pfst_opair, psnd_opair]
  exact ⟨fun h => h.2, fun h => ⟨⟨h1, h2⟩, h⟩⟩

/-- Extension of conditions: a condition `(α, h)` has an extension `(α', h')` such that `h'`
contains a given `b ≤ q` with `b ∩ Col(ω, <α) ∈ h`, and `g_n ∈ V[h']`. -/
theorem IsChain.exists_le_chain (h : IsChain e l g) (hl : IsLim l) (hω : omega ∈ l)
    (hs : ∀ α, α ∈ l → SizeLt (Vs α) l) {α b : V} (hα : α ∈ l) {k : Generic (levyCol α)} {s n : U}
    (hk : IsImg e k s) (hz : opair (e α) s ∈ chainP e l q g) (hb : b ∈ colP l) (hqb : q ⊆ b)
    (hq : q ∈ colP l) (hbα : b ∩ colS α ∈ k) (hn : n ∈ (omega : U)) :
    ∃ α', α' ∈ l ∧ ∃ (k' : Generic (levyCol α')) (s' : U), IsImg e k' s' ∧ b ∈ k' ∧
      InExt e s' (app g n) ∧
      Le (chainP e l q g) (chainR e l q g) (opair (e α') s') (opair (e α) s) := by
  obtain ⟨α₁, -, k₁, s₁, h1, -, -, m, hm, h2⟩ := (mem_chainP h hl.1).1 hz
  obtain ⟨-, rfl⟩ := opair_inj.1 h1
  have h3 := isOrd_omega.union_mem hn hm
  have h4 := (h.inExt hl.1 hm h3 fun z hz => mem_union.2 (.inr hz))
  have h5 : InExt e (app g (n ∪ m)) s := by
    obtain ⟨ℚ, -, -, k₂, h5⟩ := h.small _ h3
    exact IsImg.trans (k := k₂) h5 h4 h2
  obtain ⟨m', hm', -, α', hα', hαα, k', s', h6, h7, h8, h9, h10⟩ :=
    h.exists_step hl hω hs h3 hα hk h5 hb hbα
  refine ⟨α', hα', k', s', h6, h9, ?_, le_chainR.2 ⟨(mem_chainP h hl.1).2
    ⟨α', hα', k', s', rfl, h6, k'.up h9 (le_colR.2 ⟨k'.mem_P h9, inter_colS_mem hq α', fun z hz =>
      hqb z (mem_inter.1 hz).1⟩), m', hm', h7⟩, hz, ?_, ?_⟩⟩
  · exact IsImg.trans (k := k') h6 h10 (h.inExt hl.1 hn h3 fun z hz => mem_union.2 (.inl hz))
  · rw [pfst_opair, pfst_opair]; exact e.subset_iff.2 hαα
  · rw [psnd_opair, psnd_opair]; exact h8

/-- The partial order `chainP` is not empty. -/
theorem IsChain.exists_mem_chainP (h : IsChain e l g) (hl : IsLim l) (hq : q ∈ colP l) :
    ∃ z, z ∈ chainP e l q g := by
  obtain ⟨k, hk⟩ := exists_generic (levyCol (∅ : V)) (empty_mem_colP ∅)
  have h1 : ∀ q, q ∈ colP (∅ : V) → q = ∅ := fun _ hq => eq_empty_of_mem_colP hq
  refine ⟨opair (e ∅) (e (colP ∅)), (mem_chainP h hl.1).2 ⟨∅, empty_mem_lim hl, k, _, rfl,
    fun x => ?_, ?_, ∅, empty_mem_omega, chk (colP ∅), by simp⟩⟩
  · rw [e.mem_map]
    exact ⟨fun ⟨q, hq, h2⟩ => ⟨q, h1 q hq ▸ hk, h2⟩, fun ⟨q, hq, h2⟩ => ⟨q, k.mem_P hq, h2⟩⟩
  · rw [h1 _ (inter_colS_mem hq ∅)]; exact hk

/-- **The forcing for a chain.** The partial order `(chainP, chainR)` of `U` adds a `V`-generic
filter `H` for `Col(ω, <l)` that contains a given condition, such that the union of the models
`V[g_n]` is the union of the models `V[H ∩ Col(ω, <α)]`, `α < l`. The filter `H` is the union of the
filters in the generic filter `K`. -/
theorem IsChain.exists_forcing (h : IsChain e l g) (hl : IsLim l) (hω : omega ∈ l)
    (hs : ∀ α, α ∈ l → SizeLt (Vs α) l) (hq : q ∈ colP l) :
    ∃ ℚ : ForcingNotion U, ℚ.P = chainP e l q g ∧ ℚ.R = chainR e l q g ∧
      ∀ K : Generic ℚ, ∃ (H : Generic (levyCol l)) (S : K.Ext),
      IsImg (K.chkEmb.comp e) H S ∧ q ∈ H ∧ (∀ p, p ∈ H ↔ ∃ z, z ∈ K ∧ e p ∈ psnd z) ∧
      ∀ y, (∃ n, n ∈ (omega : U) ∧ ∃ a, y = ev (K.chkEmb (app g n)) (K.chkEmb (e a))) ↔
        ∃ α, α ∈ l ∧ ∃ a, y = ev (S ∩ K.chkEmb (e (colP α))) (K.chkEmb (e a)) := by
  have hlO := hl.1
  let ℚ : ForcingNotion U := ⟨chainP e l q g, chainR e l q g, h.exists_mem_chainP hl hq,
    fun z hz => le_chainR.2 ⟨hz, hz, Subset.refl _, Subset.refl _⟩, fun a b c h1 h2 => by
      obtain ⟨h3, h4, h5, h6⟩ := le_chainR.1 h1
      obtain ⟨h7, h8, h9, h10⟩ := le_chainR.1 h2
      exact le_chainR.2 ⟨h3, h8, fun z hz => h5 z (h9 z hz), fun z hz => h6 z (h10 z hz)⟩⟩
  refine ⟨ℚ, rfl, rfl, fun K => ?_⟩
  have hKm : ∀ {z}, z ∈ K → ∃ α, α ∈ l ∧ ∃ (k : Generic (levyCol α)) (s : U), z = opair (e α) s ∧
      IsImg e k s ∧ q ∩ colS α ∈ k ∧ ∃ n, n ∈ (omega : U) ∧ InExt e (app g n) s :=
    fun hz => (mem_chainP h hlO).1 (K.mem_P hz)
  have hdir : ∀ {z z'}, z ∈ K → z' ∈ K → ∃ w, w ∈ K ∧ psnd z ⊆ psnd w ∧ psnd z' ⊆ psnd w :=
      fun hz hz' => by
    obtain ⟨w, hw, h1, h2⟩ := K.dir hz hz'
    exact ⟨w, hw, (le_chainR.1 h1).2.2.2, (le_chainR.1 h2).2.2.2⟩
  -- a dense set of `Col(ω, <l)` is met below `q`, by a filter that has `g_n` in its extension
  have hmeets : ∀ (Q : V) (n : U), n ∈ (omega : U) →
      (∀ a, a ∈ colP l → ∃ b, b ∈ Q ∧ b ∈ colP l ∧ a ⊆ b) →
      ∃ b, b ∈ Q ∧ q ⊆ b ∧ ∃ z t, z ∈ K ∧ e b ∈ psnd z ∧
        t ∈ e (power (prod (Vs l) (colP l))) ∧ app g n = ev (psnd z) (selN t) := fun Q n hn hQ => by
    obtain ⟨z, hz, x, t, hx, hqx, hxz, ht, h1⟩ := K.meets' (D := fun z => ∃ x t, x ∈ e Q ∧
        e q ⊆ x ∧ x ∈ psnd z ∧ t ∈ e (power (prod (Vs l) (colP l))) ∧
          app g n = ev (psnd z) (selN t)) (by prove_def) fun z hz => by
      obtain ⟨α, hα, k, s, rfl, hk, hqk, -⟩ := (mem_chainP h hlO).1 hz
      obtain ⟨b, hb, hbl, hqb, hbk⟩ := k.exists_colP_ext hlO hα hq hqk hQ
      obtain ⟨α', hα', k', s', h1, h2, h3, h4⟩ :=
        h.exists_le_chain hl hω hs hα hk hz hbl hqb hq hbk hn
      obtain ⟨t, ht, h5⟩ := IsImg.exists_selN h1 h3 (h.subset_Vs hlO hn)
      refine ⟨_, h4, e b, e t, e.mem_iff.2 hb, e.subset_iff.2 hqb, ?_, e.mem_iff.2 (mem_power.2
        fun z hz => ?_), ?_⟩
      · rw [psnd_opair]; exact (IsImg.mem_iff h1).2 h2
      · obtain ⟨u, p, hu, hp, rfl⟩ := mem_prod.1 (mem_power.1 ht z hz)
        exact opair_mem_prod.2 ⟨hu, colP_mono (hlO.1 α' hα') _ hp⟩
      · rw [psnd_opair]; exact h5
    obtain ⟨b, hb, rfl⟩ := e.mem_map.1 hx
    exact ⟨b, hb, e.subset_iff.1 hqx, z, t, hz, hxz, ht, h1⟩
  -- the union of the filters
  let H : Generic (levyCol l) := {
    carrier := {p | ∃ z, z ∈ K ∧ e p ∈ psnd z}
    mem_P := by
      rintro p ⟨z, hz, hp⟩
      obtain ⟨α, hα, k, s, rfl, hk, -⟩ := hKm hz
      rw [psnd_opair] at hp
      exact colP_mono (hlO.1 α hα) _ (k.mem_P ((IsImg.mem_iff hk).1 hp))
    up := by
      rintro p r ⟨z, hz, hp⟩ hpr
      obtain ⟨α, hα, k, s, rfl, hk, -⟩ := hKm hz
      rw [psnd_opair] at hp
      have hp' := (IsImg.mem_iff hk).1 hp
      obtain ⟨-, hr, h2⟩ := le_colR.1 hpr
      have hr' : r ∈ colP α := by
        have := inter_colS_mem hr α
        rwa [show r ∩ colS α = r from ext fun z => ⟨fun hz => (mem_inter.1 hz).1,
          fun hz => mem_inter.2 ⟨hz, colP_subset (k.mem_P hp') (h2 z hz)⟩⟩] at this
      exact ⟨_, hz, by
        rw [psnd_opair]
        exact (IsImg.mem_iff hk).2 (k.up hp' (le_colR.2 ⟨k.mem_P hp', hr', h2⟩))⟩
    dir := by
      rintro p r ⟨z, hz, hp⟩ ⟨z', hz', hr⟩
      obtain ⟨w, hw, h1, h2⟩ := hdir hz hz'
      have h3 := h1 _ hp
      have h4 := h2 _ hr
      obtain ⟨α, hα, k, s, rfl, hk, -⟩ := hKm hw
      rw [psnd_opair] at h3 h4
      have hp' := (IsImg.mem_iff hk).1 h3
      have hr' := (IsImg.mem_iff hk).1 h4
      obtain ⟨t, ht, h7, h8⟩ := k.dir hp' hr'
      have hm := colP_mono (hlO.1 α hα)
      exact ⟨t, ⟨_, hw, by rw [psnd_opair]; exact (IsImg.mem_iff hk).2 ht⟩,
        le_colR.2 ⟨hm _ (k.mem_P ht), hm _ (k.mem_P hp'), (le_colR.1 h7).2.2⟩,
        le_colR.2 ⟨hm _ (k.mem_P ht), hm _ (k.mem_P hr'), (le_colR.1 h8).2.2⟩⟩
    meets := fun D hD => by
      obtain ⟨b, hb, -, z, t, hz, hbz, -⟩ := hmeets D ∅ empty_mem_omega fun a ha => by
        obtain ⟨b, hb, h1⟩ := hD a ha
        obtain ⟨h2, -, h3⟩ := le_colR.1 h1
        exact ⟨b, hb, h2, h3⟩
      exact ⟨b, hb, z, hz, hbz⟩ }
  let i := K.chkEmb.comp e
  let S : K.Ext := bigU K.gen psnd
  have hS : IsImg i H S := fun x => by
    rw [show x ∈ S ↔ _ from mem_bigU]
    constructor
    · rintro ⟨w, hw, hx⟩
      obtain ⟨z, hz, rfl⟩ := K.mem_gen.1 hw
      change x ∈ psnd (K.chkEmb z) at hx
      rw [← K.chkEmb.map_psnd] at hx
      obtain ⟨u, hu, rfl⟩ := K.chkEmb.mem_map.1 hx
      obtain ⟨α, hα, k, s, rfl, hk, -⟩ := hKm hz
      rw [psnd_opair] at hu
      obtain ⟨p, hp, rfl⟩ := (hk u).1 hu
      exact ⟨p, ⟨_, hz, by rw [psnd_opair]; exact (IsImg.mem_iff hk).2 hp⟩, rfl⟩
    · rintro ⟨p, ⟨z, hz, hp⟩, rfl⟩
      exact ⟨K.chkEmb z, K.chk_mem_gen.2 hz, by
        rw [← K.chkEmb.map_psnd]; exact K.chkEmb.mem_iff.2 hp⟩
  -- the restrictions of the union
  have hres : ∀ {α β : V} {s : U}, opair (e α) s ∈ K → β ⊆ α →
      S ∩ i (colP β) = K.chkEmb (s ∩ e (colP β)) := fun {α β s} hz hβ => by
    obtain ⟨α', hα, k, s', h1, hk, -⟩ := hKm hz
    obtain ⟨h2, rfl⟩ := opair_inj.1 h1
    obtain rfl := e.eq_iff.1 h2
    refine ext fun x => ?_
    rw [mem_inter, hS x, K.chkEmb.mem_map]
    constructor
    · rintro ⟨⟨p, hp, rfl⟩, hx⟩
      have h3 := i.mem_iff.1 hx
      refine ⟨e p, mem_inter.2 ⟨(IsImg.mem_iff hk).2 (k.mem_of_subset H (fun a ha => ⟨_, hz, ?_⟩)
        (colP_mono hβ _ h3) hp), e.mem_iff.2 h3⟩, rfl⟩
      rw [psnd_opair]; exact (IsImg.mem_iff hk).2 ha
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨h3, h4⟩ := mem_inter.1 hu
      obtain ⟨p, hp, rfl⟩ := (hk u).1 h3
      exact ⟨⟨p, ⟨_, hz, by rw [psnd_opair]; exact h3⟩, rfl⟩, K.chkEmb.mem_iff.2 h4⟩
  refine ⟨H, S, hS, ?_, fun p => Iff.rfl, fun y => ⟨?_, ?_⟩⟩
  · obtain ⟨b, -, hqb, z, t, hz, hbz, -⟩ := hmeets (colP l) ∅ empty_mem_omega fun a ha =>
      ⟨a, ha, ha, Subset.refl _⟩
    have hb : b ∈ H := ⟨z, hz, hbz⟩
    exact H.up hb (le_colR.2 ⟨H.mem_P hb, hq, hqb⟩)
  · rintro ⟨n, hn, a, rfl⟩
    obtain ⟨-, -, -, z, t, hz, -, ht, h1⟩ := hmeets (colP l) n hn fun a ha =>
      ⟨a, ha, ha, Subset.refl _⟩
    obtain ⟨α, hα, k, s, rfl, hk, -⟩ := hKm hz
    obtain ⟨t, -, rfl⟩ := e.mem_map.1 ht
    rw [psnd_opair] at h1
    obtain ⟨b, hb⟩ := IsImg.trans (k := k) hk (h1 ▸ inExt_selN s t) ⟨a, rfl⟩
    refine ⟨α, hα, b, ?_⟩
    rw [show S ∩ K.chkEmb (e (colP α)) = _ from hres hz (Subset.refl _), ← K.chkEmb.map_ev, hb,
      ← K.chkEmb.map_ev]
    congr 2
    exact ext fun x => ⟨fun hx => mem_inter.2 ⟨hx, by
      obtain ⟨p, hp, rfl⟩ := (hk x).1 hx
      exact e.mem_iff.2 (k.mem_P hp)⟩, fun hx => (mem_inter.1 hx).1⟩
  · rintro ⟨α, hα, a, rfl⟩
    obtain ⟨b, hb, -, z, t, hz, hbz, -⟩ := hmeets (sep (colP l) fun x => x ∉ colP α) ∅
      empty_mem_omega fun a ha => by
        obtain ⟨b, h1, h2, h3⟩ := exists_notMem_colP hl hα ha
        exact ⟨b, (mem_sep).2 ⟨h1, h3⟩, h1, h2⟩
    obtain ⟨β, hβ, k, s, rfl, hk, -, n, hn, h1⟩ := hKm hz
    rw [psnd_opair] at hbz
    have h2 : α ⊆ β := ((hlO.mem hβ).mem_or_subset (hlO.mem hα)).elim (fun h3 =>
      (((mem_sep).1 hb).2 (colP_mono ((hlO.mem hα).1 _ h3) _
        (k.mem_P ((IsImg.mem_iff hk).1 hbz)))).elim) id
    obtain ⟨ℚ', -, -, k', hk'⟩ := h.small n hn
    obtain ⟨c, hc⟩ := IsImg.trans (k := k') hk' h1 (IsImg.trans (k := k) hk
      (IsImg.inExt_inter hk (colP α)) ⟨a, rfl⟩)
    refine ⟨n, hn, c, ?_⟩
    rw [show S ∩ K.chkEmb (e (colP α)) = _ from hres hz h2, ← K.chkEmb.map_ev, hc,
      ← K.chkEmb.map_ev]

end SetModel
