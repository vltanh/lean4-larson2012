module

public import SetModel.Forcing.SymmetricCollapse

/-!
# The partial order of the generic filters on the initial segments of a Levy collapse

Let `U` be a model of ZFC that contains `V`, and let `δ` be a limit ordinal of `V`. The conditions
of the partial order `collapseFilters e hδ` of `U` are the filters `h ∈ U` that are `V`-generic for
`Col(ω, <α)`, for some `α < δ`, ordered by extension. This is the partial order `P` in the proof of
Theorem 6.2 of P. B. Larson, *Six lectures on the stationary tower*.

Suppose that `δ` is inaccessible in `V`, that `δ` is `ω₁` in `U`, and that every `ω`-sequence of `U`
of elements of `V` belongs to an extension of `V` by a forcing notion of `V_δ`. Let `K` be any
`U`-generic filter on this partial order.

* `EndEmb.Caught.exists_filterUnion`: the union `H` of the filters in `K` is `V`-generic for
  `Col(ω, <δ)`.
* `EndEmb.Caught.exists_eq_of_isFn`: every `ω`-sequence of `U` of elements of `V` is in `V[H]`.
* `EndEmb.Caught.exists_eq_of_isFn_ext`: every `ω`-sequence of `V[H]` of elements of `V` is in `U`,
  if `U` has the ordinals of `V`.

The module `Larson2012.Sharps.ChainForcing` treats the variant for a singular limit `λ` of Woodin
cardinals, where the conditions are filters in the extensions of a chain.

The proofs are adapted from the module `SetModel.Forcing.SymmetricCollapse` of SetModel (commit
97f30e7, license Apache-2.0), which states these facts for one filter `K` that is chosen there.
-/

@[expose] public section

namespace SetModel

universe u v

open SymmetricCollapse

variable {V : Type u} [L.Structure V] {U : Type v} [L.Structure U]

/-- The filter of all conditions of the trivial partial order `Col(ω, <0)`. -/
def trivialGeneric [IsZF V] : Generic (levyCol (∅ : V)) where
  carrier := {q | q ∈ colP ∅}
  mem_P := id
  up _ h := h.2.1
  dir {p q} hp hq := by
    obtain rfl := eq_empty_of_mem_colP hp
    obtain rfl := eq_empty_of_mem_colP hq
    exact ⟨∅, hp, (levyCol ∅).isPoset.refl hp, (levyCol ∅).isPoset.refl hp⟩
  meets _ hD := let ⟨d, hd, h1, _⟩ := hD ∅ (empty_mem_colP ∅); ⟨d, hd, Set.mem_ofPred.2 h1⟩

theorem mem_trivialGeneric [IsZF V] {q : V} :
    q ∈ trivialGeneric (V := V) ↔ q ∈ colP (∅ : V) := Iff.rfl

theorem mem_map_trivialGeneric [IsZF V] [IsZF U] (e : EndEmb V U) (x : U) :
    x ∈ e (colP (∅ : V)) ↔ ∃ q, q ∈ trivialGeneric (V := V) ∧ x = e q := by
  simp only [mem_trivialGeneric]; exact e.mem_map

/-- **The partial order of the filters on the initial segments of `Col(ω, <δ)`.** The conditions are
the pairs `(α, h)` for which `h ∈ U` is a `V`-generic filter on `Col(ω, <α)`, with `α < δ`. The
order is extension: `(α', h') ≤ (α, h)` if `α ⊆ α'` and `h ⊆ h'`. -/
noncomputable def collapseFilters [IsZF V] [IsZF U] (e : EndEmb V U) {δ : V} (hδ : IsLim δ) :
    ForcingNotion U where
  P := HP e δ
  R := HR e δ
  isPoset := by
    refine ⟨⟨opair (e ∅) (e (colP ∅)),
      (mem_HP hδ.1).2 ⟨∅, ?_, trivialGeneric, _, rfl, fun x => ?_⟩⟩,
      fun z hz => le_HR.2 ⟨hz, hz, Subset.refl _, Subset.refl _⟩, fun a b c h1 h2 => ?_⟩
    · obtain ⟨α, hα⟩ := hδ.2.1
      exact (isOrd_empty.mem_or_subset hδ.1).resolve_right fun h => notMem_empty α (h α hα)
    · exact mem_map_trivialGeneric e x
    · obtain ⟨h3, -, h5, h6⟩ := le_HR.1 h1
      obtain ⟨-, h8, h9, h10⟩ := le_HR.1 h2
      exact le_HR.2 ⟨h3, h8, Subset.trans h9 h5, Subset.trans h10 h6⟩

/-- A partial order with the conditions and the order of `collapseFilters` is this partial order. -/
theorem eq_collapseFilters [IsZF V] [IsZF U] {e : EndEmb V U} {δ : V} (hδ : IsLim δ)
    {ℍ : ForcingNotion U} (hP : ℍ.P = HP e δ) (hR : ℍ.R = HR e δ) : ℍ = collapseFilters e hδ := by
  obtain ⟨P, R, h⟩ := ℍ; subst hP hR; rfl

section Filters

variable [IsZF V] [IsZF U] {e : EndEmb V U} {δ : V} {hδ : IsLim δ}
  {K : Generic (collapseFilters e hδ)} {H : Generic (levyCol δ)}

theorem exists_of_mem_collapseFilters {z : U} (hz : z ∈ K) :
    ∃ α, α ∈ δ ∧ ∃ (h : Generic (levyCol α)) (s : U),
      z = opair (e α) s ∧ ∀ x, x ∈ s ↔ ∃ q, q ∈ h ∧ x = e q :=
  (mem_HP hδ.1).1 (K.mem_P hz)

/-- The extension `V[H]` by the union of the filters in `K` is a submodel of `U[K]`. -/
theorem exists_filterUnion_ext {H : Generic (levyCol δ)}
    (hH : ∀ q, q ∈ H ↔ ∃ z, z ∈ K ∧ e q ∈ psnd z) :
    ∃ E : EndEmb H.Ext K.Ext, ∀ x, E (H.chkEmb x) = K.chkEmb (e x) := by
  let i := K.chkEmb.comp e
  have hg : ∀ x, x ∈ bigU K.gen psnd ↔ ∃ q, q ∈ H ∧ x = i q := fun x => by
    rw [mem_bigU]
    constructor
    · rintro ⟨w, hw, hx⟩
      obtain ⟨z, hz, rfl⟩ := K.mem_gen.1 hw
      change x ∈ psnd (K.chkEmb z) at hx
      rw [← K.chkEmb.map_psnd] at hx
      obtain ⟨u, hu, rfl⟩ := K.chkEmb.mem_map.1 hx
      obtain ⟨α, hα, h, s, rfl, hs⟩ := exists_of_mem_collapseFilters hz
      obtain ⟨q, hq, rfl⟩ := (hs u).1 (by rwa [psnd_opair] at hu)
      exact ⟨q, (hH q).2 ⟨_, hz, hu⟩, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨z, hz, hq⟩ := (hH q).1 hq
      exact ⟨K.chkEmb z, K.chk_mem_gen.2 hz, by
        rw [← K.chkEmb.map_psnd]; exact K.chkEmb.mem_iff.2 hq⟩
  exact ⟨Generic.evEmb i fun q => (hg _).trans
    ⟨fun ⟨q', h1, h2⟩ => i.eq_iff.1 h2 ▸ h1, fun h1 => ⟨q, h1, rfl⟩⟩,
    fun x => Generic.evEmb_chk i _ x⟩

/-- The filters in `K` are subsets of their union. -/
private theorem mem_union_of_mem (hH : ∀ q, q ∈ H ↔ ∃ z, z ∈ K ∧ e q ∈ psnd z) {α : V}
    {h : Generic (levyCol α)} {s : U} (hz : opair (e α) s ∈ K)
    (hs : ∀ x, x ∈ s ↔ ∃ q, q ∈ h ∧ x = e q) {a : V} (ha : a ∈ h) : a ∈ H :=
  (hH a).2 ⟨_, hz, by rw [psnd_opair]; exact (hs _).2 ⟨a, ha, rfl⟩⟩

private theorem empty_mem_generic {α : V} (h : Generic (levyCol α)) :
    (∅ : V) ∩ colS α ∈ h := by
  rw [show (∅ : V) ∩ colS α = ∅ from SetModel.ext fun z =>
    ⟨fun hz => (mem_inter.1 hz).1, fun hz => (notMem_empty z hz).elim⟩]
  obtain ⟨a, ha⟩ := h.exists_mem
  exact h.up ha (le_colR.2 ⟨h.mem_P ha, empty_mem_colP α, fun z hz => (notMem_empty z hz).elim⟩)

end Filters

namespace EndEmb

variable [IsZFC V] [IsZFC U] {e : EndEmb V U} {δ : V}

namespace Caught

/-- **Extension of the conditions.** A condition `(α, h)` has an extension `(α', h')` with `α' > β`
such that `h'` contains a given condition `q` with `q ↾ α ∈ h`, and such that a given `ω`-sequence
of elements of `V` belongs to `V[h']`. -/
theorem exists_le_filter [Countable V] (hc : e.Caught δ) (hδ : IsInacc δ) (hω₁ : IsOmega1 (e δ))
    {α β q : V} (hα : α ∈ δ) (h : Generic (levyCol α)) {s : U}
    (hs : ∀ x, x ∈ s ↔ ∃ q, q ∈ h ∧ x = e q) (hq : q ∈ colP δ) (hqα : q ∩ colS α ∈ h) (hβ : β ∈ δ)
    {y : U} (hy : IsFn y omega) (hy' : ∀ n, n ∈ (omega : U) → ∃ v, app y n = e v) :
    ∃ α', α' ∈ δ ∧ β ∈ α' ∧ ∃ (h' : Generic (levyCol α')) (s' : U),
      (∀ x, x ∈ s' ↔ ∃ q, q ∈ h' ∧ x = e q) ∧ q ∈ h' ∧ (∃ a, y = ev s' (e a)) ∧
        Le (HP e δ) (HR e δ) (opair (e α') s') (opair (e α) s) := by
  have hδO := hδ.1.1.1
  obtain ⟨α', h1, h2, h3, h', s', h4, h5, h6, h7⟩ :=
    hc.exists_extend hδ hω₁ hα h hs hq hqα hβ hy hy'
  refine ⟨α', h1, h2, h', s', h4, h6, h7, le_HR.2 ⟨(mem_HP hδO).2 ⟨α', h1, h', s', rfl, h4⟩,
    (mem_HP hδO).2 ⟨_, hα, h, s, rfl, hs⟩, ?_, ?_⟩⟩
  · rw [pfst_opair, pfst_opair]; exact e.subset_iff.2 h3
  · rw [psnd_opair, psnd_opair]; exact h5

/-- `exists_le_filter` without a sequence. -/
theorem exists_le_filter' [Countable V] (hc : e.Caught δ) (hδ : IsInacc δ) (hω₁ : IsOmega1 (e δ))
    {α β q : V} (hα : α ∈ δ) (h : Generic (levyCol α)) {s : U}
    (hs : ∀ x, x ∈ s ↔ ∃ q, q ∈ h ∧ x = e q) (hq : q ∈ colP δ) (hqα : q ∩ colS α ∈ h)
    (hβ : β ∈ δ) : ∃ α', α' ∈ δ ∧ β ∈ α' ∧ ∃ (h' : Generic (levyCol α')) (s' : U),
      (∀ x, x ∈ s' ↔ ∃ q, q ∈ h' ∧ x = e q) ∧ q ∈ h' ∧
        Le (HP e δ) (HR e δ) (opair (e α') s') (opair (e α) s) :=
  let ⟨α', h1, h2, h', s', h3, h4, _, h5⟩ := hc.exists_le_filter hδ hω₁ hα h hs hq hqα hβ
    (y := lam omega fun _ => ∅) (isFn_lam _) fun n hn => ⟨∅, by rw [e.map_empty]; exact app_lam hn⟩
  ⟨α', h1, h2, h', s', h3, h4, h5⟩

/-- Every condition of `Col(ω, <δ)` belongs to a filter of the partial order. -/
theorem exists_mem_collapseFilters [Countable V] (hc : e.Caught δ) (hδ : IsInacc δ)
    (hω₁ : IsOmega1 (e δ)) {p : V} (hp : p ∈ colP δ) :
    ∃ z, z ∈ (collapseFilters e hδ.1.1).P ∧ e p ∈ psnd z := by
  obtain ⟨α, hα⟩ := hδ.1.1.2.1
  have h0 : ∅ ∈ δ :=
    (isOrd_empty.mem_or_subset hδ.1.1.1).resolve_right fun h => notMem_empty α (h α hα)
  obtain ⟨α', -, -, h', s', h3, h4, h5⟩ := hc.exists_le_filter' hδ hω₁ h0 trivialGeneric
    (mem_map_trivialGeneric e) hp
    (mem_trivialGeneric.2 (inter_colS_mem hp ∅)) h0
  exact ⟨_, h5.1, by rw [psnd_opair]; exact (h3 _).2 ⟨p, h4, rfl⟩⟩

variable (hδ : IsInacc δ) (K : Generic (collapseFilters e hδ.1.1))

/-- **The union of the filters is generic.** For every `U`-generic filter `K` on the partial order
of the filters, the union `H` of the filters in `K` is a `V`-generic filter on `Col(ω, <δ)`. -/
theorem exists_filterUnion [Countable V] (hc : e.Caught δ) (hω₁ : IsOmega1 (e δ)) :
    ∃ H : Generic (levyCol δ), ∀ q, q ∈ H ↔ ∃ z, z ∈ K ∧ e q ∈ psnd z := by
  have hlim : IsLim δ := hδ.1.1
  have hδO := hlim.1
  refine ⟨{
    carrier := {q | ∃ z, z ∈ K ∧ e q ∈ psnd z}
    mem_P := ?_
    up := ?_
    dir := ?_
    meets := fun D hD => ?_ }, fun q => Iff.rfl⟩
  · rintro q ⟨z, hz, hq⟩
    obtain ⟨α, hα, h, s, rfl, hs⟩ := exists_of_mem_collapseFilters hz
    rw [psnd_opair] at hq
    obtain ⟨q', hq', h1⟩ := (hs _).1 hq
    exact e.eq_iff.1 h1 ▸ colP_mono (hδO.1 α hα) _ (h.mem_P hq')
  · rintro q r ⟨z, hz, hq⟩ hqr
    obtain ⟨α, hα, h, s, rfl, hs⟩ := exists_of_mem_collapseFilters hz
    rw [psnd_opair] at hq
    obtain ⟨q', hq', h1⟩ := (hs _).1 hq
    obtain rfl := e.eq_iff.1 h1
    obtain ⟨-, hr, h2⟩ := le_colR.1 hqr
    have hr' : r ∈ colP α := by
      have := inter_colS_mem hr α
      rwa [show r ∩ colS α = r from SetModel.ext fun z => ⟨fun hz => (mem_inter.1 hz).1,
        fun hz => mem_inter.2 ⟨hz, colP_subset (h.mem_P hq') (h2 z hz)⟩⟩] at this
    exact ⟨_, hz, by
      rw [psnd_opair]; exact (hs _).2 ⟨r, h.up hq' (le_colR.2 ⟨h.mem_P hq', hr', h2⟩), rfl⟩⟩
  · rintro q r ⟨z, hz, hq⟩ ⟨z', hz', hr⟩
    obtain ⟨w, hw, h1, h2⟩ := K.dir hz hz'
    have h3 := (le_HR.1 h1).2.2.2 _ hq
    have h4 := (le_HR.1 h2).2.2.2 _ hr
    obtain ⟨α, hα, h, s, rfl, hs⟩ := exists_of_mem_collapseFilters hw
    rw [psnd_opair] at h3 h4
    obtain ⟨q', hq', h5⟩ := (hs _).1 h3
    obtain rfl := e.eq_iff.1 h5
    obtain ⟨r', hr', h6⟩ := (hs _).1 h4
    obtain rfl := e.eq_iff.1 h6
    obtain ⟨t, ht, h7, h8⟩ := h.dir hq' hr'
    have hm := colP_mono (hδO.1 α hα)
    exact ⟨t, ⟨_, hw, by rw [psnd_opair]; exact (hs _).2 ⟨t, ht, rfl⟩⟩,
      le_colR.2 ⟨hm _ (h.mem_P ht), hm _ (h.mem_P hq'), (le_colR.1 h7).2.2⟩,
      le_colR.2 ⟨hm _ (h.mem_P ht), hm _ (h.mem_P hr'), (le_colR.1 h8).2.2⟩⟩
  · -- a dense set `D` of `Col(ω, <δ)` has elements in the extensions of each condition `(α, h)`
    obtain ⟨z, hz, x, hx, hxz⟩ :=
        K.meets' (D := fun z => ∃ x, x ∈ e D ∧ x ∈ psnd z) (by prove_def) fun z hz => by
      obtain ⟨α, hα, h, s, rfl, hs⟩ := (mem_HP hδO).1 hz
      obtain ⟨a, ha, b, hb, hbδ, rfl⟩ := h.meets'
          (D := fun a => ∃ b, b ∈ D ∧ b ∈ colP δ ∧ b ∩ colS α = a) (by prove_def) fun a ha => by
        obtain ⟨b, hb, h1⟩ := hD a (colP_mono (hδO.1 α hα) _ ha)
        obtain ⟨h2, -, h3⟩ := le_colR.1 h1
        exact ⟨_, le_colR.2 ⟨inter_colS_mem h2 α, ha,
          fun z hz => mem_inter.2 ⟨h3 z hz, colP_subset ha hz⟩⟩, b, hb, h2, rfl⟩
      obtain ⟨α', h1, -, h', s', h3, h4, h5⟩ := hc.exists_le_filter' hδ hω₁ hα h hs hbδ ha hα
      exact ⟨_, h5, e b, e.mem_iff.2 hb, by rw [psnd_opair]; exact (h3 _).2 ⟨b, h4, rfl⟩⟩
    obtain ⟨d, hd, rfl⟩ := e.mem_map.1 hx
    exact ⟨d, hd, z, hz, hxz⟩

variable {K} {H : Generic (levyCol δ)} {E : EndEmb H.Ext K.Ext}

/-- **The sequences of `U` are in `V[H]`.** Below each condition there is a condition `(α, h)` such
that the sequence belongs to `V[h]`. -/
theorem exists_eq_of_isFn [Countable V] (hc : e.Caught δ) (hω₁ : IsOmega1 (e δ))
    (hO : ∀ a : U, IsOrd a → ∃ b, a = e b) (hH : ∀ q, q ∈ H ↔ ∃ z, z ∈ K ∧ e q ∈ psnd z)
    (hE : ∀ x, E (H.chkEmb x) = K.chkEmb (e x)) {y : U} (hy : IsFn y omega)
    (hy' : ∀ n, n ∈ (omega : U) → ∃ v, app y n = e v) : ∃ y', E y' = K.chkEmb y := by
  have hδO := hδ.1.1.1
  -- the sequence is a subset of a set of `V`
  obtain ⟨β, hβ⟩ := hO _ (isOrd_rk (repl omega (app y)))
  have hβO : IsOrd β := e.isOrd_iff.1 (hβ ▸ isOrd_rk _)
  let W : V := prod omega (Vs β)
  have hyW : ∀ x, x ∈ y → ∃ w, w ∈ W ∧ x = e w := fun x hx => by
    obtain ⟨n, hn, rfl⟩ := hy.mem_iff.1 hx
    obtain ⟨m, hm, rfl⟩ := e.exists_omega hn
    obtain ⟨v, hv⟩ := hy' _ hn
    have h1 := rk_mem (mem_repl_of_mem (F := app y) hn)
    rw [hv, hβ, ← e.map_rk, e.mem_iff] at h1
    exact ⟨opair m v, opair_mem_prod.2 ⟨hm, (mem_Vs hβO).2 h1⟩, by rw [hv, e.map_opair]⟩
  -- a condition of `K` computes the sequence from its filter
  obtain ⟨z, hz, t, ht, h1⟩ :=
      K.meets' (D := fun z =>
        ∃ t, t ∈ e (power (prod W (colP δ))) ∧ ∀ x, x ∈ y ↔ ∃ p, p ∈ psnd z ∧ opair x p ∈ t)
        (by prove_def) fun z hz => by
    obtain ⟨α, hα, h, s, rfl, hs⟩ := (mem_HP hδO).1 hz
    obtain ⟨α', h1, -, h', s', h3, -, ⟨a, ha⟩, h5⟩ :=
      hc.exists_le_filter hδ hω₁ hα h hs (empty_mem_colP δ) (empty_mem_generic h) hα hy hy'
    have h31 : ∀ q, e q ∈ s' ↔ q ∈ h' :=
      fun q => (h3 _).trans ⟨fun ⟨q', h1, h2⟩ => e.eq_iff.1 h2 ▸ h1, fun h1 => ⟨q, h1, rfl⟩⟩
    have hv : Generic.evEmb e h31 (h'.val a) = y := by rw [ha]; exact Generic.evEmb_val e h31 a
    obtain ⟨Q, hQ, hQ'⟩ := h'.exists_decides_mem (h'.val a)
    have hQd : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => Q (f c) (g c) :=
      fun hf hg => DP.comp₂ hQ hf hg
    let τ : V := sep (prod W (colP δ)) fun w => Q (psnd w) (pfst w)
    have hτ : ∀ w q, opair w q ∈ τ ↔ (w ∈ W ∧ q ∈ colP δ) ∧ Q q w := fun w q => by
      rw [show opair w q ∈ τ ↔ _ from mem_sep, opair_mem_prod, pfst_opair, psnd_opair]
    have h6 : ∀ w, h'.chkEmb w ∈ h'.val a ↔ e w ∈ y := fun w => by
      rw [← (Generic.evEmb e h31).mem_iff, hv]
      exact Iff.of_eq (congrArg (· ∈ y) (Generic.evEmb_chk e h31 w))
    refine ⟨_, h5, e τ, e.mem_iff.2 (mem_power.2 fun w hw => ((mem_sep).1 hw).1), fun x => ?_⟩
    rw [psnd_opair]
    constructor
    · intro hx
      obtain ⟨w, hw, rfl⟩ := hyW x hx
      obtain ⟨q, hq, h7⟩ := (hQ' w).2 ((h6 w).2 hx)
      exact ⟨e q, (h31 q).2 hq, by
        rw [← e.map_opair, e.mem_iff]
        exact (hτ w q).2 ⟨⟨hw, colP_mono (hδO.1 _ h1) _ (h'.mem_P hq)⟩, h7⟩⟩
    · rintro ⟨q', hq', h7⟩
      obtain ⟨w, q, h8, rfl, rfl⟩ := e.opair_mem.1 h7
      exact (h6 w).1 ((hQ' w).1 ⟨q, (h31 q).1 hq', ((hτ w q).1 h8).2⟩)
  obtain ⟨τ, -, rfl⟩ := e.mem_map.1 ht
  obtain ⟨α, hα, h, s, rfl, hs⟩ := exists_of_mem_collapseFilters hz
  rw [psnd_opair] at h1
  refine ⟨sep (dom (H.chkEmb τ))
    (fun x => ∃ p, p ∈ H.gen ∧ p ∈ H.chkEmb (colP α) ∧ opair x p ∈ H.chkEmb τ),
    E.eq_of fun u => ?_⟩
  constructor
  · intro hu
    obtain ⟨x, hx, rfl⟩ := K.chkEmb.mem_map.1 hu
    obtain ⟨q', hq', h2⟩ := (h1 x).1 hx
    obtain ⟨w, q, h3, rfl, rfl⟩ := e.opair_mem.1 h2
    obtain ⟨q₁, hq₁, h4⟩ := (hs _).1 hq'
    obtain rfl := e.eq_iff.1 h4
    have h5 : opair (H.chkEmb w) (H.chkEmb q) ∈ H.chkEmb τ := by
      rw [← H.chkEmb.map_opair]; exact H.chkEmb.mem_iff.2 h3
    exact ⟨H.chkEmb w, (mem_sep).2 ⟨mem_dom.2 ⟨_, h5⟩, H.chkEmb q,
      H.chk_mem_gen.2 (mem_union_of_mem hH hz hs hq₁), H.chkEmb.mem_iff.2 (h.mem_P hq₁), h5⟩,
      (hE w).symm⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨-, p', hp', h2, h3⟩ := (mem_sep).1 hx
    obtain ⟨w, q, h4, rfl, rfl⟩ := H.chkEmb.opair_mem.1 h3
    rw [hE, K.chkEmb.mem_iff]
    exact (h1 _).2 ⟨e q, (hs _).2 ⟨q, h.mem_of_subset H (fun _ => mem_union_of_mem hH hz hs)
      (H.chkEmb.mem_iff.1 h2) (H.chk_mem_gen.1 hp'), rfl⟩, by
        rw [← e.map_opair]; exact e.mem_iff.2 h4⟩

/-- **The sequences of `V[H]` are in `U`.** The values of the sequence are decided by the conditions
of `H ∩ Col(ω, <γ)`, for a closure point `γ < δ` of a function of `V`, because `δ` is inaccessible.
This filter is contained in one of the filters in `K`. -/
theorem exists_eq_of_isFn_ext [Countable V] (hc : e.Caught δ) (hω₁ : IsOmega1 (e δ))
    (hH : ∀ q, q ∈ H ↔ ∃ z, z ∈ K ∧ e q ∈ psnd z) (hE : ∀ x, E (H.chkEmb x) = K.chkEmb (e x))
    {y : H.Ext} (hy : IsFn y omega) (hy' : ∀ n, n ∈ (omega : H.Ext) → ∃ v, app y n = H.chkEmb v) :
    ∃ y', E y = K.chkEmb y' := by
  have hδO := hδ.1.1.1
  obtain ⟨β, hβ⟩ := H.exists_eq_chk_of_isOrd (isOrd_rk (repl omega (app y)))
  have hβO : IsOrd β := H.chkEmb.isOrd_iff.1 (hβ ▸ isOrd_rk _)
  have hyβ : ∀ n, n ∈ (omega : H.Ext) → ∃ v, v ∈ Vs β ∧ app y n = H.chkEmb v := fun n hn => by
    obtain ⟨v, hv⟩ := hy' n hn
    have h1 := rk_mem (mem_repl_of_mem (F := app y) hn)
    rw [hv, ← hβ, ← H.chkEmb.map_rk, H.chkEmb.mem_iff] at h1
    exact ⟨v, (mem_Vs hβO).2 h1, hv⟩
  obtain ⟨Q, hQ, hQ1, hQ2⟩ := H.exists_decides y
  have hQd : ∀ {n : ℕ} {f g h : (Fin n → V) → V},
      DT f → DT g → DT h → DP fun c => Q (f c) (g c) (h c) :=
    fun hf hg hh => DP.comp₃ hQ hf hg hh
  obtain ⟨γ, hγ, hγQ⟩ := hδ.exists_closure_point (Q := fun q n => ∃ v, Q q n v) (by prove_def)
  have hγδ := hδO.1 γ hγ
  -- the conditions of `Col(ω, <γ)` decide the values
  have hdec : ∀ n, n ∈ (omega : V) → ∃ q, q ∈ H ∧ q ∈ colP γ ∧ ∃ v, Q q n v := fun n hn => by
    obtain ⟨q, hq, h1⟩ :=
        H.meets' (D := fun q =>
          q ∈ colP δ ∧ ((∃ v, Q (q ∩ colS γ) n v) ∨
            ¬ ∃ r, r ∈ colP δ ∧ q ∩ colS γ ⊆ r ∧ ∃ v, Q r n v)) (by prove_def) fun q hq => by
      by_cases h1 : ∃ r, r ∈ colP δ ∧ q ∩ colS γ ⊆ r ∧ ∃ v, Q r n v
      · obtain ⟨r, hr, h2, h3⟩ := hγQ _ (inter_colS_mem hq γ) n hn h1
        have h4 := union_mem_colP (hδO.mem hγ) hγδ hr (Subset.refl _) hq h2
        refine ⟨r ∪ q, le_colR.2 ⟨h4, hq, fun z hz => mem_union.2 (.inr hz)⟩, h4, .inl ?_⟩
        rwa [show (r ∪ q) ∩ colS γ = r from SetModel.ext fun z =>
          ⟨fun hz => (mem_union.1 (mem_inter.1 hz).1).elim (fun h => h) fun h5 =>
            h2 z (mem_inter.2 ⟨h5, (mem_inter.1 hz).2⟩),
            fun hz => mem_inter.2 ⟨mem_union.2 (.inl hz), colP_subset hr hz⟩⟩]
      · exact ⟨q, (levyCol δ).isPoset.refl hq, hq, .inr h1⟩
    have hqγ := inter_colS_mem h1.1 γ
    have h2 : q ∩ colS γ ∈ H :=
      H.up hq (le_colR.2 ⟨h1.1, colP_mono hγδ _ hqγ, fun z hz => (mem_inter.1 hz).1⟩)
    rcases h1.2 with h3 | h3
    · exact ⟨_, h2, hqγ, h3⟩
    · obtain ⟨v, -, h4⟩ := hyβ _ (H.chkEmb.mem_omega_iff.2 hn)
      obtain ⟨r, hr, h5⟩ := (hQ1 n v).2 h4
      obtain ⟨t, ht, h6, h7⟩ := H.dir hr h2
      exact (h3 ⟨t, H.mem_P ht, (le_colR.1 h7).2.2, v, hQ2 _ _ _ _ h5 h6⟩).elim
  -- a condition of `K` beyond `γ`
  obtain ⟨z, hz, h1⟩ := K.meets' (D := fun z => e γ ⊆ pfst z) (by prove_def) fun z hz => by
    obtain ⟨α, hα, h, s, rfl, hs⟩ := (mem_HP hδO).1 hz
    obtain ⟨α', h1, h2, h', s', h3, -, h5⟩ :=
      hc.exists_le_filter' hδ hω₁ hα h hs (empty_mem_colP δ) (empty_mem_generic h) hγ
    exact ⟨_, h5, by rw [pfst_opair]; exact e.subset_iff.2 ((hδO.mem h1).1 γ h2)⟩
  obtain ⟨α, hα, h, s, rfl, hs⟩ := exists_of_mem_collapseFilters hz
  rw [pfst_opair, e.subset_iff] at h1
  let T : V := sep (prod (colP γ) (prod omega (Vs β))) fun w =>
    Q (pfst w) (pfst (psnd w)) (psnd (psnd w))
  have hT : ∀ q n v, opair q (opair n v) ∈ T ↔ (q ∈ colP γ ∧ n ∈ (omega : V) ∧ v ∈ Vs β) ∧
      Q q n v := fun q n v => by
    rw [show opair q (opair n v) ∈ T ↔ _ from mem_sep, opair_mem_prod, opair_mem_prod]
    simp only [pfst_opair, psnd_opair]
  let y₁ : U := sep (e (prod omega (Vs β))) fun x => ∃ q, q ∈ s ∧ opair q x ∈ e T
  have hy₁ : ∀ n v, e (opair n v) ∈ y₁ ↔
      (n ∈ (omega : V) ∧ v ∈ Vs β) ∧ ∃ q, q ∈ h ∧ q ∈ colP γ ∧ Q q n v := fun n v => by
    rw [show e (opair n v) ∈ y₁ ↔ _ from mem_sep, e.mem_iff, opair_mem_prod]
    refine and_congr_right fun h2 => ⟨?_, ?_⟩
    · rintro ⟨x, hx, h3⟩
      obtain ⟨q, hq, rfl⟩ := (hs x).1 hx
      rw [← e.map_opair, e.mem_iff] at h3
      exact ⟨q, hq, ((hT _ _ _).1 h3).1.1, ((hT _ _ _).1 h3).2⟩
    · rintro ⟨q, hq, h3, h4⟩
      exact ⟨e q, (hs _).2 ⟨q, hq, rfl⟩, by
        rw [← e.map_opair, e.mem_iff]; exact (hT _ _ _).2 ⟨⟨h3, h2⟩, h4⟩⟩
  refine ⟨y₁, E.eq_of fun u => ⟨fun hu => ?_, ?_⟩⟩
  · obtain ⟨x, hx, rfl⟩ := K.chkEmb.mem_map.1 hu
    obtain ⟨w, hw, rfl⟩ := e.mem_map.1 (show x ∈ e (prod omega (Vs β)) from ((mem_sep).1 hx).1)
    obtain ⟨n, v, hn, hv, rfl⟩ := mem_prod.1 hw
    obtain ⟨-, q, hq, -, h3⟩ := (hy₁ n v).1 hx
    refine ⟨H.chkEmb (opair n v), ?_, (hE _).symm⟩
    rw [hy.mem_iff, H.chkEmb.map_opair]
    exact ⟨_, H.chkEmb.mem_omega_iff.2 hn, by
      rw [(hQ1 n v).1 ⟨q, mem_union_of_mem hH hz hs hq, h3⟩]⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨n', hn', rfl⟩ := hy.mem_iff.1 hx
    obtain ⟨n, hn, rfl⟩ := H.chkEmb.exists_omega hn'
    obtain ⟨v, hv, h2⟩ := hyβ _ hn'
    obtain ⟨q, hq, hqγ, v', h3⟩ := hdec n hn
    obtain rfl : v' = v := H.chkEmb.eq_iff.1 (((hQ1 n v').1 ⟨q, hq, h3⟩).symm.trans h2)
    rw [h2, ← H.chkEmb.map_opair, hE, K.chkEmb.mem_iff]
    exact (hy₁ n v').2 ⟨⟨hn, hv⟩, q, h.mem_of_subset H (fun _ => mem_union_of_mem hH hz hs)
      (colP_mono h1 _ hqγ) hq, hqγ, h3⟩

end Caught

end EndEmb

end SetModel
