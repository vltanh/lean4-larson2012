module

public import Larson2012.Basic.SetTheory.ForcingBelow
public import Larson2012.ChangModel.TowerExtension
public import SetModel.UniversallyBaire.CountableSystem
public import SetModel.UniversallyBaire.SmallExtensionMeasures

/-!
# Forcing that two extensions have the same countable sequences of ordinals

Let `δ` be inaccessible in `W`, and suppose that each `ω`-sequence of `U` of elements of `W` belongs
to an extension of `W` by a forcing of `V_δ`.

* `EndEmb.Caught.exists_factor`: such a sequence is the composition of an `ω`-sequence of ordinals
  below `δ` with a function of `W`.
* `SameSeq.of_caught`: two extensions of `W` with this property have the same `ω`-sequences of
  ordinals if they have the same `ω`-sequences of ordinals below `δ`.
* `Generic.exists_evEmb_iff`: the `ω`-sequences of ordinals below `δ` of an extension of `W` are the
  values of the names in one set, so that this is a statement about a filter and sets of `W`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

universe u

namespace SetModel

section Factor

variable {W U : Type u} [L.Structure W] [L.Structure U] [IsZFC W] [IsZFC U] {e : EndEmb W U} {δ : W}

/-- **Countable sequences factor through `δ`.** Let `s = ẏ_k`, for a name `ẏ` and a generic filter
`k` on `ℚ ∈ V_δ`. The value `s(n)` is determined by `n` and a condition of `k` that decides it, and
the pairs of a natural number and a condition can be coded by ordinals below `δ`. -/
theorem EndEmb.Caught.exists_factor (hc : e.Caught δ) (hδ : IsInacc δ) {s : U} (hs : IsFn s omega)
    (hv : ∀ n, n ∈ (omega : U) → ∃ v, app s n = e v) : ∃ (c : W) (t : U),
      IsFunc t omega (e δ) ∧ ∀ n, n ∈ (omega : U) → app s n = app (e c) (app t n) := by
  obtain ⟨ℚ, hℚ, k, g, hg, a, rfl⟩ := hc s hs hv
  have hg' : ∀ q, e q ∈ g ↔ q ∈ k := fun q =>
    (hg _).trans ⟨fun ⟨q', h1, h2⟩ => e.eq_iff.1 h2 ▸ h1, fun h1 => ⟨q, h1, rfl⟩⟩
  let E : EndEmb k.Ext U := k.evEmb e hg'
  have hE : ∀ x, E (k.chkEmb x) = e x := fun x => k.evEmb_chk e hg' x
  obtain ⟨Q, hQ, hQ1, -⟩ := k.exists_decides (k.val a)
  have hQd : ∀ {n : ℕ} {f g h : (Fin n → W) → W},
      DT f → DT g → DT h → DP fun c => Q (f c) (g c) (h c) :=
    fun hf hg hh => DP.comp₃ hQ hf hg hh
  have hpQ : prod omega ℚ.P ∈ Vs δ :=
    prod_mem_Vs hδ.1.1 (ord_mem_Vs hδ.1.1 hδ.2.1) hℚ
  obtain ⟨i, hi, hinj⟩ : prod omega ℚ.P ≼ᶜ δ :=
    (leC_of_subset fun z hz => (isTrans_Vs hδ.1.1.1 _ hpQ z hz)).trans hδ.Vs_leC
  obtain ⟨c, -, hc'⟩ := exists_fn (R := fun ξ v => ∀ n q, n ∈ (omega : W) → q ∈ ℚ.P →
      app i (opair n q) = ξ → (∃ v', Q q n v') → Q q n v) δ (fun ξ _ => by
    by_cases h1 : ∃ n q, n ∈ (omega : W) ∧ q ∈ ℚ.P ∧ app i (opair n q) = ξ ∧ ∃ v', Q q n v'
    · obtain ⟨n, q, hn, hq, h2, v, h3⟩ := h1
      refine ⟨v, fun n' q' hn' hq' h4 _ => ?_⟩
      obtain ⟨rfl, rfl⟩ := opair_inj.1 (hinj _ _ (opair_mem_prod.2 ⟨hn', hq'⟩)
        (opair_mem_prod.2 ⟨hn, hq⟩) (h4.trans h2.symm))
      exact h3
    · exact ⟨∅, fun n q hn hq h2 h3 => (h1 ⟨n, q, hn, hq, h2, h3⟩).elim⟩) (by prove_def)
  obtain ⟨t, ht, ht'⟩ := exists_fn_of_leC_ord (e.isOrd_iff.2 hδ.1.1.1) (.refl (e δ))
    (R := fun n ξ => app (ev g (e a)) n = app (e c) ξ) omega fun n hn => by
    obtain ⟨n, hn', rfl⟩ := e.exists_omega hn
    obtain ⟨v, h1⟩ := hv _ hn
    have h2 : app (k.val a) (k.chkEmb n) = k.chkEmb v := E.inj (by
      rw [E.map_app, hE, hE, ← h1]; rfl)
    obtain ⟨q, hq, h3⟩ := (hQ1 n v).2 h2
    have hnq := opair_mem_prod.2 ⟨hn', k.mem_P hq⟩
    refine ⟨e (app i (opair n q)), e.mem_iff.2 (hi.app_mem hnq), ?_⟩
    have h4 := (hQ1 n _).1
      ⟨q, hq, hc' _ (hi.app_mem hnq) n q hn' (k.mem_P hq) rfl ⟨v, h3⟩⟩
    rw [h1, ← e.map_app, k.chkEmb.eq_iff.1 (h2.symm.trans h4)]
  exact ⟨c, t, ht.isFunc fun n hn => (ht' n hn).1, fun n hn => (ht' n hn).2⟩

end Factor

/-- The `ω`-sequences of elements of `X` in the extension of `W` by the filter `k`, as elements of a
larger model `U`, are the values of the names in the set `P((ω × X) × ℚ)` of `W`. -/
theorem Generic.exists_evEmb_iff {W U : Type u} [L.Structure W] [L.Structure U] [IsZF W] [IsZF U]
    (e : EndEmb W U) {ℚ : ForcingNotion W} (k : Generic ℚ) {g : U}
    (hg : ∀ q, e q ∈ g ↔ q ∈ k) {X : W} {s : U} (hs : IsFunc s omega (e X)) :
    (∃ a, k.evEmb e hg a = s) ↔
      ∃ t, t ∈ e (power (prod (prod omega X) ℚ.P)) ∧ s = vlN g t := by
  have h1 : ∀ τ, k.evEmb e hg (k.sel τ) = vlN g (e τ) := fun τ => by
    rw [Generic.sel, evEmb_val, vlN_eq, e.map_selN]
  constructor
  · rintro ⟨a, rfl⟩
    have h2 : a ⊆ k.chkEmb (prod omega X) := by
      rw [← (k.evEmb e hg).subset_iff, k.chkEmb_apply, evEmb_chk, e.map_prod, e.map_omega]
      exact hs.1
    obtain ⟨τ, hτ, rfl⟩ := k.exists_sel_eq h2
    exact ⟨e τ, e.mem_iff.2 (mem_power.2 hτ), h1 τ⟩
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨τ, -, rfl⟩ := e.mem_map.1 ht
    exact ⟨_, h1 τ⟩

end SetModel

namespace Larson2012

open SetModel

/-- Two extensions of `W` in which the `ω`-sequences of elements of `W` are caught by forcing
notions of `V_δ` have the same `ω`-sequences of ordinals if they have the same `ω`-sequences of
ordinals below `δ`. -/
theorem SameSeq.of_caught {W A B C : Type u} [L.Structure W] [L.Structure A] [L.Structure B]
    [L.Structure C] [IsZFC W] [IsZFC A] [IsZFC B] [IsZF C] {e₁ : EndEmb W A} {e₂ : EndEmb W B}
    {E₁ : EndEmb A C} {E₂ : EndEmb B C} {δ : W} (hδ : IsInacc δ) (h₁ : e₁.Caught δ)
    (h₂ : e₂.Caught δ) (hE : ∀ x, E₁ (e₁ x) = E₂ (e₂ x))
    (hO : ∀ a : C, IsOrd a → ∃ b, a = E₁ (e₁ b))
    (h : ∀ s : C, IsFunc s omega (E₁ (e₁ δ)) → ((∃ a, E₁ a = s) ↔ ∃ b, E₂ b = s)) :
    SameSeq E₁ E₂ := by
  have key : ∀ {A B : Type u} [L.Structure A] [L.Structure B] [IsZFC A] [IsZFC B] {e₁ : EndEmb W A}
      {e₂ : EndEmb W B} {E₁ : EndEmb A C} {E₂ : EndEmb B C}, e₁.Caught δ →
      (∀ x, E₁ (e₁ x) = E₂ (e₂ x)) → (∀ a : C, IsOrd a → ∃ b, a = E₁ (e₁ b)) →
      (∀ s : C, IsFunc s omega (E₁ (e₁ δ)) → (∃ a, E₁ a = s) → ∃ b, E₂ b = s) →
      ∀ β s : A, IsOrd β → IsFunc s omega β → ∃ t, E₂ t = E₁ s := by
    intro A B _ _ _ _ e₁ e₂ E₁ E₂ h₁ hE hO h β s hβ hs
    obtain ⟨c, t, ht, h3⟩ := h₁.exists_factor hδ hs.isFn fun n hn =>
      let ⟨b, hb⟩ := hO _ (E₁.isOrd_iff.2 (hβ.mem (hs.app_mem hn))); ⟨b, E₁.inj hb⟩
    obtain ⟨t', ht'⟩ := h (E₁ t) (by rw [← E₁.map_omega]; exact E₁.isFunc_iff.2 ht) ⟨t, rfl⟩
    refine ⟨lam omega fun n => app (e₂ c) (app t' n), ?_⟩
    have h4 : IsFn (E₂ (lam omega fun n => app (e₂ c) (app t' n))) omega := by
      rw [← E₂.map_omega, E₂.isFn_iff]; exact isFn_lam _
    have h5 : IsFn (E₁ s) omega := by rw [← E₁.map_omega, E₁.isFn_iff]; exact hs.isFn
    refine h4.ext h5 fun n hn => ?_
    obtain ⟨n₁, hn₁, rfl⟩ := E₁.exists_omega hn
    obtain ⟨n₂, hn₂, h6⟩ := E₂.exists_omega hn
    rw [← E₁.map_app, h3 n₁ hn₁, E₁.map_app, E₁.map_app, hE, h6, ← E₂.map_app, app_lam hn₂,
      E₂.map_app, E₂.map_app, ht']
  exact ⟨fun a ha => let ⟨b, hb⟩ := hO a ha; ⟨_, hb.symm⟩,
    fun a ha => let ⟨b, hb⟩ := hO a ha; ⟨_, ((hE b).symm.trans hb.symm)⟩,
    key h₁ hE hO fun s hs => (h s hs).1,
    key h₂ (fun x => (hE x).symm) (fun a ha => let ⟨b, hb⟩ := hO a ha; ⟨b, hb.trans (hE b)⟩)
      fun s hs => (h s (by rwa [hE])).2⟩

/-- Two models with the same `ω`-sequences of ordinals in `C` have the same ones in each model that
end-extends `C` and has the same ordinals. -/
theorem SameSeq.map {A B C D : Type u} [L.Structure A] [L.Structure B] [L.Structure C]
    [L.Structure D] [IsZF A] [IsZF B] [IsZF C] [IsZF D] {E₁ : EndEmb A C} {E₂ : EndEmb B C}
    (h : SameSeq E₁ E₂) (I : EndEmb C D) {E₁' : EndEmb A D} {E₂' : EndEmb B D}
    (h₁ : ∀ x, I (E₁ x) = E₁' x) (h₂ : ∀ x, I (E₂ x) = E₂' x)
    (hO : ∀ a : D, IsOrd a → ∃ b, a = I b) : SameSeq E₁' E₂' where
  ord_left a ha := by
    obtain ⟨b, rfl⟩ := hO a ha
    obtain ⟨c, rfl⟩ := h.ord_left b (I.isOrd_iff.1 ha); exact ⟨c, (h₁ c).symm⟩
  ord_right a ha := by
    obtain ⟨b, rfl⟩ := hO a ha
    obtain ⟨c, rfl⟩ := h.ord_right b (I.isOrd_iff.1 ha); exact ⟨c, (h₂ c).symm⟩
  left β s hβ hs := let ⟨t, ht⟩ := h.left β s hβ hs; ⟨t, by rw [← h₂, ht, h₁]⟩
  right β s hβ hs := let ⟨t, ht⟩ := h.right β s hβ hs; ⟨t, by rw [← h₁, ht, h₂]⟩

section Force

variable {W U : Type u} [L.Structure W] [L.Structure U] [IsZFC W] [IsZFC U] [Countable W]
  [Countable U] {e : EndEmb W U} {δ : W}

/-- **A forcing that adds a filter on the Levy collapse with the same countable sequences.** If `U`
looks like an extension of `W` by `Col(ω, <δ)`, then some forcing notion of `U` adds a `W`-generic
filter `H ⊆ Col(ω, <δ)` such that `W[H]` and `U` have the same `ω`-sequences of ordinals. -/
theorem CollapseLike.exists_forcing (h : CollapseLike e δ) : ∃ ℚ : ForcingNotion U,
    ∀ K : Generic ℚ, ∃ (H : Generic (levyCol δ)) (i : EndEmb H.Ext K.Ext),
      (∀ x, i (H.chkEmb x) = K.chkEmb (e x)) ∧ SameSeq i K.chkEmb := by
  obtain ⟨ℍ, K₀, H₀, E₀, -, h1, h2⟩ := h.exists_sameSeq (empty_mem_colP δ)
  obtain ⟨γ, hγ⟩ := K₀.val_surjective (E₀ H₀.gen)
  let S : W := power (prod (prod omega δ) (colP δ))
  let v : Fin 7 → U := ![chk (e (levyCol δ).P), chk (e (levyCol δ).R),
    chk (e (power (levyCol δ).P)), chk (e δ), chk (funcs omega (e δ)), chk (e S), γ]
  have hg₀ : ∀ q, (K₀.chkEmb.comp e) q ∈ K₀.val γ ↔ q ∈ H₀ := fun q => by
    rw [hγ, EndEmb.comp_apply, ← h1, E₀.mem_iff]; exact H₀.chk_mem_gen
  have hF : ∀ (K : Generic ℍ) (s : K.Ext), IsFunc s omega (K.chkEmb (e δ)) →
      (s ∈ K.chkEmb (funcs omega (e δ)) ↔ ∃ b, K.chkEmb b = s) := fun K s hs => by
    rw [K.chkEmb.mem_map]
    refine ⟨fun ⟨b, _, hb⟩ => ⟨b, hb.symm⟩, fun ⟨b, hb⟩ => ⟨b, mem_funcs.2 ?_, hb.symm⟩⟩
    rwa [← K.chkEmb.isFunc_iff, K.chkEmb.map_omega, hb]
  have hE₀ : ∀ x, E₀ x = H₀.evEmb (K₀.chkEmb.comp e) hg₀ x := fun x => by
    obtain ⟨a, rfl⟩ := H₀.val_surjective x
    rw [Generic.evEmb_val, ← H₀.ev_gen, E₀.map_ev, ← hγ, h1]; rfl
  have h3 : GenIn (K₀.chkEmb (e (levyCol δ).P)) (K₀.chkEmb (e (levyCol δ).R))
      (K₀.chkEmb (e (power (levyCol δ).P))) (K₀.val γ) :=
    ((K₀.chkEmb.comp e).genIn_iff (ℚ := levyCol δ)).2 ⟨H₀, fun x => by
      rw [hγ, E₀.mem_map]
      exact ⟨fun ⟨y, hy, h4⟩ => by
        obtain ⟨q, hq, rfl⟩ := H₀.mem_gen.1 hy
        exact ⟨q, hq, h4.trans (h1 q)⟩, fun ⟨q, hq, h4⟩ =>
          ⟨_, H₀.chk_mem_gen.2 hq, h4.trans (h1 q).symm⟩⟩⟩
  have h4 : ∀ s, IsFunc s omega (K₀.chkEmb (e δ)) → (s ∈ K₀.chkEmb (funcs omega (e δ)) ↔
      ∃ t, t ∈ K₀.chkEmb (e S) ∧ s = vlN (K₀.val γ) t) := fun s hs => by
    rw [hF K₀ s hs]
    refine Iff.trans ?_ (H₀.exists_evEmb_iff (K₀.chkEmb.comp e) hg₀ hs)
    simp only [← hE₀]
    constructor
    · rintro ⟨b, rfl⟩
      exact h2.right (e δ) b (e.isOrd_iff.2 h.inacc.1.1.1)
        (by rwa [← K₀.chkEmb.isFunc_iff, K₀.chkEmb.map_omega])
    · rintro ⟨a, rfl⟩
      exact h2.left (H₀.chkEmb δ) a (H₀.chkEmb.isOrd_iff.2 h.inacc.1.1.1)
        (by rwa [← E₀.isFunc_iff, E₀.map_omega, h1])
  obtain ⟨p, hp, h3⟩ := UP.exists_forced (Q := fun _ c => GenIn (c 0) (c 1) (c 2) (c 6) ∧
      ∀ s, IsFunc s omega (c 3) → (s ∈ c 4 ↔ ∃ t, t ∈ c 5 ∧ s = vlN (c 6) t))
    (UP.and (UP.genIn.subst (t := ![_, _, _, _]) fun i => by
      fin_cases i <;> [exact .var 0; exact .var 1; exact .var 2; exact .var 6]) (by prove_up))
    K₀ v ⟨h3, h4⟩
  obtain ⟨ℚ, hℚ⟩ := ForcingNotion.exists_below (K₀.mem_P hp)
  refine ⟨ℚ, fun K => ?_⟩
  obtain ⟨K', hpK', I, hI⟩ := hℚ K
  obtain ⟨h4, h5⟩ := h3 K' hpK'
  obtain ⟨H, hH⟩ := ((K'.chkEmb.comp e).genIn_iff (ℚ := levyCol δ)).1 h4
  have hg : ∀ q, (K'.chkEmb.comp e) q ∈ K'.val γ ↔ q ∈ H := fun q => (hH _).trans
    ⟨fun ⟨q', h6, h7⟩ => (K'.chkEmb.comp e).inj h7 ▸ h6, fun h6 => ⟨q, h6, rfl⟩⟩
  let E := H.evEmb (K'.chkEmb.comp e) hg
  have hE : ∀ x, E (H.chkEmb x) = K'.chkEmb (e x) := H.evEmb_chk _ hg
  have h6 : SameSeq E K'.chkEmb := .of_caught h.inacc (H.caught_levyCol h.inacc) h.caught hE
    (fun a ha => by
      obtain ⟨b, rfl⟩ := K'.exists_eq_chk_of_isOrd ha
      obtain ⟨c, rfl⟩ := h.ord b (K'.chkEmb.isOrd_iff.1 ha)
      exact ⟨c, (hE c).symm⟩) fun s hs => by
      rw [hE] at hs
      exact (H.exists_evEmb_iff _ hg hs).trans ((h5 s hs).symm.trans (hF K' s hs))
  exact ⟨H, I.comp E, fun x => by rw [EndEmb.comp_apply, hE, hI],
    h6.map I (fun _ => rfl) hI fun a ha => by
      obtain ⟨b, rfl⟩ := K.exists_eq_chk_of_isOrd ha; exact ⟨_, (hI b).symm⟩⟩

end Force

section TwoFilters

variable {V : Type u} [L.Structure V] [IsZFC V] [Countable V] {δ : V}

/-- **Two filters with the same countable sequences.** Let `N` be an extension of `V` by some
forcing notion that contains generic filters `G₁` and `G₂` on `ℙ₁` and `ℙ₂`, such that `V[G₁]` and
`V[G₂]` have the same `ω`-sequences of ordinals. Then for some forcing notion of `V` all extensions
contain such filters. The hypotheses `h₁` and `h₂` hold for every filter, so that it suffices to
force that the filters have the same `ω`-sequences of ordinals below `δ`. -/
theorem exists_forcing_sameSeq {ℙ₁ ℙ₂ 𝕊 : ForcingNotion V} (hδ : IsInacc δ)
    (h₁ : ∀ G : Generic ℙ₁, G.chkEmb.Caught δ) (h₂ : ∀ G : Generic ℙ₂, G.chkEmb.Caught δ)
    (N : Generic 𝕊) (G₁ : Generic ℙ₁) (G₂ : Generic ℙ₂) (E₁ : EndEmb G₁.Ext N.Ext)
    (E₂ : EndEmb G₂.Ext N.Ext) (hE₁ : ∀ x, E₁ (G₁.chkEmb x) = N.chkEmb x)
    (hE₂ : ∀ x, E₂ (G₂.chkEmb x) = N.chkEmb x) (hS : SameSeq E₁ E₂) :
    ∃ ℙ : ForcingNotion V, ∀ H : Generic ℙ, ∃ (G₁ : Generic ℙ₁) (G₂ : Generic ℙ₂)
      (E₁ : EndEmb G₁.Ext H.Ext) (E₂ : EndEmb G₂.Ext H.Ext),
      (∀ x, E₁ (G₁.chkEmb x) = H.chkEmb x) ∧ (∀ x, E₂ (G₂.chkEmb x) = H.chkEmb x) ∧
        SameSeq E₁ E₂ := by
  have hδO := hδ.1.1.1
  -- a filter of `N` as the value of a name, and the evaluation of names by it
  have key : ∀ {ℙ : ForcingNotion V} (G : Generic ℙ) (E : EndEmb G.Ext N.Ext),
      (∀ x, E (G.chkEmb x) = N.chkEmb x) → ∃ γ, GenIn (N.chkEmb ℙ.P) (N.chkEmb ℙ.R)
        (N.chkEmb (power ℙ.P)) (N.val γ) ∧ ∀ s, IsFunc s omega (N.chkEmb δ) →
          ((∃ a, E a = s) ↔ ∃ t, t ∈ N.chkEmb (power (prod (prod omega δ) ℙ.P)) ∧
            s = vlN (N.val γ) t) := fun {ℙ} G E hE => by
    obtain ⟨γ, hγ⟩ := N.val_surjective (E G.gen)
    have hg : ∀ q, N.chkEmb q ∈ N.val γ ↔ q ∈ G := fun q => by
      rw [hγ, ← hE, E.mem_iff]; exact G.chk_mem_gen
    have hE' : ∀ x, E x = G.evEmb N.chkEmb hg x := fun x => by
      obtain ⟨a, rfl⟩ := G.val_surjective x
      rw [Generic.evEmb_val, ← G.ev_gen, E.map_ev, ← hγ, hE]
    refine ⟨γ, N.chkEmb.genIn_iff.2 ⟨G, fun x => ?_⟩, fun s hs => ?_⟩
    · rw [hγ, E.mem_map]
      exact ⟨fun ⟨y, hy, h4⟩ => by
        obtain ⟨q, hq, rfl⟩ := G.mem_gen.1 hy
        exact ⟨q, hq, h4.trans (hE q)⟩, fun ⟨q, hq, h4⟩ =>
          ⟨_, G.chk_mem_gen.2 hq, h4.trans (hE q).symm⟩⟩
    · rw [← G.exists_evEmb_iff N.chkEmb hg hs]; simp only [← hE']
  obtain ⟨γ₁, h3, h4⟩ := key G₁ E₁ hE₁
  obtain ⟨γ₂, h5, h6⟩ := key G₂ E₂ hE₂
  have h7 : ∀ s, IsFunc s omega (N.chkEmb δ) → ((∃ a, E₁ a = s) ↔ ∃ b, E₂ b = s) :=
    fun s hs => by
      constructor
      · rintro ⟨a, rfl⟩
        exact hS.left (G₁.chkEmb δ) a (G₁.chkEmb.isOrd_iff.2 hδO)
          (by rwa [← E₁.isFunc_iff, E₁.map_omega, hE₁])
      · rintro ⟨a, rfl⟩
        exact hS.right (G₂.chkEmb δ) a (G₂.chkEmb.isOrd_iff.2 hδO)
          (by rwa [← E₂.isFunc_iff, E₂.map_omega, hE₂])
  let v : Fin 11 → V := ![chk ℙ₁.P, chk ℙ₁.R, chk (power ℙ₁.P),
    chk (power (prod (prod omega δ) ℙ₁.P)), γ₁, chk ℙ₂.P, chk ℙ₂.R, chk (power ℙ₂.P),
    chk (power (prod (prod omega δ) ℙ₂.P)), γ₂, chk δ]
  obtain ⟨p, hp, h8⟩ := UP.exists_forced (Q := fun _ c => GenIn (c 0) (c 1) (c 2) (c 4) ∧
      GenIn (c 5) (c 6) (c 7) (c 9) ∧ ∀ s, IsFunc s omega (c 10) →
        ((∃ t, t ∈ c 3 ∧ s = vlN (c 4) t) ↔ ∃ t, t ∈ c 8 ∧ s = vlN (c 9) t))
    (UP.and (UP.genIn.subst (t := ![_, _, _, _]) fun i => by
      fin_cases i <;> [exact .var 0; exact .var 1; exact .var 2; exact .var 4])
      (UP.and (UP.genIn.subst (t := ![_, _, _, _]) fun i => by
        fin_cases i <;> [exact .var 5; exact .var 6; exact .var 7; exact .var 9]) (by prove_up)))
    N v ⟨h3, h5, fun s hs => (h4 s hs).symm.trans ((h7 s hs).trans (h6 s hs))⟩
  obtain ⟨ℙ, hℙ⟩ := ForcingNotion.exists_below (N.mem_P hp)
  refine ⟨ℙ, fun H => ?_⟩
  obtain ⟨N', hpN', I, hI⟩ := hℙ H
  obtain ⟨h9, h10, h11⟩ := h8 N' hpN'
  have key' : ∀ {ℙ : ForcingNotion V} {γ : V}, GenIn (N'.chkEmb ℙ.P) (N'.chkEmb ℙ.R)
      (N'.chkEmb (power ℙ.P)) (N'.val γ) → ∃ G : Generic ℙ, ∀ q, N'.chkEmb q ∈ N'.val γ ↔ q ∈ G :=
    fun hγ => by
      obtain ⟨G, hG⟩ := N'.chkEmb.genIn_iff.1 hγ
      exact ⟨G, fun q => (hG _).trans
        ⟨fun ⟨q', h6, h7⟩ => N'.chkEmb.inj h7 ▸ h6, fun h6 => ⟨q, h6, rfl⟩⟩⟩
  obtain ⟨G₁, hg₁⟩ := key' h9
  obtain ⟨G₂, hg₂⟩ := key' h10
  have hF₁ : ∀ x, G₁.evEmb N'.chkEmb hg₁ (G₁.chkEmb x) = N'.chkEmb x := G₁.evEmb_chk _ hg₁
  have hF₂ : ∀ x, G₂.evEmb N'.chkEmb hg₂ (G₂.chkEmb x) = N'.chkEmb x := G₂.evEmb_chk _ hg₂
  have h12 := SameSeq.of_caught hδ (h₁ G₁) (h₂ G₂) (fun x => (hF₁ x).trans (hF₂ x).symm)
    (fun a ha => let ⟨b, hb⟩ := N'.exists_eq_chk_of_isOrd ha; ⟨b, hb.symm.trans (hF₁ b).symm⟩)
    fun s hs => by
      rw [hF₁] at hs
      exact (G₁.exists_evEmb_iff _ hg₁ hs).trans ((h11 s hs).trans
        (G₂.exists_evEmb_iff _ hg₂ hs).symm)
  exact ⟨G₁, G₂, I.comp (G₁.evEmb N'.chkEmb hg₁), I.comp (G₂.evEmb N'.chkEmb hg₂),
    fun x => by rw [EndEmb.comp_apply, hF₁, hI], fun x => by rw [EndEmb.comp_apply, hF₂, hI],
    h12.map I (fun _ => rfl) (fun _ => rfl) fun a ha => by
      obtain ⟨b, rfl⟩ := H.exists_eq_chk_of_isOrd ha; exact ⟨_, (hI b).symm⟩⟩

end TwoFilters

end Larson2012
