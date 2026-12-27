module

public import Larson2012.ForcingApplications.Defs
public import SetModel.Forcing.GenericExtension

/-!
# Generic filters and dense embeddings

Let `e` be a dense embedding of `ℙ` in `ℚ`.

* `IsDenseEmb.push`: the upward closure of the image of a generic filter on `ℙ` is a generic filter
  on `ℚ`.
* `IsDenseEmb.pull`: the preimage of a generic filter on `ℚ` is a generic filter on `ℙ`.
* `IsDenseEmb.exists_ext_pull`, `IsDenseEmb.exists_ext_push`: the two filters give the same generic
  extension. So forcing equivalent partial orders give the same generic extensions
  (`ForcEquiv.exists_ext`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] {ℙ ℚ : ForcingNotion V} {e : V}

theorem generic_ext {G H : Generic ℙ} (h : ∀ p, p ∈ G ↔ p ∈ H) : G = H := by
  cases G; cases H
  congr
  exact Set.ext h

/-- Two elements of a generic filter are compatible. -/
theorem comp_of_mem {G : Generic ℙ} {p q : V} (hp : p ∈ G) (hq : q ∈ G) : Comp ℙ p q :=
  let ⟨r, _, h⟩ := G.dir hp hq; ⟨r, h⟩

/-- A generic filter contains a condition or one that is incompatible with it. -/
theorem mem_or_incomp (G : Generic ℙ) (p : V) : p ∈ G ∨ ∃ r, r ∈ G ∧ ¬ Comp ℙ r p := by
  obtain ⟨r, hr, h⟩ := G.meets' (D := fun r => Le ℙ.P ℙ.R r p ∨ ¬ Comp ℙ r p)
      (by unfold Comp; prove_def) fun q hq => by
    by_cases h : Comp ℙ q p
    · obtain ⟨r, h1, h2⟩ := h; exact ⟨r, h1, .inl h2⟩
    · exact ⟨q, ℙ.isPoset.refl hq, .inr h⟩
  exact h.imp (G.up hr) fun h => ⟨r, hr, h⟩

/-- A generic filter is not a proper subset of another one. -/
theorem generic_eq_of_subset {G H : Generic ℙ} (h : ∀ p, p ∈ G → p ∈ H) : G = H :=
  generic_ext fun p => ⟨h p, fun hp => (mem_or_incomp G p).resolve_right fun ⟨r, hr, h1⟩ =>
    h1 (comp_of_mem (h r hr) hp)⟩

namespace IsDenseEmb

variable (h : IsDenseEmb ℙ ℚ e)

/-- The upward closure of the image of a generic filter under a dense embedding. -/
def push (K : Generic ℙ) : Generic ℚ where
  carrier := {q | ∃ p, p ∈ K ∧ Le ℚ.P ℚ.R (app e p) q}
  mem_P := fun ⟨_, _, h1⟩ => h1.2.1
  up := fun ⟨p, hp, h1⟩ h2 => ⟨p, hp, ℚ.isPoset.trans h1 h2⟩
  dir := by
    rintro a b ⟨p, hp, h1⟩ ⟨q, hq, h2⟩
    obtain ⟨r, hr, h3, h4⟩ := K.dir hp hq
    exact ⟨app e r, ⟨r, hr, ℚ.isPoset.refl (h.func.app_mem h3.1)⟩,
      ℚ.isPoset.trans (h.mono r p h3) h1, ℚ.isPoset.trans (h.mono r q h4) h2⟩
  meets D hD := by
    obtain ⟨p, hp, d, hd, h1⟩ := K.meets' (D := fun p => ∃ d, d ∈ D ∧ Le ℚ.P ℚ.R (app e p) d)
        (by prove_def) fun p hp => by
      obtain ⟨d, hd, h1⟩ := hD _ (h.func.app_mem hp)
      obtain ⟨q, hq, h2⟩ := h.dense d h1.1
      obtain ⟨r, h3, h4⟩ := h.comp p q hp hq ⟨app e q, ℚ.isPoset.trans h2 h1, ℚ.isPoset.refl h2.1⟩
      exact ⟨r, h3, d, hd, ℚ.isPoset.trans (h.mono r q h4) h2⟩
    exact ⟨d, hd, p, hp, h1⟩

theorem mem_push {K : Generic ℙ} {q : V} :
    q ∈ h.push K ↔ ∃ p, p ∈ K ∧ Le ℚ.P ℚ.R (app e p) q := Iff.rfl

theorem app_mem_push {K : Generic ℙ} {p : V} (hp : p ∈ K) : app e p ∈ h.push K :=
  ⟨p, hp, ℚ.isPoset.refl (h.func.app_mem (K.mem_P hp))⟩

/-- The preimage of a generic filter under a dense embedding. -/
def pull (H : Generic ℚ) : Generic ℙ where
  carrier := {p | p ∈ ℙ.P ∧ app e p ∈ H}
  mem_P h1 := h1.1
  up := fun ⟨_, h1⟩ h2 => ⟨h2.2.1, H.up h1 (h.mono _ _ h2)⟩
  dir := by
    rintro p q ⟨hp, hp'⟩ ⟨hq, hq'⟩
    obtain ⟨x, hx, r, hr, rfl, h1⟩ := H.meets' (D := fun x => ∃ r, r ∈ ℙ.P ∧ x = app e r ∧
        ((Le ℙ.P ℙ.R r p ∧ Le ℙ.P ℙ.R r q) ∨ ¬ Comp ℚ x (app e p) ∨ ¬ Comp ℚ x (app e q)))
        (by unfold Comp; prove_def) fun y hy => by
      obtain ⟨t, ht, h1⟩ := h.dense y hy
      by_cases h2 : Comp ℚ (app e t) (app e p)
      · obtain ⟨t', h3, h4⟩ := h.comp t p ht hp h2
        by_cases h5 : Comp ℚ (app e t') (app e q)
        · obtain ⟨r, h6, h7⟩ := h.comp t' q h3.1 hq h5
          exact ⟨_, ℚ.isPoset.trans (h.mono _ _ (ℙ.isPoset.trans h6 h3)) h1, r, h6.1, rfl,
            .inl ⟨ℙ.isPoset.trans h6 h4, h7⟩⟩
        · exact ⟨_, ℚ.isPoset.trans (h.mono _ _ h3) h1, t', h3.1, rfl, .inr (.inr h5)⟩
      · exact ⟨_, h1, t, ht, rfl, .inr (.inl h2)⟩
    rcases h1 with h1 | h1 | h1
    · exact ⟨r, ⟨hr, hx⟩, h1⟩
    · exact (h1 (comp_of_mem hx hp')).elim
    · exact (h1 (comp_of_mem hx hq')).elim
  meets D hD := by
    obtain ⟨x, hx, d, hd, hdP, rfl⟩ := H.meets' (D := fun x => ∃ d, d ∈ D ∧ d ∈ ℙ.P ∧ x = app e d)
        (by prove_def) fun y hy => by
      obtain ⟨t, ht, h1⟩ := h.dense y hy
      obtain ⟨d, hd, h2⟩ := hD t ht
      exact ⟨_, ℚ.isPoset.trans (h.mono _ _ h2) h1, d, hd, h2.1, rfl⟩
    exact ⟨d, hd, hdP, hx⟩

theorem mem_pull {H : Generic ℚ} {p : V} : p ∈ h.pull H ↔ p ∈ ℙ.P ∧ app e p ∈ H := Iff.rfl

theorem push_pull (H : Generic ℚ) : h.push (h.pull H) = H :=
  generic_eq_of_subset fun _ hq => let ⟨_, hp, h1⟩ := h.mem_push.1 hq; H.up hp.2 h1

theorem pull_push (K : Generic ℙ) : h.pull (h.push K) = K :=
  (generic_eq_of_subset fun _ hp => h.mem_pull.2 ⟨K.mem_P hp, h.app_mem_push hp⟩).symm

/-- The generic extensions by a generic filter on `ℚ` and by its preimage are the same. -/
theorem exists_ext_pull (H : Generic ℚ) : ∃ E : EndEmb (h.pull H).Ext H.Ext,
    (∀ x, E ((h.pull H).chkEmb x) = H.chkEmb x) ∧ Function.Surjective E := by
  let g : H.Ext := H.sel (sep (prod ℙ.P ℚ.P) fun z => psnd z = app e (pfst z))
  have hg : ∀ p, H.chkEmb p ∈ g ↔ p ∈ h.pull H := fun p => by
    refine H.mem_sel.trans ⟨?_, fun h1 => ⟨p, app e p, ?_, h1.2, rfl⟩⟩
    · rintro ⟨x, q, h1, h2, h3⟩
      obtain rfl := H.chkEmb.eq_iff.1 h3
      obtain ⟨h4, h5⟩ := (mem_sep).1 h1
      rw [psnd_opair, pfst_opair] at h5
      exact ⟨(opair_mem_prod.1 h4).1, h5 ▸ h2⟩
    · exact (mem_sep).2 ⟨opair_mem_prod.2 ⟨h1.1, h.func.app_mem h1.1⟩, by simp⟩
  let E : EndEmb (h.pull H).Ext H.Ext := Generic.evEmb H.chkEmb hg
  have hE : ∀ x, E ((h.pull H).chkEmb x) = H.chkEmb x := Generic.evEmb_chk H.chkEmb hg
  refine ⟨E, hE, fun y => ?_⟩
  -- the filter `H` is in the range
  let k : (h.pull H).Ext :=
    (h.pull H).sel (sep (prod ℚ.P ℙ.P) fun z => Le ℚ.P ℚ.R (app e (psnd z)) (pfst z))
  have hk : E k = H.gen := E.eq_of fun u => by
    rw [H.mem_gen]
    constructor
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨p, hp, h1⟩ : q ∈ h.push (h.pull H) := by rw [h.push_pull]; exact hq
      exact ⟨_, (h.pull H).mem_sel.2 ⟨q, p, (mem_sep).2 ⟨opair_mem_prod.2 ⟨h1.2.1, hp.1⟩, by
        simpa using h1⟩, hp, rfl⟩, (hE q).symm⟩
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨q, p, h1, hp, rfl⟩ := (h.pull H).mem_sel.1 hw
      have h2 := ((mem_sep).1 h1).2
      rw [psnd_opair, pfst_opair] at h2
      exact ⟨q, H.up hp.2 h2, hE q⟩
  obtain ⟨a, rfl⟩ := H.val_surjective y
  exact ⟨ev k ((h.pull H).chkEmb a), by rw [E.map_ev, hk, hE, H.ev_gen]⟩

/-- The generic extensions by a generic filter on `ℙ` and by the upward closure of its image are the
same. -/
theorem exists_ext_push (K : Generic ℙ) : ∃ E : EndEmb K.Ext (h.push K).Ext,
    (∀ x, E (K.chkEmb x) = (h.push K).chkEmb x) ∧ Function.Surjective E := by
  have h1 := h.exists_ext_pull (h.push K)
  rwa [h.pull_push] at h1

end IsDenseEmb

theorem ForcEquiv.symm (h : ForcEquiv ℙ ℚ) : ForcEquiv ℚ ℙ :=
  let ⟨𝔹, e, f, he, hf⟩ := h; ⟨𝔹, f, e, hf, he⟩

/-- A partial order is forcing equivalent to one in which it has a dense embedding. -/
theorem IsDenseEmb.forcEquiv (h : IsDenseEmb ℙ ℚ e) : ForcEquiv ℙ ℚ := by
  have h1 : ∀ p, p ∈ ℚ.P → app (lam ℚ.P fun p => p) p = p := fun p hp => app_lam hp
  refine ⟨ℚ, e, lam ℚ.P fun p => p, h, (isFn_lam _).isFunc fun p hp => by rwa [h1 p hp],
    fun p q hpq => by rwa [h1 p hpq.1, h1 q hpq.2.1], fun p q hp hq hpq => by
      rwa [h1 p hp, h1 q hq] at hpq, fun q hq => ⟨q, hq, by rw [h1 q hq]; exact ℚ.isPoset.refl hq⟩⟩

/-- An end embedding that is surjective has an inverse. -/
theorem exists_inv_of_surjective {U W : Type*} [L.Structure U] [L.Structure W] (E : EndEmb U W)
    (h : Function.Surjective E) : ∃ F : EndEmb W U, (∀ x, F (E x) = x) ∧ ∀ y, E (F y) = y := by
  choose f hf using h
  exact ⟨⟨f, fun x y => by rw [← E.mem_iff, hf, hf], fun x y hxy => by rw [← hf x, ← hf y, hxy],
    fun x u hu => ⟨E u, (E.inj (hf _)).symm⟩⟩, fun x => E.inj (hf _), hf⟩

/-- **Forcing equivalent partial orders give the same generic extensions.** -/
theorem ForcEquiv.exists_ext (h : ForcEquiv ℙ ℚ) (G : Generic ℙ) :
    ∃ (H : Generic ℚ) (E : EndEmb G.Ext H.Ext), (∀ x, E (G.chkEmb x) = H.chkEmb x) ∧
      Function.Surjective E := by
  obtain ⟨𝔹, e, f, he, hf⟩ := h
  obtain ⟨E, hE, hE'⟩ := he.exists_ext_push G
  obtain ⟨F, hF, hF'⟩ := hf.exists_ext_pull (he.push G)
  obtain ⟨F', h1, h2⟩ := exists_inv_of_surjective F hF'
  exact ⟨hf.pull (he.push G), F'.comp E, fun x => by rw [EndEmb.comp_apply, hE, ← hF, h1],
    fun y => ⟨(hE' (F y)).choose, by rw [EndEmb.comp_apply, (hE' (F y)).choose_spec, h1]⟩⟩

end Larson2012
