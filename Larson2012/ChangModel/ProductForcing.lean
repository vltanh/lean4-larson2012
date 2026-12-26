module

public import Larson2012.ForcingApplications.DenseEmbeddings
public import SetModel.Forcing.Absorption

/-!
# Product forcing

* `exists_generic_prod`: if `H` is a generic filter on `ℙ`, and `K` is `V[H]`-generic for a partial
  order `ℚ` of `V`, then `V[H][K]` is the extension of `V` by a generic filter on `ℙ × ℚ`.
* `exists_small_copy`: a partial order of size less than `δ` is forcing equivalent to one in `V_δ`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] {ℙ ℚ : ForcingNotion V}

theorem le_prodF {p q p' q' : V} : Le (prodF ℙ ℚ).P (prodF ℙ ℚ).R (opair p q) (opair p' q') ↔
    Le ℙ.P ℙ.R p p' ∧ Le ℚ.P ℚ.R q q' := by
  have h := le_sep_iff (V := V) (P := prod ℙ.P ℚ.P) (p := opair p q) (q := opair p' q')
    (Q := fun p q => Le ℙ.P ℙ.R (pfst p) (pfst q) ∧ Le ℚ.P ℚ.R (psnd p) (psnd q)) (by prove_def)
  refine h.trans ?_
  rw [opair_mem_prod, opair_mem_prod, pfst_opair, psnd_opair, pfst_opair, psnd_opair]
  exact ⟨fun h1 => h1.2.2, fun h1 => ⟨⟨h1.1.1, h1.2.1⟩, ⟨h1.1.2.1, h1.2.2.1⟩, h1⟩⟩

/-- The product lemma, with the generic filter of the product: it is `H × K`. -/
theorem exists_generic_prod_gen (H : Generic ℙ) {𝕊 : ForcingNotion H.Ext}
    (hP : 𝕊.P = H.chkEmb ℚ.P) (hR : 𝕊.R = H.chkEmb ℚ.R) (K : Generic 𝕊) :
    ∃ (G : Generic (prodF ℙ ℚ)) (E : EndEmb G.Ext K.Ext),
      (∀ x, E (G.chkEmb x) = K.chkEmb (H.chkEmb x)) ∧ Function.Surjective E ∧
        E G.gen = prod (K.chkEmb H.gen) K.gen := by
  have hle : ∀ {p q}, Le 𝕊.P 𝕊.R (H.chkEmb p) (H.chkEmb q) ↔ Le ℚ.P ℚ.R p q := fun {p q} => by
    rw [hP, hR]; exact H.chkEmb.le_iff
  have hK : ∀ {q}, q ∈ K → ∃ q', q' ∈ ℚ.P ∧ q = H.chkEmb q' := fun hq =>
    H.chkEmb.mem_map.1 (hP ▸ K.mem_P hq)
  let G : Generic (prodF ℙ ℚ) :=
    { carrier := {z | ∃ p q, p ∈ H ∧ H.chkEmb q ∈ K ∧ z = opair p q}
      mem_P := by
        rintro _ ⟨p, q, hp, hq, rfl⟩
        exact opair_mem_prod.2 ⟨H.mem_P hp, H.chkEmb.mem_iff.1 (hP ▸ K.mem_P hq)⟩
      up := by
        rintro _ z ⟨p, q, hp, hq, rfl⟩ hz
        obtain ⟨p', q', -, -, rfl⟩ := mem_prod.1 hz.2.1
        obtain ⟨h1, h2⟩ := le_prodF.1 hz
        exact ⟨p', q', H.up hp h1, K.up hq (hle.2 h2), rfl⟩
      dir := by
        rintro _ _ ⟨p, q, hp, hq, rfl⟩ ⟨p', q', hp', hq', rfl⟩
        obtain ⟨r, hr, h1, h2⟩ := H.dir hp hp'
        obtain ⟨s, hs, h3, h4⟩ := K.dir hq hq'
        obtain ⟨s, -, rfl⟩ := hK hs
        exact ⟨opair r s, ⟨r, s, hr, hs, rfl⟩, le_prodF.2 ⟨h1, hle.1 h3⟩,
          le_prodF.2 ⟨h2, hle.1 h4⟩⟩
      meets := fun D hD => by
        obtain ⟨q, hq, p, hp, h1⟩ := K.meets' (D := fun q => ∃ p, p ∈ H.gen ∧
            opair p q ∈ H.chkEmb D) (by prove_def) fun q hq => by
          obtain ⟨q, hq', rfl⟩ := H.chkEmb.mem_map.1 (hP ▸ hq)
          obtain ⟨p, hp, r, hr, h2⟩ := H.meets' (D := fun p => ∃ r, Le ℚ.P ℚ.R r q ∧ opair p r ∈ D)
              (by prove_def) fun p hp => by
            obtain ⟨d, hd, h2⟩ := hD (opair p q) (opair_mem_prod.2 ⟨hp, hq'⟩)
            obtain ⟨p', q', -, -, rfl⟩ := mem_prod.1 h2.1
            obtain ⟨h3, h4⟩ := le_prodF.1 h2
            exact ⟨p', h3, q', h4, hd⟩
          exact ⟨H.chkEmb r, hle.2 hr, H.chkEmb p, H.chk_mem_gen.2 hp, by
            rw [← H.chkEmb.map_opair]; exact H.chkEmb.mem_iff.2 h2⟩
        obtain ⟨p, hp', rfl⟩ := H.mem_gen.1 hp
        obtain ⟨q, -, rfl⟩ := hK hq
        change opair (H.chkEmb p) _ ∈ _ at h1
        rw [← H.chkEmb.map_opair, H.chkEmb.mem_iff] at h1
        exact ⟨_, h1, p, q, hp', hq, rfl⟩ }
  have hG : ∀ {p q}, opair p q ∈ G ↔ p ∈ H ∧ H.chkEmb q ∈ K := fun {p q} =>
    ⟨fun ⟨p', q', hp, hq, h1⟩ => by obtain ⟨rfl, rfl⟩ := opair_inj.1 h1; exact ⟨hp, hq⟩,
      fun ⟨hp, hq⟩ => ⟨p, q, hp, hq, rfl⟩⟩
  let e : EndEmb V K.Ext := K.chkEmb.comp H.chkEmb
  -- the filter `H × K` as an element of `V[H][K]`
  let g : K.Ext := prod (K.chkEmb H.gen) K.gen
  have hg : ∀ z, e z ∈ g ↔ z ∈ G := fun z => by
    constructor
    · intro hz
      obtain ⟨x, y, hx, hy, h1⟩ := mem_prod.1 hz
      obtain ⟨x, hx', rfl⟩ := K.chkEmb.mem_map.1 hx
      obtain ⟨p, hp, rfl⟩ := H.mem_gen.1 hx'
      obtain ⟨y, hy', rfl⟩ := K.mem_gen.1 hy
      obtain ⟨q, -, rfl⟩ := hK hy'
      exact ⟨p, q, hp, hy', e.inj (h1.trans (e.map_opair p q).symm)⟩
    · rintro ⟨p, q, hp, hq, rfl⟩
      rw [e.map_opair]
      exact opair_mem_prod.2 ⟨K.chkEmb.mem_iff.2 (H.chk_mem_gen.2 hp), K.chk_mem_gen.2 hq⟩
  let E := G.evEmb e hg
  have hE : ∀ x, E (G.chkEmb x) = e x := G.evEmb_chk e hg
  have hEg : E G.gen = g := SetModel.ext fun z => by
    rw [E.mem_map]
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨p, hp, rfl⟩ := G.mem_gen.1 hy
      exact (hE p).symm ▸ (hg p).2 hp
    · intro hz
      obtain ⟨x, y, hx, hy, rfl⟩ := mem_prod.1 hz
      obtain ⟨x, hx', rfl⟩ := K.chkEmb.mem_map.1 hx
      obtain ⟨p, hp, rfl⟩ := H.mem_gen.1 hx'
      obtain ⟨y, hy', rfl⟩ := K.mem_gen.1 hy
      obtain ⟨q, -, rfl⟩ := hK hy'
      exact ⟨_, G.chk_mem_gen.2 (hG.2 ⟨hp, hy'⟩), (e.map_opair p q).symm.trans (hE _).symm⟩
  obtain ⟨p₀, hp₀⟩ := H.exists_mem
  obtain ⟨q₀, hq₀⟩ := K.exists_mem
  have h1 : E (dom G.gen) = K.chkEmb H.gen := by
    rw [E.map_dom, hEg]
    exact SetModel.ext fun z => mem_dom.trans ⟨fun ⟨y, hy⟩ => (opair_mem_prod.1 hy).1,
      fun hz => ⟨_, opair_mem_prod.2 ⟨hz, K.chk_mem_gen.2 hq₀⟩⟩⟩
  have h2 : E (ran G.gen) = K.gen := by
    rw [E.map_ran, hEg]
    exact SetModel.ext fun z => mem_ran.trans ⟨fun ⟨y, hy⟩ => (opair_mem_prod.1 hy).2,
      fun hz => ⟨_, opair_mem_prod.2 ⟨K.chkEmb.mem_iff.2 (H.chk_mem_gen.2 hp₀), hz⟩⟩⟩
  refine ⟨G, E, hE, fun z => ?_, hEg⟩
  obtain ⟨a, rfl⟩ := K.val_surjective z
  obtain ⟨b, rfl⟩ := H.val_surjective a
  refine ⟨ev (ran G.gen) (ev (dom G.gen) (G.chkEmb b)), ?_⟩
  rw [E.map_ev, E.map_ev, hE, h1, h2, ← K.ev_gen, ← H.ev_gen, K.chkEmb.map_ev]
  rfl

/-- **The product lemma.** If `H` is generic on `ℙ`, and `K` is a `V[H]`-generic filter on a partial
order `ℚ` of `V`, then `H × K` is a generic filter on `ℙ × ℚ`, and `V[H × K] = V[H][K]`. -/
theorem exists_generic_prod (H : Generic ℙ) {𝕊 : ForcingNotion H.Ext} (hP : 𝕊.P = H.chkEmb ℚ.P)
    (hR : 𝕊.R = H.chkEmb ℚ.R) (K : Generic 𝕊) : ∃ (G : Generic (prodF ℙ ℚ))
      (E : EndEmb G.Ext K.Ext), (∀ x, E (G.chkEmb x) = K.chkEmb (H.chkEmb x)) ∧
        Function.Surjective E :=
  let ⟨G, E, h1, h2, _⟩ := exists_generic_prod_gen H hP hR K; ⟨G, E, h1, h2⟩

/-- **Small copies.** A partial order of size less than `δ` is forcing equivalent to one whose
conditions are ordinals below some `β < δ`. -/
theorem exists_small_copy {δ : V} (hδ : IsLim δ) (hP : SizeLt ℙ.P δ) : ∃ ℚ : ForcingNotion V,
    ForcEquiv ℙ ℚ ∧ ℚ.P ∈ Vs δ ∧ ℚ.R ∈ Vs δ := by
  obtain ⟨β, hβ, i, hi, hinj⟩ := hP
  have hP := ℙ.isPoset
  let P' : V := repl ℙ.P (app i)
  let R' : V := sep (prod P' P') fun w => ∃ p, ∃ q, Le ℙ.P ℙ.R p q ∧ app i p = pfst w ∧
    app i q = psnd w
  have hP' : ∀ {x}, x ∈ P' ↔ ∃ p, p ∈ ℙ.P ∧ x = app i p := fun {x} => mem_repl
  have hR' : ∀ {p q}, p ∈ ℙ.P → q ∈ ℙ.P → (Le P' R' (app i p) (app i q) ↔ Le ℙ.P ℙ.R p q) :=
    fun {p q} hp hq => by
      refine (le_sep_iff (Q := fun x y => ∃ p, ∃ q, Le ℙ.P ℙ.R p q ∧ app i p = x ∧ app i q = y)
        (by prove_def)).trans ⟨fun ⟨_, _, p', q', h1, h2, h3⟩ => ?_, fun h1 =>
          ⟨hP'.2 ⟨p, hp, rfl⟩, hP'.2 ⟨q, hq, rfl⟩, p, q, h1, rfl, rfl⟩⟩
      rwa [← hinj _ _ h1.1 hp h2, ← hinj _ _ h1.2.1 hq h3]
  have hle : ∀ {x y}, Le P' R' x y → ∃ p q, Le ℙ.P ℙ.R p q ∧ x = app i p ∧ y = app i q :=
    fun {x y} h => by
      obtain ⟨p, hp, rfl⟩ := hP'.1 h.1
      obtain ⟨q, hq, rfl⟩ := hP'.1 h.2.1
      exact ⟨p, q, (hR' hp hq).1 h, rfl, rfl⟩
  let ℚ : ForcingNotion V := ⟨P', R', let ⟨p, hp⟩ := hP.1; ⟨_, hP'.2 ⟨p, hp, rfl⟩⟩,
    fun x hx => by obtain ⟨p, hp, rfl⟩ := hP'.1 hx; exact (hR' hp hp).2 (hP.refl hp),
    fun x y z h1 h2 => by
      obtain ⟨p, q, h3, rfl, rfl⟩ := hle h1
      obtain ⟨r, hr, rfl⟩ := hP'.1 h2.2.1
      exact (hR' h3.1 hr).2 (hP.trans h3 ((hR' h3.2.1 hr).1 h2))⟩
  have hPV : P' ∈ Vs δ := isTrans_mem_Vs hδ (fun x hx => by
    obtain ⟨p, hp, rfl⟩ := hP'.1 hx; exact hi.app_mem hp) (ord_mem_Vs hδ hβ)
  have hRV : R' ⊆ prod P' P' := fun z hz => ((mem_sep).1 hz).1
  refine ⟨ℚ, IsDenseEmb.forcEquiv (e := i) ⟨hi.isFn.isFunc fun p hp => hP'.2 ⟨p, hp, rfl⟩,
    fun p q h => (hR' h.1 h.2.1).2 h, fun p q hp hq ⟨x, h1, h2⟩ => ?_, fun x hx => ?_⟩, hPV,
    isTrans_mem_Vs hδ hRV (prod_mem_Vs hδ hPV hPV)⟩
  · obtain ⟨r, hr, rfl⟩ := hP'.1 h1.1
    exact ⟨r, (hR' hr hp).1 h1, (hR' hr hq).1 h2⟩
  · obtain ⟨p, hp, rfl⟩ := hP'.1 hx
    exact ⟨p, hp, (hR' hp hp).2 (hP.refl hp)⟩

end Larson2012
