module

public import Larson2012.ForcingApplications.QuotientNames

/-!
# Generic filters with a given projection

Let `σ` be a `ℚ`-name for a `V`-generic filter on `ℙ`, and let `H` be a `V`-generic filter on `ℙ`
with a condition `p₁ ∈ H` such that every `p ≤ p₁` is forced by some condition of `ℚ` to be in
`σ`. Then a forcing extension of `V[H]` contains a `V`-generic filter `G` on `ℚ` with `σ_G = H`
(`NamesGen.exists_lift`). The forcing notion of `V[H]` is the set of the conditions of `ℚ` that have
a reduction in `H`, as in `Generic.exists_quotient`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel SetModel.QuotientForcing

namespace Larson2012

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] [Countable V] {ℙ ℚ : ForcingNotion V} {σ : V}

omit [Countable V] in
theorem red_mono {q p p' : V} (h : Red ℚ ℙ σ q p) (hp : Le ℙ.P ℙ.R p' p) : Red ℚ ℙ σ q p' :=
  ⟨hp.1, fun r hr => h.2 r (ℙ.isPoset.trans hr hp)⟩

omit [Countable V] in
theorem red_up {q q' p : V} (h : Red ℚ ℙ σ q p) (hq : Le ℚ.P ℚ.R q q') : Red ℚ ℙ σ q' p :=
  ⟨h.1, fun r hr => let ⟨q₁, h1, h2⟩ := h.2 r hr; ⟨q₁, ℚ.isPoset.trans h1 hq, h2⟩⟩

omit [Countable V] in
theorem in_up (hσ : NamesGen ℚ ℙ σ) {q p p' : V} (h : In ℚ σ q p) (hp : Le ℙ.P ℙ.R p p') :
    In ℚ σ q p' :=
  ⟨h.1, fun G hG => hσ.mem_gen.1 ((hσ.gen G).up (hσ.mem_gen.2 (h.2 G hG)) hp)⟩

/-- If `q` forces `p` to be in the filter, then `q` has a reduction below `p`. -/
theorem exists_red_below (hσ : NamesGen ℚ ℙ σ) {q p : V} (h : In ℚ σ q p) :
    ∃ p', Le ℙ.P ℙ.R p' p ∧ Red ℚ ℙ σ q p' := by
  obtain ⟨G, hG⟩ := exists_generic ℚ h.1
  obtain ⟨r, hr, h1⟩ := exists_red (G := G) (h := hσ.gen G) (fun p => hσ.mem_gen.symm) hG
  obtain ⟨p', -, h2, h3⟩ := (hσ.gen G).dir (hσ.mem_gen.2 (h.2 G hG)) hr
  exact ⟨p', h2, red_mono h1 h3⟩

/-- **A generic filter with a given projection.** If every condition below `p₁ ∈ H` is forced by
some condition of `ℚ` to be in the filter with the name `σ`, then some forcing extension of `V[H]`
contains a `V`-generic filter `G` on `ℚ` with `σ_G = H`. -/
theorem NamesGen.exists_lift (hσ : NamesGen ℚ ℙ σ) (H : Generic ℙ) {p₁ : V} (hp₁ : p₁ ∈ H)
    (hc : ∀ p, Le ℙ.P ℙ.R p p₁ → ∃ q, In ℚ σ q p) :
    ∃ G : Generic ℚ, hσ.gen G = H ∧ ∃ (𝕋 : ForcingNotion H.Ext) (K : Generic 𝕋) (g : K.Ext),
      ∀ z, z ∈ g ↔ ∃ q, q ∈ G ∧ z = K.chkEmb (H.chkEmb q) := by
  let B : V := sep (prod ℚ.P ℙ.P) fun z => Red ℚ ℙ σ (pfst z) (psnd z)
  have hB : ∀ q p, opair q p ∈ B ↔ q ∈ ℚ.P ∧ Red ℚ ℙ σ q p := fun q p => by
    rw [mem_sep, opair_mem_prod]; simp only [pfst_opair, psnd_opair]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.1⟩, h.2⟩⟩
  let T : H.Ext := sep (H.chkEmb ℚ.P) fun x => ∃ p, p ∈ H.gen ∧ opair x p ∈ H.chkEmb B
  have hT' : ∀ x, x ∈ T → ∃ q, x = H.chkEmb q := fun x hx => by
    obtain ⟨q, -, h⟩ := H.chkEmb.mem_map.1 ((mem_sep).1 hx).1; exact ⟨q, h⟩
  have hT : ∀ q, H.chkEmb q ∈ T ↔ q ∈ ℚ.P ∧ ∃ p, p ∈ H ∧ Red ℚ ℙ σ q p := fun q => by
    rw [mem_sep, H.chkEmb.mem_iff]
    refine and_congr_right fun hq => ⟨fun ⟨x, hx, h⟩ => ?_, fun ⟨p, hp, h⟩ =>
      ⟨H.chkEmb p, H.chk_mem_gen.2 hp, ?_⟩⟩
    · obtain ⟨p, hp, rfl⟩ := H.mem_gen.1 hx
      change opair (H.chkEmb q) (H.chkEmb p) ∈ _ at h
      rw [← H.chkEmb.map_opair, H.chkEmb.mem_iff] at h
      exact ⟨p, hp, ((hB q p).1 h).2⟩
    · rw [← H.chkEmb.map_opair, H.chkEmb.mem_iff]
      exact (hB q p).2 ⟨hq, h⟩
  have hle : ∀ q q', Le T (H.chkEmb ℚ.R) (H.chkEmb q) (H.chkEmb q') ↔
      H.chkEmb q ∈ T ∧ H.chkEmb q' ∈ T ∧ Le ℚ.P ℚ.R q q' := fun q q' =>
    ⟨fun h => ⟨h.1, h.2.1, ((hT q).1 h.1).1, ((hT q').1 h.2.1).1, by
      have h1 := h.2.2; rwa [← H.chkEmb.map_opair, H.chkEmb.mem_iff] at h1⟩,
      fun h => ⟨h.1, h.2.1, by rw [← H.chkEmb.map_opair, H.chkEmb.mem_iff]; exact h.2.2.2.2⟩⟩
  -- a class of conditions that is dense in `V` below the elements of `T` is dense in `T`
  have hd : ∀ {D : V → Prop}, (DP fun c : Fin 1 → V => D (c 0)) →
      (∀ q p, p ∈ H → Red ℚ ℙ σ q p → ∃ r, r ∈ H ∧ ∀ p', Le ℙ.P ℙ.R p' r →
        ∃ q', Le ℚ.P ℚ.R q' q ∧ In ℚ σ q' p' ∧ D q') →
      ∀ x, x ∈ T → ∃ q', D q' ∧ Le T (H.chkEmb ℚ.R) (H.chkEmb q') x := by
    intro D hD h x hx
    obtain ⟨q, rfl⟩ := hT' x hx
    obtain ⟨-, p, hp, h1⟩ := (hT q).1 hx
    obtain ⟨r, hr, h2⟩ := h q p hp h1
    have hD' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DP fun c => D (f c) :=
      fun hf => DP.comp₁ hD hf
    obtain ⟨p', hp', -, q', h3, h4, h5⟩ := H.meets_below
        (D := fun p' => ∃ q', Le ℚ.P ℚ.R q' q ∧ Red ℚ ℙ σ q' p' ∧ D q')
        (by prove_def) hr fun p' hp' => by
      obtain ⟨q', h3, h4, h5⟩ := h2 p' hp'
      obtain ⟨p'', h6, h7⟩ := exists_red_below hσ h4
      exact ⟨p'', h6, q', h3, h7, h5⟩
    exact ⟨q', h5, (hle _ _).2 ⟨(hT q').2 ⟨h3.1, p', hp', h4⟩, hx, h3⟩⟩
  have hpo : IsPoset T (H.chkEmb ℚ.R) := by
    refine ⟨?_, fun x hx => ?_, fun x y z h1 h2 => ?_⟩
    · obtain ⟨p, hp, -, q, hq⟩ := H.meets_below (D := fun p => ∃ q, q ∈ ℚ.P ∧ Red ℚ ℙ σ q p)
          (by prove_def) hp₁ fun p hp => by
        obtain ⟨q, hq⟩ := hc p hp
        obtain ⟨p', h1, h2⟩ := exists_red_below hσ hq
        exact ⟨p', h1, q, hq.1, h2⟩
      exact ⟨_, (hT q).2 ⟨hq.1, p, hp, hq.2⟩⟩
    · obtain ⟨q, rfl⟩ := hT' x hx
      exact (hle q q).2 ⟨hx, hx, ℚ.isPoset.refl ((hT q).1 hx).1⟩
    · obtain ⟨q, rfl⟩ := hT' x h1.1
      obtain ⟨r, rfl⟩ := hT' y h1.2.1
      obtain ⟨s, rfl⟩ := hT' z h2.2.1
      exact (hle q s).2 ⟨h1.1, h2.2.1, ℚ.isPoset.trans ((hle q r).1 h1).2.2 ((hle r s).1 h2).2.2⟩
  let 𝕋 : ForcingNotion H.Ext := ⟨T, H.chkEmb ℚ.R, hpo⟩
  obtain ⟨x, hx⟩ := hpo.1
  obtain ⟨K, -⟩ := exists_generic 𝕋 hx
  -- the filter `K` meets the sets of `V` that are dense in `V` below the elements of `T`
  have hK : ∀ {D : V → Prop}, (DP fun c : Fin 1 → V => D (c 0)) →
      (∀ q p, p ∈ H → Red ℚ ℙ σ q p → ∃ r, r ∈ H ∧ ∀ p', Le ℙ.P ℙ.R p' r →
        ∃ q', Le ℚ.P ℚ.R q' q ∧ In ℚ σ q' p' ∧ D q') → ∃ q, D q ∧ H.chkEmb q ∈ K := by
    intro D hD h
    obtain ⟨d, hd1, hd2⟩ := K.meets (H.chkEmb (sep ℚ.P D)) fun x hx => by
      obtain ⟨q', h1, h2⟩ := hd hD h x hx
      exact ⟨_, H.chkEmb.mem_iff.2 ((mem_sep hD).2 ⟨((hT q').1 h2.1).1, h1⟩), h2⟩
    obtain ⟨q, hq, rfl⟩ := H.chkEmb.mem_map.1 hd1
    exact ⟨q, ((mem_sep hD).1 hq).2, hd2⟩
  let G : Generic ℚ :=
    { carrier := {q | H.chkEmb q ∈ K}
      mem_P := fun h => ((hT _).1 (K.mem_P h)).1
      up := fun {q q'} h h1 => by
        obtain ⟨-, p, hp, h2⟩ := (hT q).1 (K.mem_P h)
        exact K.up h ((hle q q').2 ⟨K.mem_P h, (hT q').2 ⟨h1.2.1, p, hp, red_up h2 h1⟩, h1⟩)
      dir := fun {q q'} h h1 => by
        obtain ⟨x, hx, h2, h3⟩ := K.dir h h1
        obtain ⟨r, rfl⟩ := hT' x (K.mem_P hx)
        exact ⟨r, hx, ((hle r q).1 h2).2.2, ((hle r q').1 h3).2.2⟩
      meets := fun D hD => hK (D := fun q => q ∈ D) (by prove_def) fun q p hp h =>
        ⟨p, hp, fun p' hp' => by
          obtain ⟨q', h1, h2⟩ := h.2 p' hp'
          obtain ⟨d, hd, h3⟩ := hD q' h2.1
          exact ⟨d, ℚ.isPoset.trans h3 h1, h2.mono h3, hd⟩⟩ }
  refine ⟨G, (generic_eq_of_subset fun p hp => ?_).symm, 𝕋, K, K.gen, fun z => ?_⟩
  · obtain ⟨q, hq, h1⟩ := hK (D := fun q => In ℚ σ q p) (by prove_def) fun q p₂ hp₂ h => by
      obtain ⟨r, hr, h1, h2⟩ := H.dir hp hp₂
      refine ⟨r, hr, fun p' hp' => ?_⟩
      obtain ⟨q', h3, h4⟩ := h.2 p' (ℙ.isPoset.trans hp' h2)
      exact ⟨q', h3, h4, in_up hσ h4 (ℙ.isPoset.trans hp' h1)⟩
    exact hσ.mem_gen.2 (hq.2 G h1)
  · refine K.mem_gen.trans ⟨fun ⟨x, hx, h⟩ => ?_, fun ⟨q, hq, h⟩ => ⟨_, hq, h⟩⟩
    obtain ⟨q, rfl⟩ := hT' x (K.mem_P hx)
    exact ⟨q, hx, h⟩

end Larson2012
