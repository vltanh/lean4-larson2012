module

public import Larson2012.Wellfoundedness.CollapseMap
public import SetModel.StationaryTower.GenericUltrapower
public import SetModel.Forcing.BoxExtension

/-!
# The collapsed generic ultrapower in an arbitrary generic extension

`G` is a generic filter on a tower `towF o α h`, and `W`, with the embedding `i : V → W`, is a
model that is isomorphic over `V` to the constructed extension `G.Ext`. A map `π` with the property
`IsUltMap G.carrier i π` is the collapse of `Ult(V, G)` onto a transitive class of `W`, as a
function of the representatives, and `ultM G.carrier π` is this class.

* `IsUltMap.eq_of_isFnOn`: the property determines the values of `π` at the functions with domain
  in the filter.
* `IsCollOf.isUltMap`: a collapse of the constructed ultrapower gives a map with the property.
* `IsCollOf.exists_ultM_equiv`: the constructed ultrapower is isomorphic to `ultM G.carrier π`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

universe u

namespace SetModel

section Unique

variable {V W : Type u} [L.Structure V] [L.Structure W] [IsZF V] [IsZF W] {J : Set V} {i : V → W}
  {π π' : V → W}

/-- An element of the class of a function with values in the transitive set `N` is the class of a
function with values in `N`. -/
private theorem IsUltMap.exists_fnS (hπ : IsUltMap J i π) {P N f f₁ : V} (hJ : ∀ a, a ∈ J → a ∈ P)
    (hN : IsTrans N) (h0 : ∃ x, x ∈ N) (hf : f ∈ fnS P N) (hfJ : IsFnOn J f) (h₁ : IsFnOn J f₁)
    (h : π f₁ ∈ π f) : ∃ f₂, f₂ ∈ fnS P N ∧ IsFnOn J f₂ ∧ π f₂ = π f₁ := by
  obtain ⟨c, hc, h1, h2, h3⟩ := (hπ.mem_iff _ _ h₁ hfJ).1 h
  let k : V := lam (dom f₁) fun x => sUnion (upair (app f₁ x) (app f₁ x) ∩ N)
  have hk : IsFn k (dom f₁) := isFn_lam _
  have hkd : dom k = dom f₁ := hk.dom_eq
  have hd : dom f₁ ∈ J := by obtain ⟨a, ha, h4⟩ := h₁; rwa [h4.dom_eq]
  have hkJ : IsFnOn J k := ⟨_, hd, hk⟩
  refine ⟨k, mem_fnS.2 ⟨hkd ▸ hJ _ hd, hkd ▸ hk, fun x hx => ?_⟩, hkJ,
    (hπ.eq_iff _ _ hkJ h₁).2 ⟨c, hc, hkd ▸ h1, h1, fun x hx => ?_⟩⟩
  · rw [hkd] at hx
    rw [show app k x = _ from app_lam hx]
    by_cases h7 : app f₁ x ∈ N
    · rwa [sUnion_upair_inter h7]
    · rw [sUnion_upair_inter_of_notMem h7]; exact hN.empty_mem h0
  · rw [hkd]
    exact (app_lam (h1.2 x hx)).trans
      (sUnion_upair_inter (hN _ ((mem_fnS.1 hf).2.2 _ (h2.2 x hx)) _ (h3 x hx)))

/-- The collapse of a generic ultrapower is determined by its defining property, at the functions
with domain in the filter `J`. Here `J` is a subset of a set of `V`, and it belongs to `W`. -/
theorem IsUltMap.eq_of_isFnOn (E : EndEmb V W) (hE : ∀ x, E x = i x) {P : V}
    (hJ : ∀ a, a ∈ J → a ∈ P) (hg : ∃ g : W, ∀ w, w ∈ g ↔ ∃ p, p ∈ J ∧ w = i p)
    (hπ : IsUltMap J i π) (hπ' : IsUltMap J i π') {f : V} (hf : IsFnOn J f) : π' f = π f := by
  obtain ⟨l, hl, hfl, -⟩ := exists_add_omega (isOrd_rk f)
  replace hfl := (mem_Vs hl.1).2 hfl
  have hN : IsTrans (Vs l) := isTrans_Vs hl.1
  have h0 : ∃ x : V, x ∈ Vs l := ⟨_, one_mem_Vs hl⟩
  obtain ⟨G, hG⟩ := hg
  obtain ⟨g, h1⟩ := hπ.amenable (fnS P (Vs l))
  obtain ⟨g', h2⟩ := hπ'.amenable (fnS P (Vs l))
  have hd : ∀ {f : V}, IsFnOn J f → dom f ∈ J := fun ⟨a, ha, h4⟩ => by rwa [h4.dom_eq]
  have hdG : ∀ f : V, dom (E f) ∈ G ↔ dom f ∈ J := fun f => by
    rw [← E.map_dom, hG]
    exact ⟨fun ⟨p, hp, h3⟩ => E.inj (h3.trans (hE p).symm) ▸ hp, fun h3 => ⟨_, h3, hE _⟩⟩
  have hon : ∀ {f : V}, f ∈ fnS P (Vs l) → dom (E f) ∈ G → IsFnOn J f := fun h3 h4 =>
    ⟨_, (hdG _).1 h4, (mem_fnS.1 h3).2.1⟩
  have key : ∀ v : W, ∀ a, a ∈ E (fnS P (Vs l)) → dom a ∈ G → opair a v ∈ g → opair a v ∈ g' := by
    refine mem_induction (by prove_def) fun v ih a ha' had hav => ?_
    obtain ⟨a, ha, rfl⟩ := E.mem_map.1 ha'
    have haJ := hon ha had
    rw [hE] at hav ⊢
    rw [h1 a haJ ha] at hav
    subst hav
    refine (h2 a haJ ha _).2 (SetModel.ext fun z => ⟨fun hz => ?_, fun hz => ?_⟩)
    · obtain ⟨b, hb, rfl⟩ := hπ.trans a haJ z hz
      obtain ⟨b', hb', hb'J, h3⟩ := hπ.exists_fnS hJ hN h0 ha haJ hb hz
      rw [← h3] at hz ⊢
      have h4 := ih _ hz (E b') (E.mem_iff.2 hb') ((hdG _).2 (hd hb'J))
        (by rw [hE]; exact (h1 b' hb'J hb' _).2 rfl)
      rw [hE] at h4
      rw [(h2 b' hb'J hb' _).1 h4]
      exact (hπ'.mem_iff _ _ hb'J haJ).2 ((hπ.mem_iff _ _ hb'J haJ).1 hz)
    · obtain ⟨b, hb, rfl⟩ := hπ'.trans a haJ z hz
      obtain ⟨b', hb', hb'J, h3⟩ := hπ'.exists_fnS hJ hN h0 ha haJ hb hz
      rw [← h3] at hz ⊢
      have h5 := (hπ.mem_iff _ _ hb'J haJ).2 ((hπ'.mem_iff _ _ hb'J haJ).1 hz)
      have h4 := ih _ h5 (E b') (E.mem_iff.2 hb') ((hdG _).2 (hd hb'J))
        (by rw [hE]; exact (h1 b' hb'J hb' _).2 rfl)
      rw [hE] at h4
      rwa [← (h2 b' hb'J hb' _).1 h4]
  have hfS : f ∈ fnS P (Vs l) := mem_fnS.2 ⟨hJ _ (hd hf), by
    obtain ⟨a, -, h4⟩ := hf; rwa [h4.dom_eq], fun _ _ => app_mem_Vs hl hfl⟩
  have h3 := key (π f) (E f) (E.mem_iff.2 hfS) ((hdG _).2 (hd hf))
    (by rw [hE]; exact (h1 f hf hfS _).2 rfl)
  rw [hE] at h3
  exact ((h2 f hf hfS _).1 h3).symm

end Unique

end SetModel

namespace Larson2012

variable {V : Type u} [L.Structure V] [IsZFC V] {o : Option V} {α : V} {h : Suits o α}
  {G : Generic (towF o α h)} {ρ : (uf G).Ult → G.Ext} {W : Type u} [L.Structure W] [IsZFC W]
  {i π : V → W}

theorem isFnOn_iff {f : V} : IsFnOn G.carrier f ↔ dom f ∈ G ∧ IsFn f (dom f) :=
  ⟨fun ⟨a, ha, h1⟩ => by rw [h1.dom_eq]; exact ⟨ha, h1⟩, fun h1 => ⟨_, h1⟩⟩

/-- The map given by a collapse of the constructed ultrapower. -/
theorem IsCollOf.isUltMap (hρ : IsCollOf G ρ) (e : G.Ext ≃[L] W) (he : ∀ x, e (G.chkEmb x) = i x)
    (hπ : ∀ f, IsFnOn G.carrier f → π f = e (ρ (cl G f))) : IsUltMap G.carrier i π where
  mem_iff f g hf hg := by
    obtain ⟨h1, h2⟩ := isFnOn_iff.1 hf
    obtain ⟨h3, h4⟩ := isFnOn_iff.1 hg
    rw [hπ f hf, hπ g hg, mem_equiv, hρ.mem_iff, cl_mem_iff h1 h3 h2 h4]
    rfl
  eq_iff f g hf hg := by
    obtain ⟨h1, h2⟩ := isFnOn_iff.1 hf
    obtain ⟨h3, h4⟩ := isFnOn_iff.1 hg
    rw [hπ f hf, hπ g hg, e.injective.eq_iff, hρ.injective.eq_iff, cl_eq_iff h1 h3 h2 h4]
    rfl
  trans f hf z hz := by
    obtain ⟨z, rfl⟩ := e.surjective z
    rw [hπ f hf, mem_equiv] at hz
    obtain ⟨y, rfl⟩ := hρ.trans _ _ hz
    obtain ⟨a, g, ha, hg, rfl⟩ := exists_cl y
    exact ⟨g, ⟨a, ha, hg⟩, (hπ g ⟨a, ha, hg⟩).symm⟩
  amenable S := by
    obtain ⟨g, hg⟩ := hρ.amenable S
    refine ⟨e g, fun f hf hfS y => ?_⟩
    obtain ⟨y, rfl⟩ := e.surjective y
    have h1 : opair (i f) (e y) = e (opair (G.chkEmb f) y) := by
      rw [← he]; exact (equiv_opair e _ _).symm
    rw [h1, mem_equiv, hπ f hf, e.injective.eq_iff]
    exact hg f hfS hf y

omit [IsZFC W] in
/-- The constructed ultrapower is isomorphic to its collapse. -/
theorem IsCollOf.exists_ultM_equiv (hρ : IsCollOf G ρ) (e : G.Ext ≃[L] W)
    (hπ : ∀ f, IsFnOn G.carrier f → π f = e (ρ (cl G f))) :
    ∃ t : (uf G).Ult ≃[L] ultM G.carrier π, ∀ x, (t x : W) = e (ρ x) := by
  have h1 : ∀ x, ∃ f, IsFnOn G.carrier f ∧ e (ρ x) = π f := fun x => by
    obtain ⟨a, f, ha, hf, rfl⟩ := exists_cl x
    exact ⟨f, ⟨a, ha, hf⟩, (hπ f ⟨a, ha, hf⟩).symm⟩
  refine ⟨equivOfMem (Equiv.ofBijective (fun x => ⟨e (ρ x), h1 x⟩)
    ⟨fun x y h => hρ.injective (e.injective (congrArg Subtype.val h)),
      fun ⟨w, f, hf, hw⟩ => ⟨cl G f, Subtype.ext ((hπ f hf).symm.trans hw.symm)⟩⟩)
    fun x y => ?_, fun x => rfl⟩
  rw [← SetModel.coe_mem_coe]; exact (mem_equiv e).trans (hρ.mem_iff x y)

omit [IsZFC W] in
/-- The generic embedding, as an elementary embedding of `V` in the collapse of the ultrapower. -/
theorem exists_elementary_ultM (t : (uf G).Ult ≃[L] ultM G.carrier π) (e : G.Ext ≃[L] W)
    (ht : ∀ x, (t x : W) = e (ρ x)) (hπ : ∀ f, IsFnOn G.carrier f → π f = e (ρ (cl G f))) :
    ∃ j : V ↪ₑ[L] ultM G.carrier π, (∀ x, j x = t ((uf G).j x)) ∧
      ∀ x, IsJ G.carrier π x (j x) := by
  refine ⟨t.toElementaryEmbedding.comp (elemOf (uf G).j fun _ φ v => (uf G).realize_j φ v),
    fun x => rfl, fun x => ?_⟩
  obtain ⟨a, ha⟩ := G.exists_mem
  refine ⟨a, ha, (ht _).trans ?_⟩
  rw [hπ _ ⟨a, ha, isFn_lam a⟩, cl_const ha]
  rfl

end Larson2012
