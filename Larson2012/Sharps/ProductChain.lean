module

public import Larson2012.ChangModel.ProductForcing
public import Larson2012.Sharps.BaseChange

/-!
# Chains of filters that start with a given small extension

Let `l` be a limit of Woodin cardinals and `G` a generic filter for a poset in `V_l`. Let `h` be a
`V[G]`-generic filter for `Col(ω, <l)`, seen in a larger model in which `l` is countable. By the
product lemma, the products of `G` and the restrictions of `h` form a chain of filters over `V`
(`isChain_prod_gen`). So `V[G]` is contained in an extension of `V` by a filter of a chain for `l`
(`exists_isChain_of_generic`). By `exists_symReals_over`, the reals of a chain are the reals of a
symmetric extension of every small extension that is contained in an extension by one of its
filters.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

section Values

variable {V U : Type u} [L.Structure V] [L.Structure U] [IsZF V] [IsZF U] {e : EndEmb V U}

/-- The sets of `V[G]`, seen in a larger model, are the values of the names of `V` at `G`. -/
theorem inExt_emb_gen {ℙ : ForcingNotion V} {G : Generic ℙ} {E : EndEmb G.Ext U}
    (hE : ∀ a, E (G.chkEmb a) = e a) {y : U} : InExt e (E G.gen) y ↔ ∃ b, y = E b := by
  have h : ∀ a, E (G.val a) = ev (E G.gen) (e a) := fun a => by rw [← G.ev_gen, E.map_ev, hE]
  constructor
  · rintro ⟨a, rfl⟩; exact ⟨G.val a, (h a).symm⟩
  · rintro ⟨b, rfl⟩
    obtain ⟨a, rfl⟩ := G.val_surjective b
    exact ⟨a, h a⟩

end Values

variable {V U : Type u} [L.Structure V] [L.Structure U] [IsZFC V] [IsZFC U] [Countable V] {l : V}

omit [IsZFC U] [L.Structure U] [Countable V] in
theorem prodF_mem_Vs {ℙ ℚ : ForcingNotion V} (hl : IsLim l) (hP : ℙ.P ∈ Vs l) (hQ : ℚ.P ∈ Vs l) :
    (prodF ℙ ℚ).P ∈ Vs l ∧ (prodF ℙ ℚ).R ∈ Vs l := by
  have h1 := prod_mem_Vs hl hP hQ
  refine ⟨h1, isTrans_mem_Vs hl (fun z hz => ?_) (prod_mem_Vs hl h1 h1)⟩
  change z ∈ sep _ (fun w => Le ℙ.P ℙ.R (pfst (pfst w)) (pfst (psnd w)) ∧
    Le ℚ.P ℚ.R (psnd (pfst w)) (psnd (psnd w))) at hz
  rw [mem_sep] at hz
  exact hz.1

omit [IsZFC U] [L.Structure U] [Countable V] in
/-- The filter `G = H × K` of the product lemma, as a set of the extension `V[H][K]`. -/
theorem map_gen_prodF {ℙ ℚ : ForcingNotion V} {H : Generic ℙ} {𝕊 : ForcingNotion H.Ext}
    (hP : 𝕊.P = H.chkEmb ℚ.P) {K : Generic 𝕊} {G : Generic (prodF ℙ ℚ)} {E : EndEmb G.Ext K.Ext}
    (hG : ∀ p q, opair p q ∈ G ↔ p ∈ H ∧ H.chkEmb q ∈ K)
    (hE : ∀ x, E (G.chkEmb x) = K.chkEmb (H.chkEmb x)) :
    E G.gen = prod (K.chkEmb H.gen) K.gen := SetModel.ext fun z => by
  constructor
  · intro hz
    obtain ⟨w, hw, rfl⟩ := E.mem_map.1 hz
    obtain ⟨r, hr, rfl⟩ := G.mem_gen.1 hw
    obtain ⟨p, q, -, -, rfl⟩ := mem_prod.1 (G.mem_P hr)
    obtain ⟨hp, hq⟩ := (hG p q).1 hr
    change E (G.chkEmb (opair p q)) ∈ _
    rw [hE, H.chkEmb.map_opair, K.chkEmb.map_opair]
    exact opair_mem_prod.2 ⟨K.chkEmb.mem_iff.2 (H.chk_mem_gen.2 hp), K.chk_mem_gen.2 hq⟩
  · intro hz
    obtain ⟨a, b, ha, hb, rfl⟩ := mem_prod.1 hz
    obtain ⟨a, ha', rfl⟩ := K.chkEmb.mem_map.1 ha
    obtain ⟨p, hp, rfl⟩ := H.mem_gen.1 ha'
    obtain ⟨b, hb', rfl⟩ := K.mem_gen.1 hb
    obtain ⟨q, -, rfl⟩ := H.chkEmb.mem_map.1 (hP ▸ K.mem_P hb')
    change opair (K.chkEmb (H.chkEmb p)) (K.chkEmb (H.chkEmb q)) ∈ _
    rw [← K.chkEmb.map_opair, ← H.chkEmb.map_opair, ← hE]
    exact E.mem_iff.2 (G.chk_mem_gen.2 ((hG p q).2 ⟨hp, hb'⟩))

/-- **The chain of the products.** Let `h` be a `V[G]`-generic filter for `Col(ω, <l)`. The products
of `G` and the restrictions of `h` to the terms of a cofinal sequence form a chain over `V`. The
extension of `V` by such a product is the extension of `V[G]` by the restriction of `h`. -/
theorem isChain_prod_gen (hl : IsLimWoodin l) {ℙ : ForcingNotion V} (hP : ℙ.P ∈ Vs l)
    (hR : ℙ.R ∈ Vs l) (G : Generic ℙ) {E : EndEmb G.Ext U} {h : Generic (levyCol (G.chkEmb l))}
    {S d : U} (hS : IsImg E h S) (hd : IsFunc d omega (E (G.chkEmb l)))
    (hd₁ : ∀ n, n ∈ (omega : U) → app d n ⊆ app d (succ n))
    (hd₂ : ∀ ξ, ξ ∈ E (G.chkEmb l) → ∃ n, n ∈ (omega : U) ∧ ξ ∈ app d n) :
    IsChain (E.comp G.chkEmb) l (lam omega fun n => prod (E G.gen) (S ∩ colP (app d n))) ∧
      ∀ n, n ∈ (omega : U) → InExt (E.comp G.chkEmb)
        (app (lam omega fun n => prod (E G.gen) (S ∩ colP (app d n))) n) (E G.gen) := by
  have : Countable G.Ext := inferInstanceAs (Countable (Quotient _))
  have hl' := hl.chk G hP hR
  have h0 := isChain_restrict hl'.isLim hl'.omega_mem (fun _ => hl'.sizeLt_Vs) hS hd hd₁ hd₂
  generalize hg₀ : (lam omega fun n => S ∩ colP (app d n)) = g₀ at h0
  generalize hg : (lam omega fun n => prod (E G.gen) (S ∩ colP (app d n))) = g
  have hgn : ∀ n, n ∈ (omega : U) → app g n = prod (E G.gen) (app g₀ n) := fun n hn => by
    rw [← hg, ← hg₀, app_lam hn, app_lam hn]
  -- the terms of the two chains
  have key : ∀ n, n ∈ (omega : U) → ∃ α, α ∈ l ∧ ∃ k : Generic (levyCol (G.chkEmb α)),
      IsImg E k (app g₀ n) ∧ ∃ G' : Generic (prodF ℙ (levyCol α)),
        IsImg (E.comp G.chkEmb) G' (app g n) ∧
          ∀ y, InExt (E.comp G.chkEmb) (app g n) y ↔ InExt E (app g₀ n) y := by
    intro n hn
    obtain ⟨α', hα', h1⟩ := E.mem_map.1 (hd.app_mem hn)
    obtain ⟨α, hα, rfl⟩ := G.chkEmb.mem_map.1 hα'
    obtain ⟨k, -, hk⟩ := exists_isImg_restrict hl'.isLim.1 hS hα'
    have h2 : app g₀ n = S ∩ E (colP (G.chkEmb α)) := by rw [← hg₀, app_lam hn, h1, E.map_colP]
    rw [← h2] at hk
    have hα₀ : (levyCol (G.chkEmb α)).P = G.chkEmb (levyCol α).P := (G.chkEmb.map_colP α).symm
    obtain ⟨G', E', h5, h3, h4⟩ := exists_generic_prod G hα₀ (G.chkEmb.map_colR α).symm k
    let F : EndEmb G'.Ext U := hk.emb.comp E'
    have hF : ∀ a, F (G'.chkEmb a) = E.comp G.chkEmb a := fun a =>
      (congrArg hk.emb (h3 a)).trans (hk.emb_chk _)
    have h6 : F G'.gen = app g n := by
      rw [hgn n hn, show F G'.gen = hk.emb (E' G'.gen) from rfl, map_gen_prodF hα₀ h5 h3, hk.emb.map_prod, hk.emb_chk,
        hk.emb_gen]
    refine ⟨α, hα, k, hk, G', h6 ▸ isImg_emb_gen hF, fun y => ?_⟩
    rw [← h6, inExt_emb_gen hF, hk.inExt_iff]
    exact ⟨fun ⟨b, hb⟩ => ⟨E' b, hb⟩, fun ⟨c, hc⟩ => let ⟨b, hb⟩ := h4 c; ⟨b, hc.trans (hb ▸ rfl)⟩⟩
  refine ⟨⟨fun n hn => ?_, fun n hn => ?_, fun η hη => ?_⟩, fun n hn => ?_⟩
  · obtain ⟨α, hα, -, -, G', hG', -⟩ := key n hn
    obtain ⟨h1, h2⟩ := prodF_mem_Vs hl.isLim hP (levyCol_mem_Vs hl.isLim hl.omega_mem hα).1
    exact ⟨_, h1, h2, G', hG'⟩
  · obtain ⟨α, -, k, hk, -, -, h1⟩ := key _ (succ_mem_omega hn)
    refine (h1 _).2 ?_
    obtain ⟨b, hb⟩ := (IsImg.inExt_iff hk).1 (h0.mono n hn)
    exact (IsImg.inExt_iff hk).2 ⟨prod (k.chkEmb G.gen) b, by
      rw [hgn n hn, EndEmb.map_prod, IsImg.emb_chk, hb]⟩
  · obtain ⟨n, hn, a, ha⟩ := h0.ctbl _ (G.chkEmb.mem_iff.2 hη)
    obtain ⟨-, -, -, -, -, -, h1⟩ := key n hn
    obtain ⟨b, hb⟩ := (h1 _).2 ⟨a, rfl⟩
    refine ⟨n, hn, b, fun x hx => ?_⟩
    obtain ⟨x, hx', rfl⟩ := (E.comp G.chkEmb).mem_map.1 hx
    rw [← hb]
    exact ha _ (E.mem_iff.2 ((chk_mem_Vs G (hl.isLim.1.mem hη)).2 hx'))
  · obtain ⟨α, -, k, hk, -, -, h1⟩ := key n hn
    exact (h1 _).2 ((IsImg.inExt_iff hk).2 ⟨k.chkEmb G.gen, (IsImg.emb_chk hk _).symm⟩)

omit [L.Structure U] [IsZFC U] in
/-- **A chain above a small extension.** For a generic filter `G` for a poset in `V_l` there is a
chain for `l` in a larger model, such that `G` belongs to the extension by its first filter and the
sets of `V[G]` that matter for a collapse of the chain are countable. -/
theorem exists_isChain_of_generic (hl : IsLimWoodin l) {ℙ : ForcingNotion V} (hP : ℙ.P ∈ Vs l)
    (hR : ℙ.R ∈ Vs l) (G : Generic ℙ) :
    ∃ (U : Type u) (_ : L.Structure U) (_ : IsZFC U) (E : EndEmb G.Ext U) (g : U),
      IsChain (E.comp G.chkEmb) l g ∧ InExt (E.comp G.chkEmb) (app g ∅) (E G.gen) ∧
        E (power (G.chkEmb (colP l))) ≼ᶜ omega := by
  have : Countable G.Ext := inferInstanceAs (Countable (Quotient _))
  have hl' := hl.chk G hP hR
  obtain ⟨h, -⟩ := exists_generic (levyCol (G.chkEmb l)) (p := ∅) (empty_mem_colP _)
  have : Countable h.Ext := inferInstanceAs (Countable (Quotient _))
  obtain ⟨U, _, _, _, E₀, hc⟩ := exists_ext_leC_omega
    (h.chkEmb (power (G.chkEmb (colP l)) ∪ G.chkEmb l))
  let E := E₀.comp h.chkEmb
  have hc' : ∀ {x}, x ⊆ power (G.chkEmb (colP l)) ∪ G.chkEmb l → E x ≼ᶜ omega := fun hx =>
    (leC_of_subset (E.subset_iff.2 hx)).trans hc
  obtain ⟨d, hd, hd₁, hd₂⟩ := exists_cofinal_omega (E.isLim_iff.2 hl'.isLim)
    (hc' fun z hz => mem_union.2 (.inr hz))
  obtain ⟨h1, h2⟩ := isChain_prod_gen hl hP hR G (E := E) (isImg_emb_gen fun _ => rfl) hd hd₁ hd₂
  exact ⟨U, _, inferInstance, E, _, h1, h2 _ empty_mem_omega,
    hc' fun z hz => mem_union.2 (.inl hz)⟩

/-- **The reals of a chain over a small extension.** The reals in the extensions by the filters of a
chain are the reals of a symmetric extension of `V[G]`, if `G` is a generic filter for a poset in
`V_l` that belongs to the extension by one of the filters. -/
theorem exists_symReals_over (hl : IsLimWoodin l) {e : EndEmb V U} {g R : U} (hg : IsChain e l g)
    (hgR : ∀ y, y ∈ R ↔ y ∈ Rl U ∧ ∃ n, n ∈ (omega : U) ∧ InExt e (app g n) y)
    {ℙ : ForcingNotion V} (hP : ℙ.P ∈ Vs l) (hR : ℙ.R ∈ Vs l) (G : Generic ℙ) {E : EndEmb G.Ext U}
    (hE : ∀ a, E (G.chkEmb a) = e a) {m : U} (hm : m ∈ (omega : U))
    (hG : InExt e (app g m) (E G.gen)) (hc : E (power (colP (G.chkEmb l))) ≼ᶜ omega) :
    ∃ (H : Generic (levyCol (G.chkEmb l))) (E' : EndEmb H.Ext U),
      (∀ a, E' (H.chkEmb a) = E a) ∧ E' (symReals H) = R := by
  have : Countable G.Ext := inferInstanceAs (Countable (Quotient _))
  have hl' := hl.chk G hP hR
  obtain ⟨g', hg', h1⟩ := isChain_extend hg hl.isLim (fun _ => hl.exists_isReg) hP G E hE hm hG
  obtain ⟨H, E', -, hE', h2⟩ := exists_symReals_of_isChain hg' hl'.isLim hl'.omega_mem
    (fun _ => hl'.sizeLt_Vs) hc (empty_mem_colP _)
  exact ⟨H, E', hE', SetModel.ext fun y => by rw [h2, h1, hgR]⟩

end Larson2012
