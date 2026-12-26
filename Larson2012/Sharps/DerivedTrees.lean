module

public import Larson2012.ChangModel.TowerExtension
public import Larson2012.HomogeneousSets.TreeProduction
public import Larson2012.Sharps.ProductChain
public import Larson2012.Sharps.RelativeDeterminacy

/-!
# Trees for the first undetermined set

Let `l` be the supremum of an `ω`-sequence of Woodin cardinals, and suppose that there is a first
bad tuple for a real `x` of `V` and the reals of the symmetric extension by `Col(ω, <l)`. The
property `FirstBad` of a real says that it belongs to the set that is given by the first bad tuple
for `x` and the set of all reals.

* `firstBad_ext_iff`: two extensions `V[G₀] ⊆ V[G]` by posets in `V_l` agree on this property of the
  reals of `V[G₀]`, because some set of reals is the set of the symmetric reals over both models.
* `firstBad_tower`: the generic ultrapower by the countable tower and `V[G]` agree on it, because
  they have the same reals and the same ordinals.
* `isUBLt_lvSet`: so the Tree Production Lemma (Theorem 8.15) applies to this property for the
  Woodin cardinals below `l`, and the set that is given by the first bad tuple is `<l`-universally
  Baire.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

/-! ### The first bad level as an absolute property -/

/-- There is a bad tuple for `x` in the level `γ` and `γ` is the first such level. -/
theorem absProp_leastBad : AbsProp.{u} fun _ R x _ γ => ∃ α β n, LeastBad R x γ α β n where
  up := by prove_up
  iff e R x r γ := by
    refine ⟨fun ⟨α, β, n, h⟩ => ?_, fun ⟨α, β, n, h⟩ => ⟨_, _, _, e.leastBad_iff.2 h⟩⟩
    obtain ⟨α, -, rfl⟩ := e.mem_map.1 h.2.1.1
    obtain ⟨β, -, rfl⟩ := e.mem_map.1 h.2.1.2.1
    obtain ⟨n, -, rfl⟩ := e.exists_omega h.2.1.2.2.1
    exact ⟨α, β, n, e.leastBad_iff.1 h⟩

/-- The real `r` belongs to the set that is given by the first bad tuple for `x`. -/
theorem absProp_mem : AbsProp.{u} fun _ R x r γ =>
    ∃ α β n, LeastBad R x γ α β n ∧ r ∈ lvSet R x γ α β n where
  up := by prove_up
  iff e R x r γ := by
    refine ⟨fun ⟨α, β, n, h, h1⟩ => ?_, fun ⟨α, β, n, h, h1⟩ => ⟨_, _, _, e.leastBad_iff.2 h, by
      rw [← e.map_lvSet]; exact e.mem_iff.2 h1⟩⟩
    obtain ⟨α, -, rfl⟩ := e.mem_map.1 h.2.1.1
    obtain ⟨β, -, rfl⟩ := e.mem_map.1 h.2.1.2.1
    obtain ⟨n, -, rfl⟩ := e.exists_omega h.2.1.2.2.1
    rw [← e.map_lvSet] at h1
    exact ⟨α, β, n, e.leastBad_iff.1 h, e.mem_iff.1 h1⟩

/-- The real `r` does not belong to the set that is given by the first bad tuple for `x`. -/
theorem absProp_notMem : AbsProp.{u} fun _ R x r γ =>
    ∃ α β n, LeastBad R x γ α β n ∧ r ∉ lvSet R x γ α β n where
  up := by prove_up
  iff e R x r γ := by
    refine ⟨fun ⟨α, β, n, h, h1⟩ => ?_, fun ⟨α, β, n, h, h1⟩ => ⟨_, _, _, e.leastBad_iff.2 h, by
      rw [← e.map_lvSet]; exact fun h2 => h1 (e.mem_iff.1 h2)⟩⟩
    obtain ⟨α, -, rfl⟩ := e.mem_map.1 h.2.1.1
    obtain ⟨β, -, rfl⟩ := e.mem_map.1 h.2.1.2.1
    obtain ⟨n, -, rfl⟩ := e.exists_omega h.2.1.2.2.1
    rw [← e.map_lvSet] at h1
    exact ⟨α, β, n, e.leastBad_iff.1 h, fun h2 => h1 (e.mem_iff.2 h2)⟩

/-- The real `y` belongs to the set that is given by the first bad tuple for `x` and the set of all
reals. -/
def FirstBad (V : Type u) [L.Structure V] [IsZF V] (y x : V) : Prop :=
  ∃ a α β n, LeastBad (Rl V) x a α β n ∧ y ∈ lvSet (Rl V) x a α β n

theorem UP.firstBad : UP.{u} fun A (c : Fin 2 → A) => FirstBad A (c 0) (c 1) := by
  unfold FirstBad; prove_up

theorem LeastBad.firstBad_iff {V : Type u} [L.Structure V] [IsZF V] {x a α β n y : V}
    (h : LeastBad (Rl V) x a α β n) : FirstBad V y x ↔ y ∈ lvSet (Rl V) x a α β n := by
  refine ⟨fun ⟨a', α', β', n', h1, h2⟩ => ?_, fun h1 => ⟨a, α, β, n, h, h1⟩⟩
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h.unique h1
  exact h2

/-- The first bad tuple of a symmetric extension that belongs to `V`, as one parameter: a condition
forces that it is the first bad tuple, and this is a property that is given by one formula. -/
theorem exists_forced_leastBad : ∃ F : ∀ B : ZModel.{u}, B → B → B → B → Prop,
    (UP fun B (c : Fin 4 → B) => F B (c 0) (c 1) (c 2) (c 3)) ∧
    ∀ (V : Type u) [L.Structure V] [IsZF V] (l x t : V),
      (∀ q, F ⟨V⟩ q l x t → q ∈ colP l) ∧ ∀ H : Generic (levyCol l),
        LeastBad (symReals H) (H.chkEmb x) (H.chkEmb (pfst (pfst t))) (H.chkEmb (psnd (pfst t)))
          (H.chkEmb (pfst (psnd t))) (H.chkEmb (psnd (psnd t))) ↔ ∃ q, q ∈ H ∧ F ⟨V⟩ q l x t := by
  obtain ⟨F, hF, h⟩ := exists_forced (Φ := fun _ R x _ t =>
    LeastBad R x (pfst (pfst t)) (psnd (pfst t)) (pfst (psnd t)) (psnd (psnd t))) (by prove_up)
  refine ⟨fun B q l x t => F B q l x ∅ t, hF.subst (t := ![fun _ c => c 0, fun _ c => c 1,
    fun _ c => c 2, fun _ _ => ∅, fun _ c => c 3]) fun i => by
      fin_cases i <;> dsimp <;> prove_up, fun V _ _ l x t => ⟨(h V l x ∅ t).1, fun H => ?_⟩⟩
  rw [← (h V l x ∅ t).2 H]
  simp only [EndEmb.map_pfst, EndEmb.map_psnd]

/-! ### Small extensions -/

section Small

variable {V : Type u} [L.Structure V] [IsZFC V] [Countable V] {δ l x a α β n : V}

omit [Countable V] in
/-- An increasing sequence of Woodin cardinals has the same properties in the extension by a poset
that belongs to the ranks of its terms. -/
theorem woodinSeq_chk (hδ : ∀ n, n ∈ (omega : V) → IsWoodin (app δ n))
    (hinc : ∀ n, n ∈ (omega : V) → app δ n ∈ app δ (succ n))
    (hsup : ∀ ξ, ξ ∈ l ↔ ∃ n, n ∈ (omega : V) ∧ ξ ∈ app δ n) {ℙ : ForcingNotion V}
    (hP : ∀ k, k ∈ (omega : V) → ℙ.P ∈ Vs (app δ k))
    (hR : ∀ k, k ∈ (omega : V) → ℙ.R ∈ Vs (app δ k)) (G : Generic ℙ) :
    (∀ k, k ∈ (omega : G.Ext) → IsWoodin (app (G.chkEmb δ) k)) ∧
      (∀ k, k ∈ (omega : G.Ext) → app (G.chkEmb δ) k ∈ app (G.chkEmb δ) (succ k)) ∧
      ∀ ξ, ξ ∈ G.chkEmb l ↔ ∃ k, k ∈ (omega : G.Ext) ∧ ξ ∈ app (G.chkEmb δ) k := by
  refine ⟨fun k hk => ?_, fun k hk => ?_, fun ξ => ⟨fun hξ => ?_, ?_⟩⟩
  · obtain ⟨k, hk', rfl⟩ := G.chkEmb.exists_omega hk
    rw [← G.chkEmb.map_app]
    exact isWoodin_chk G (hδ k hk') (hP k hk') (hR k hk')
  · obtain ⟨k, hk', rfl⟩ := G.chkEmb.exists_omega hk
    rw [← G.chkEmb.map_succ, ← G.chkEmb.map_app, ← G.chkEmb.map_app]
    exact G.chkEmb.mem_iff.2 (hinc k hk')
  · obtain ⟨ξ, hξ', rfl⟩ := G.chkEmb.mem_map.1 hξ
    obtain ⟨k, hk, h⟩ := (hsup ξ).1 hξ'
    exact ⟨_, G.chkEmb.mem_omega_iff.2 hk, by
      rw [← G.chkEmb.map_app]; exact G.chkEmb.mem_iff.2 h⟩
  · rintro ⟨k, hk, h⟩
    obtain ⟨k, hk', rfl⟩ := G.chkEmb.exists_omega hk
    rw [← G.chkEmb.map_app] at h
    obtain ⟨ξ, hξ, rfl⟩ := G.chkEmb.mem_map.1 h
    exact G.chkEmb.mem_iff.2 ((hsup ξ).2 ⟨k, hk', hξ⟩)

/-- **The first undetermined set in a small extension.** Let `R` be the set of the reals of a chain
for `l`, and let `(a, α, β, n)` be the first bad tuple for a real `x` of `V` and `R`. Let `V[G]` be
an extension by a poset in `V_l` that is contained in an extension by one of the filters of the
chain. The property `FirstBad` in `V[G]` says of a real that it belongs to the set that is given by
the first bad tuple for `x` and `R`, because `R` is the set of the reals of a symmetric extension of
`V[G]`. -/
theorem firstBad_iff_mem_lvSet {U : Type u} [L.Structure U] [IsZFC U]
    (hδ : ∀ n, n ∈ (omega : V) → IsWoodin (app δ n))
    (hinc : ∀ n, n ∈ (omega : V) → app δ n ∈ app δ (succ n))
    (hsup : ∀ ξ, ξ ∈ l ↔ ∃ n, n ∈ (omega : V) ∧ ξ ∈ app δ n) (hx : x ∈ Rl V) {e : EndEmb V U}
    {g R : U} (hg : IsChain e l g)
    (hgR : ∀ y, y ∈ R ↔ y ∈ Rl U ∧ ∃ n, n ∈ (omega : U) ∧ InExt e (app g n) y)
    (hb : LeastBad R (e x) (e a) (e α) (e β) (e n)) {ℙ : ForcingNotion V} (hP : ℙ.P ∈ Vs l)
    (hR : ℙ.R ∈ Vs l) (G : Generic ℙ) {E : EndEmb G.Ext U} (hE : ∀ a, E (G.chkEmb a) = e a) {m : U}
    (hm : m ∈ (omega : U)) (hG : InExt e (app g m) (E G.gen))
    (hc : E (power (colP (G.chkEmb l))) ≼ᶜ omega) {y : G.Ext} (hy : y ∈ Rl G.Ext) :
    FirstBad G.Ext y (G.chkEmb x) ↔ E y ∈ lvSet R (e x) (e a) (e α) (e β) (e n) := by
  have : Countable G.Ext := inferInstanceAs (Countable (Quotient _))
  have hl := isLimWoodin_of_sup hδ hinc hsup
  have hlO := hl.isLim.1
  -- drop the terms below the rank of the poset
  obtain ⟨k, hk, h1⟩ := (hsup _).1
    (hlO.union_mem ((mem_Vs hlO).1 hP) ((mem_Vs hlO).1 hR))
  obtain ⟨δ', -, h2, h3, hinc', hsup'⟩ :=
    exists_shift hinc (fun n hn => (hδ n hn).1.1.1.1) hsup hk
  have hδ' : ∀ m, m ∈ (omega : V) → IsWoodin (app δ' m) := fun m hm => by
    obtain ⟨k, hk, h⟩ := h3 m hm; exact h ▸ hδ k hk
  have h4 : ∀ m, m ∈ (omega : V) → rk ℙ.P ∪ rk ℙ.R ∈ app δ' m := fun m hm => by
    refine omega_induction (P := fun m => rk ℙ.P ∪ rk ℙ.R ∈ app δ' m) (by prove_def) (h2 ▸ h1)
      (fun m hm ih => ?_) hm
    exact (hδ' _ (succ_mem_omega hm)).1.1.1.1.trans ih (hinc' m hm)
  have h5 : ∀ {z}, rk z ⊆ rk ℙ.P ∪ rk ℙ.R → ∀ m, m ∈ (omega : V) → z ∈ Vs (app δ' m) :=
    fun hz m hm => have hO := (hδ' m hm).1.1.1.1
      (mem_Vs hO).2 ((isOrd_rk _).mem_of_subset_of_mem hO hz (h4 m hm))
  obtain ⟨hδG, hincG, hsupG⟩ := woodinSeq_chk hδ' hinc' hsup'
    (h5 fun z hz => mem_union.2 (.inl hz)) (h5 fun z hz => mem_union.2 (.inr hz)) G
  -- the reals of the chain are the symmetric reals over `V[G]`
  obtain ⟨H, E', hE', rfl⟩ := exists_symReals_over hl hg hgR hP hR G hE hm hG hc
  have h6 : ∀ w, E' (H.chkEmb (G.chkEmb w)) = e w := fun w => (hE' _).trans (hE w)
  simp only [← h6] at hb ⊢
  rw [← hE', ← E'.map_lvSet, E'.mem_iff]
  rw [E'.leastBad_iff] at hb
  have hx' : G.chkEmb x ∈ Rl G.Ext := G.chkEmb.mem_Rl_iff.2 hx
  have ha := H.chkEmb.isOrd_iff.1 hb.1
  constructor
  · intro h
    by_contra hcon
    obtain ⟨γ, -, α', β', n', h7, h8⟩ := absProp_notMem.transfer hδG hincG hsupG hx' hy ha H
      ⟨_, _, _, hb, hcon⟩
    exact h8 (h7.firstBad_iff.1 h)
  · intro h
    obtain ⟨γ, -, α', β', n', h7, h8⟩ := absProp_mem.transfer hδG hincG hsupG hx' hy ha H
      ⟨_, _, _, hb, h⟩
    exact h7.firstBad_iff.2 h8

/-- **Two small extensions agree on the first undetermined set.** Let `V ⊆ V[G₀] ⊆ V[G]` be
extensions by posets in `V_l`, and suppose that there is a first bad tuple for the real `x` of `V`
and the reals of a symmetric extension. Then `V[G₀]` and `V[G]` agree on the property `FirstBad` of
the reals of `V[G₀]`: a chain for `l` above `V[G]` gives symmetric reals over both models. -/
theorem firstBad_ext_iff (hδ : ∀ n, n ∈ (omega : V) → IsWoodin (app δ n))
    (hinc : ∀ n, n ∈ (omega : V) → app δ n ∈ app δ (succ n))
    (hsup : ∀ ξ, ξ ∈ l ↔ ∃ n, n ∈ (omega : V) ∧ ξ ∈ app δ n) (hx : x ∈ Rl V)
    {H : Generic (levyCol l)} (hb : LeastBad (symReals H) (H.chkEmb x) (H.chkEmb a) (H.chkEmb α)
      (H.chkEmb β) (H.chkEmb n)) {ℙ ℙ₀ : ForcingNotion V} (hP : ℙ.P ∈ Vs l) (hR : ℙ.R ∈ Vs l)
    (hP₀ : ℙ₀.P ∈ Vs l) (hR₀ : ℙ₀.R ∈ Vs l) (G : Generic ℙ) (G₀ : Generic ℙ₀)
    (i : EndEmb G₀.Ext G.Ext) (hi : ∀ a, i (G₀.chkEmb a) = G.chkEmb a) {y : G₀.Ext}
    (hy : y ∈ Rl G₀.Ext) :
    FirstBad G.Ext (i y) (G.chkEmb x) ↔ FirstBad G₀.Ext y (G₀.chkEmb x) := by
  have hl := isLimWoodin_of_sup hδ hinc hsup
  obtain ⟨F, -, hF⟩ := exists_forced_leastBad.{u}
  obtain ⟨q, -, hq⟩ := ((hF V l x (opair (opair a α) (opair β n))).2 H).1 (by
    simpa only [pfst_opair, psnd_opair] using hb)
  obtain ⟨U, _, _, E, g, hg, hG, hc⟩ := exists_isChain_of_generic hl hP hR G
  have hc' : ∀ {z}, z ⊆ power (G.chkEmb (colP l)) → E z ≼ᶜ omega := fun hz =>
    (leC_of_subset (E.subset_iff.2 hz)).trans hc
  -- the symmetric reals of the chain have the same first bad tuple
  obtain ⟨H₁, E₁, hq₁, hE₁, hR₁⟩ := exists_symReals_of_isChain hg hl.isLim hl.omega_mem
    (fun _ => hl.sizeLt_Vs) (hc' (z := G.chkEmb (power (colP l))) fun z hz => by
      obtain ⟨z, hz', rfl⟩ := G.chkEmb.mem_map.1 hz
      exact mem_power.2 (G.chkEmb.subset_iff.2 (mem_power.1 hz'))) ((hF V l x _).1 q hq)
  have hb₁ := E₁.leastBad_iff.2 (((hF V l x _).2 H₁).2 ⟨q, hq₁, hq⟩)
  simp only [pfst_opair, psnd_opair, hE₁] at hb₁
  have h0 := empty_mem_omega (V := U)
  have h1 : ∀ a, (E.comp i) (G₀.chkEmb a) = (E.comp G.chkEmb) a := fun a => congrArg E (hi a)
  have h2 : i (colP (G₀.chkEmb l)) = G.chkEmb (colP l) := by
    rw [i.map_colP, hi, G.chkEmb.map_colP]
  refine (firstBad_iff_mem_lvSet hδ hinc hsup hx hg hR₁ hb₁ hP hR G (fun _ => rfl) h0 hG
    (by rw [← G.chkEmb.map_colP]; exact hc) (i.mem_Rl_iff.2 hy)).trans
    (firstBad_iff_mem_lvSet hδ hinc hsup hx hg hR₁ hb₁ hP₀ hR₀ G₀ h1 h0 ?_
      (hc' fun z hz => ?_) hy).symm
  · obtain ⟨_, -, -, k, hk⟩ := hg.small _ h0
    exact IsImg.trans hk hG ((inExt_emb_gen fun _ => rfl).2 ⟨i G₀.gen, rfl⟩)
  · obtain ⟨z, hz', rfl⟩ := i.mem_map.1 hz
    exact mem_power.2 (h2 ▸ i.subset_iff.2 (mem_power.1 hz'))

end Small

/-! ### The Tree Production Lemma for the first undetermined set -/

section Trees

variable {V : Type u} [L.Structure V] [IsZFC V] [Countable V] {δ l x a α β n : V}

omit [Countable V] in
/-- The collapse of the generic ultrapower maps a real to the real with the same values. -/
private theorem IsCollOf.map_isRealOf {δ : V} {h : Suits (some omega) δ}
    {G : Generic (towF (some omega) δ h)} {ρ : (uf G).Ult → G.Ext} (hρ : IsCollOf G ρ) {r : G.Ext}
    {r' : (uf G).Ult} (hr : IsRealOf G r r') : ρ r' = r := by
  obtain ⟨h1, h2, h3⟩ := hr
  have h4 : ρ omega = omega := hρ.emb.map_omega
  have h5 : IsFunc (ρ r') omega omega := by
    have := hρ.emb.isFunc_iff.2 (mem_Rl.1 h2)
    rwa [hρ.emb_apply, hρ.emb_apply, h4] at this
  have h6 : ∀ k, k ∈ (omega : V) → ρ ((uf G).j k) = G.chkEmb k := fun k hk => by
    rw [j_eq_wf_of_mem_Vs_omega (ord_mem_Vs isLim_omega hk)]
    exact hρ.map_wf (ord_mem_Vs h.lim (h.lim.1.trans hk h.omega_mem))
  refine h5.isFn.ext (mem_Rl.1 h1).isFn fun n hn => ?_
  have h7 := (mem_Rl.1 h1).app_mem hn
  rw [← G.chkEmb.map_omega] at hn
  obtain ⟨k, hk, rfl⟩ := G.chkEmb.mem_map.1 hn
  rw [← G.chkEmb.map_omega] at h7
  obtain ⟨m, hm, h8⟩ := G.chkEmb.mem_map.1 h7
  have h9 := congrArg ρ ((h3 k m hk hm).1 h8)
  rw [h6 m hm, ← hρ.emb_apply, hρ.emb.map_app, hρ.emb_apply, hρ.emb_apply, h6 k hk] at h9
  rw [h9, h8]

/-- `FirstBad` is absolute for an embedding onto a transitive class with all ordinals and all
reals. -/
theorem firstBad_iff_of_same {A B : Type u} [L.Structure A] [L.Structure B] [IsZF A] [IsZF B]
    (e : EndEmb A B) (hO : ∀ a : B, IsOrd a → ∃ b, e b = a) (hR : e (Rl A) = Rl B) {y x : A} :
    FirstBad B (e y) (e x) ↔ FirstBad A y x := by
  constructor
  · rintro ⟨a, α, β, n, h, h1⟩
    obtain ⟨a, rfl⟩ := hO a h.1
    obtain ⟨α, -, rfl⟩ := e.mem_map.1 h.2.1.1
    obtain ⟨β, -, rfl⟩ := e.mem_map.1 h.2.1.2.1
    obtain ⟨n, -, rfl⟩ := e.exists_omega h.2.1.2.2.1
    rw [← hR] at h h1
    rw [← e.map_lvSet, e.mem_iff] at h1
    exact ⟨a, α, β, n, e.leastBad_iff.1 h, h1⟩
  · rintro ⟨a, α, β, n, h, h1⟩
    refine ⟨e a, e α, e β, e n, ?_, ?_⟩
    · rw [← hR]; exact e.leastBad_iff.2 h
    · rw [← hR, ← e.map_lvSet, e.mem_iff]; exact h1

omit [Countable V] in
/-- **The generic ultrapower and `V[G]` agree on the first undetermined set**, for a generic filter
`G` on the countable tower `ℚ_{<δ}`: the two models have the same reals and the same ordinals. -/
theorem firstBad_tower {δ : V} (hδ : IsWoodin δ) {h : Suits (some omega) δ}
    (G : Generic (towF (some omega) δ h)) {x : V} (hx : x ∈ Rl V) {r : G.Ext} {r' : (uf G).Ult}
    (hr : IsRealOf G r r') :
    FirstBad (uf G).Ult r' ((uf G).j x) ↔ FirstBad G.Ext r (G.chkEmb x) := by
  obtain ⟨π, hπ, -, h1⟩ := exists_sameSeq_tower hδ G
  have h3 : IsRealOf G (G.chkEmb x) ((uf G).j x) := by
    refine ⟨G.chkEmb.mem_Rl_iff.2 hx,
      (up_j_iff (P := fun A c => c 0 ∈ Rl A) (by prove_up) (uf G) ![x]).2 hx, fun k m _ _ => ?_⟩
    rw [← G.chkEmb.map_app, G.chkEmb.eq_iff, ← j_app, j_eq_j_iff]
  have hR : hπ.emb (Rl (uf G).Ult) = Rl G.Ext := SetModel.ext fun y => by
    rw [hπ.emb.mem_map]
    constructor
    · rintro ⟨z, hz, rfl⟩; exact hπ.emb.mem_Rl_iff.2 hz
    · intro hy
      obtain ⟨t, ht⟩ := h1.right omega y isOrd_omega (mem_Rl.1 hy)
      have ht : hπ.emb t = y := ht
      exact ⟨t, hπ.emb.mem_Rl_iff.1 (ht ▸ hy), ht.symm⟩
  rw [← firstBad_iff_of_same hπ.emb (fun a ha => h1.ord_left a ha) hR]
  rw [show hπ.emb r' = r from hπ.map_isRealOf hr,
    show hπ.emb ((uf G).j x) = G.chkEmb x from hπ.map_isRealOf h3]

omit [Countable V] in
/-- The countable tower `ℚ_{<κ}` belongs to `V_l` for `κ < l`. -/
private theorem towF_mem_Vs (hl : IsLim l) {κ : V} (hκ : κ ∈ l) {h : Suits (some omega) κ} :
    (towF (some omega) κ h).P ∈ Vs l ∧ (towF (some omega) κ h).R ∈ Vs l := by
  have h1 : tow (some omega) κ ∈ Vs l := mem_Vs'.2 ⟨κ, hκ, fun _ ha => (mem_tow.1 ha).1⟩
  refine ⟨h1, isTrans_mem_Vs hl (fun z hz => ?_) (prod_mem_Vs hl h1 h1)⟩
  change z ∈ towerRel (tow (some omega) κ) at hz
  rw [towerRel, mem_sep] at hz
  exact hz.1

/-- The poset that gives the model `V[r]` belongs to the same `V_l` as the given poset. -/
private theorem subF_mem_Vs (hl : IsLim l) {ℙ : ForcingNotion V} (hP : ℙ.P ∈ Vs l) (τ : V) :
    (subF ℙ τ).P ∈ Vs l ∧ (subF ℙ τ).R ∈ Vs l := by
  have h1 : subP ℙ τ ∈ Vs l := isTrans_mem_Vs hl (fun b hb => mem_power.2 (by
    obtain ⟨-, c, rfl⟩ := mem_subP.1 hb; exact btSet_subset)) (power_mem_Vs hl hP)
  refine ⟨h1, isTrans_mem_Vs hl (fun z hz => ?_) (prod_mem_Vs hl h1 h1)⟩
  change z ∈ subR ℙ τ at hz
  rw [subR, mem_sep] at hz
  exact hz.1

/-- **The first undetermined set is universally Baire.** Let `l` be the supremum of the Woodin
cardinals `δ_0 < δ_1 < …`, and suppose that there is a first bad tuple for the real `x` of `V` and
the reals of a symmetric extension. Then the set that is given by the first bad tuple for `x` and
the reals of `V` is `<l`-universally Baire. The trees come from Theorem 8.15 for the Woodin
cardinals below `l`, where both formulas are the property `FirstBad` with the parameter `x`: the
generic ultrapower and `V[G]` agree on it by `firstBad_tower`, and `V[G]` and `V[r]` agree on it by
`firstBad_ext_iff`. -/
theorem isUBLt_lvSet (hδ : ∀ n, n ∈ (omega : V) → IsWoodin (app δ n))
    (hinc : ∀ n, n ∈ (omega : V) → app δ n ∈ app δ (succ n))
    (hsup : ∀ ξ, ξ ∈ l ↔ ∃ n, n ∈ (omega : V) ∧ ξ ∈ app δ n) (hx : x ∈ Rl V)
    {H : Generic (levyCol l)} (hb : LeastBad (symReals H) (H.chkEmb x) (H.chkEmb a) (H.chkEmb α)
      (H.chkEmb β) (H.chkEmb n)) {a' α' β' n' : V} (hb' : LeastBad (Rl V) x a' α' β' n') :
    IsUBLt l (lvSet (Rl V) x a' α' β' n') := fun κ hκ hκc => by
  have hl := isLimWoodin_of_sup hδ hinc hsup
  obtain ⟨φ, hφ⟩ := exists_holdsAt UP.firstBad.{u}
  obtain ⟨μ, hκμ, hμl, hμ⟩ := hl.woodin κ hκ
  have hs : Suits (some omega) μ :=
    suits_some_of_isInacc hμ.1 isCard_omega (Subset.refl _) hμ.1.2.1
  obtain ⟨γ, S, T, hγ, hS, hT, h1, h2⟩ := theorem8_15 hμ (h := hs) φ φ x x
    fun G r r' hr r₀ x₀ hr₀ hx₀ => by
      obtain ⟨τ, rfl⟩ := G.val_surjective r
      have hτ : G.val τ ⊆ G.chkEmb (prod omega omega) := by
        rw [G.chkEmb.map_prod, G.chkEmb.map_omega]; exact (mem_Rl.1 hr.1).1
      obtain ⟨y, hy⟩ := exists_subEmb_eq hτ
      obtain ⟨hP, hR⟩ := towF_mem_Vs hl.isLim hμl (h := hs)
      obtain ⟨hP₀, hR₀⟩ := subF_mem_Vs hl.isLim hP τ
      have h3 := firstBad_ext_iff hδ hinc hsup hx hb hP hR hP₀ hR₀ G (subGen G τ) (subEmb G τ)
        (subEmb_chk G τ) ((subEmb G τ).mem_Rl_iff.1 (hy ▸ hr.1))
      rw [hy] at h3
      obtain rfl : r₀ = adjEquiv hτ y := Subtype.ext (hr₀.trans hy.symm)
      obtain rfl : x₀ = adjEquiv hτ ((subGen G τ).chkEmb x) :=
        Subtype.ext (hx₀.trans (subEmb_chk G τ x).symm)
      refine (hφ ⟨(uf G).Ult⟩ r' _).trans ((firstBad_tower hμ G hx hr).trans (h3.trans
        ((hφ ⟨(subGen G τ).Ext⟩ y _).symm.trans ?_)))
      rw [HoldsAt, ← realize_equiv (adjEquiv hτ)]
      exact iff_of_eq (congrArg (φ.Realize Empty.elim) (by ext i; fin_cases i <;> rfl))
  refine ⟨γ, S, T, hγ, hS, hT, ?_, fun ℙ hℙ => h2.of_extIn hγ hS hT
    (extIn_levyCol hμ.1.1.isCard ⟨κ, hκμ, hℙ⟩)⟩
  refine SetModel.ext fun y => ?_
  rw [h1]
  refine Iff.trans ?_ (mem_sep (P := fun r => HoldsAt φ r x)).symm
  rw [hφ ⟨V⟩, hb'.firstBad_iff]
  exact ⟨fun h => ⟨(mem_lvSet.1 h).1, h⟩, fun h => h.2⟩

end Trees

end Larson2012
