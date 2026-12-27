module

public import Larson2012.Basic.SetTheory.LevyExtension
public import Larson2012.External.Woodin.CountableTower
public import Larson2012.Basic.StationaryTower.Ultrapower
public import Larson2012.Basic.HomogeneousSets.Defs
public import SetModel.StationaryTower.HullPair
public import SetModel.UniversallyBaire.MissedNames

/-!
# The trees of a property of reals that is correct in a countable tower extension

The argument for the Tree Production Lemma of Woodin. Let `δ` be strongly inaccessible, let `θ` be
a formula with a parameter `c`, and let `j : V → M` be the embedding of a generic filter
`G ⊆ ℚ_{<δ}`.

* `TowerCorrect h θ c`: for each `G`, a small extension of `V` inside `V[G]` satisfies `θ(r, c)`,
  for a real `r ∈ M` of this extension, if and only if `M` satisfies `θ(r, j(c))`.
* `exists_generic_of_seq_ult`: a descending sequence of `M` that meets the dense sets in
  `j[V_{ρ+1}]` gives a `V`-generic filter that belongs to `V[G]`.
* `not_isStat_missN_of_correct`: if `θ` is correct, then the sets that are missed by `θ` are not
  stationary. Otherwise they belong to a filter `G`, the set `j[V_{ρ+1}]` is missed in `M`, and
  the sequence of `M` that witnesses it gives an extension of `V` with a real for which `θ` is not
  correct.
* `complProj_levyCol_of_isCompl`: trees that complement each other in the extensions by the partial
  orders in `V_δ` do so in the extensions by `Col(ω, <δ)`.
* `exists_trees_of_correct`: if `θ` is correct, then the set `{r ∈ ℝ : θ(r, c)}` has trees that
  project to complements in the extensions by `Col(ω, <δ)`.

## References

* J. R. Steel, *The derived model theorem* (version of May 29, 2008), Lemma 4.1 and Theorem 4.2.
  Steel's hypotheses are generic absoluteness and correctness for the countable tower, both for one
  formula. His trees search for a real that codes a countable elementary submodel, through the tree
  of a `Σ¹₂` set, and the trees here search for a countable set that is not missed.
* P. B. Larson, *The stationary tower. Notes on a course by W. Hugh Woodin*, University Lecture
  Series 32, American Mathematical Society, 2004, Section 3.3, as cited by Steel.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel SetModel.NameSpace

namespace Larson2012

universe u

section Trace

variable {V : Type u} [L.Structure V] [IsZFC V] {o : Option V} {α : V} {h : Suits o α}
  {G : Generic (towF o α h)}

/-- The set of the `x ∈ X` that are related to some condition of a generic filter belongs to the
generic extension. -/
theorem exists_ext_sep {ℙ : ForcingNotion V} (H : Generic ℙ) {R : V → V → Prop}
    (hR : DP fun c : Fin 2 → V => R (c 0) (c 1)) (X : V) :
    ∃ g : H.Ext, ∀ w, w ∈ g ↔ ∃ x, x ∈ X ∧ (∃ p, p ∈ H ∧ R x p) ∧ w = H.chkEmb x := by
  have hR' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => R (f c) (g c) :=
    fun hf hg => DP.comp₂ hR hf hg
  have hd : DP fun c : Fin 1 → V => R (pfst (c 0)) (psnd (c 0)) := hR' (by prove_def) (by prove_def)
  refine ⟨H.sel (sep (prod X ℙ.P) fun z => R (pfst z) (psnd z)), fun w => H.mem_sel.trans ?_⟩
  constructor
  · rintro ⟨x, p, h2, hp, rfl⟩
    obtain ⟨h3, h4⟩ := (mem_sep hd).1 h2
    rw [psnd_opair, pfst_opair] at h4
    exact ⟨x, (opair_mem_prod.1 h3).1, ⟨p, hp, h4⟩, rfl⟩
  · rintro ⟨x, hx, ⟨p, hp, h2⟩, rfl⟩
    refine ⟨x, p, (mem_sep hd).2 ⟨opair_mem_prod.2 ⟨hx, H.mem_P hp⟩, ?_⟩, hp, rfl⟩
    rwa [psnd_opair, pfst_opair]

/-- For each element `u` of the generic ultrapower and each set `X` of `V`, the set of the `x ∈ X`
with `j(x) ∈ u` belongs to `V[G]`. -/
theorem exists_ext_trace (u : (uf G).Ult) (X : V) :
    ∃ g : G.Ext, ∀ w, w ∈ g ↔ ∃ x, x ∈ X ∧ (uf G).j x ∈ u ∧ w = G.chkEmb x := by
  obtain ⟨a, f, ha, hf, rfl⟩ := exists_cl u
  have h1 : ∀ x, (uf G).j x ∈ cl G f ↔ OnLevel G (sUnion a) (sep a fun A => x ∈ app f A) :=
    fun x => by
      have h2 : IsFn (lam a fun _ => x) a := isFn_lam a (F := fun _ => x)
      rw [← cl_const ha x, cl_mem_iff_sep ha h2 hf]
      refine iff_of_eq (congrArg _ (ext fun A => ?_))
      rw [mem_sep (by prove_def), mem_sep (by prove_def)]
      exact and_congr_right fun hA => by rw [app_lam hA]
  obtain ⟨g, hg⟩ := exists_ext_sep G (R := fun x p => p = sep a (fun A => x ∈ app f A) ∧
    sUnion p = sUnion a) (by prove_def) X
  refine ⟨g, fun w => (hg w).trans (exists_congr fun x => and_congr_right fun _ => ?_)⟩
  rw [h1]
  exact and_congr_left fun _ => ⟨fun ⟨p, hp, h2, h3⟩ => ⟨h2 ▸ hp, h2 ▸ h3⟩,
    fun h2 => ⟨_, h2.1, rfl, h2.2⟩⟩

/-- The natural numbers of the generic ultrapower are the images of the natural numbers of `V`. -/
theorem mem_omega_ult_iff {n : (uf G).Ult} :
    n ∈ (omega : (uf G).Ult) ↔ ∃ m, m ∈ (omega : V) ∧ n = (uf G).j m := by
  have h1 : (uf G).j omega = omega :=
    (up_j_iff (P := fun _ c => c 0 = omega) (by prove_up) (uf G) ![omega]).2 rfl
  rw [← h1, ← im_omega, mem_im (ord_mem_Vs h.lim h.omega_mem)]

/-- **The filter of a descending sequence of the ultrapower.** Let `s ∈ M` be a descending sequence
of conditions of `j(ℙ)` in the set `v = j[V_{ρ+1}]`, where `ℙ ∈ V_ρ`, that meets the dense sets in
`v`, and let `s` decide the coherent name `j(τ)` to be the real `z`. The conditions `p` with
`s(n) ≤ j(p)` for some `n` form a `V`-generic filter `K ∈ V[G]`, and the real of `τ` for `K` is
`z`. -/
theorem exists_generic_of_seq_ult {ℙ : ForcingNotion V} {ρ τ : V} {v s z : (uf G).Ult}
    (hρ : IsOrd ρ) (hP : ℙ.P ∈ Vs ρ) (hτ : Coh ℙ.P ℙ.R τ)
    (hv : ∀ u, u ∈ v ↔ ∃ x, x ∈ Vs (succ ρ) ∧ u = (uf G).j x) (hs : IsFunc s omega v)
    (hd : ∀ n, n ∈ (omega : (uf G).Ult) →
      Le ((uf G).j ℙ.P) ((uf G).j ℙ.R) (app s (succ n)) (app s n))
    (hm : ∀ D, D ∈ v → Dns ((uf G).j ℙ.P) ((uf G).j ℙ.R) D → ∃ n, n ∈ (omega : (uf G).Ult) ∧
      ∃ d, d ∈ D ∧ d ∈ v ∧ Le ((uf G).j ℙ.P) ((uf G).j ℙ.R) (app s n) d)
    (hdc : ∀ n, n ∈ (omega : (uf G).Ult) → ∃ m, m ∈ (omega : (uf G).Ult) ∧
      Dec ((uf G).j ℙ.P) ((uf G).j ℙ.R) ((uf G).j τ) n (app z n) (app s m))
    (hz : z ∈ Rl (uf G).Ult) :
    ∃ (K : Generic ℙ) (E : EndEmb K.Ext G.Ext), (∀ x, E (K.chkEmb x) = G.chkEmb x) ∧
      (∀ p, (uf G).j p = app s ∅ → p ∈ K) ∧ rdn (K.chkEmb τ) K.gen ∈ Rl K.Ext ∧
      IsRealOf G (E (rdn (K.chkEmb τ) K.gen)) z := by
  have hpo : IsPoset ((uf G).j ℙ.P) ((uf G).j ℙ.R) :=
    (up_j_iff (P := fun _ c => IsPoset (c 0) (c 1)) (by prove_up) (uf G) ![ℙ.P, ℙ.R]).2 ℙ.isPoset
  have hle : ∀ {p q}, Le ((uf G).j ℙ.P) ((uf G).j ℙ.R) ((uf G).j p) ((uf G).j q) ↔
      Le ℙ.P ℙ.R p q := fun {p q} =>
    up_j_iff (P := fun _ c => Le (c 0) (c 1) (c 2) (c 3)) (by prove_up) (uf G) ![ℙ.P, ℙ.R, p, q]
  have hsX : ∀ n, n ∈ (omega : (uf G).Ult) → ∃ p, app s n = (uf G).j p := fun n hn =>
    ((hv _).1 (hs.app_mem hn)).imp fun _ h => h.2
  have hdesc := fun {n m} => le_of_desc (n := n) (m := m) hpo hd
  let K : Generic ℙ := {
    carrier := {q | ∃ n, n ∈ (omega : (uf G).Ult) ∧
      Le ((uf G).j ℙ.P) ((uf G).j ℙ.R) (app s n) ((uf G).j q)}
    mem_P := fun ⟨n, _, h⟩ => j_mem_j_iff.1 h.2.1
    up := fun ⟨n, hn, h⟩ hpq => ⟨n, hn, hpo.trans h (hle.2 hpq)⟩
    dir := fun ⟨n, hn, h1⟩ ⟨m, hm, h2⟩ => by
      obtain ⟨k, hk, h4, h5⟩ : ∃ k, k ∈ (omega : (uf G).Ult) ∧ n ⊆ k ∧ m ⊆ k := by
        rcases (isOrd_of_mem_omega hn).mem_or_subset (isOrd_of_mem_omega hm) with h | h
        · exact ⟨m, hm, (isOrd_of_mem_omega hm).1 n h, Subset.refl _⟩
        · exact ⟨n, hn, Subset.refl _, h⟩
      have h6 := hdesc hn hk h4
      have h7 := hdesc hm hk h5
      obtain ⟨p, hp⟩ := hsX k hk
      rw [hp] at h6 h7
      exact ⟨p, ⟨k, hk, by rw [hp]; exact hpo.refl h6.1⟩, hle.1 (hpo.trans h6 h1),
        hle.1 (hpo.trans h7 h2)⟩
    meets := fun D hD => by
      have h4 : Dns ℙ.P ℙ.R (D ∩ ℙ.P) := ⟨fun z hz => (mem_inter.1 hz).2, fun p hp => by
        obtain ⟨d, hd, h⟩ := hD p hp; exact ⟨d, mem_inter.2 ⟨hd, h.1⟩, h⟩⟩
      have h5 : D ∩ ℙ.P ∈ Vs (succ ρ) := by
        rw [Vs_succ hρ, mem_power]
        exact fun z hz => isTrans_Vs hρ _ hP _ (mem_inter.1 hz).2
      obtain ⟨n, hn, d, hd, hdv, h⟩ := hm _ ((hv _).2 ⟨_, h5, rfl⟩)
        ((up_j_iff (P := fun _ c => Dns (c 0) (c 1) (c 2)) (by prove_up) (uf G)
          ![ℙ.P, ℙ.R, D ∩ ℙ.P]).2 h4)
      obtain ⟨d, -, rfl⟩ := (hv d).1 hdv
      exact ⟨d, (mem_inter.1 (j_mem_j_iff.1 hd)).1, n, hn, h⟩ }
  have hK : ∀ q, q ∈ K ↔ ∃ n, n ∈ (omega : (uf G).Ult) ∧
      Le ((uf G).j ℙ.P) ((uf G).j ℙ.R) (app s n) ((uf G).j q) := fun q => by rfl
  -- the filter belongs to `V[G]`
  obtain ⟨g, hg⟩ := exists_ext_trace (sep ((uf G).j ℙ.P) fun q => ∃ n, n ∈ (omega : (uf G).Ult) ∧
    Le ((uf G).j ℙ.P) ((uf G).j ℙ.R) (app s n) q) ℙ.P
  have hg' : ∀ q, G.chkEmb q ∈ g ↔ q ∈ K := fun q => by
    rw [hg, hK]
    constructor
    · rintro ⟨x, -, h1, h2⟩
      exact G.chkEmb.inj h2 ▸ (mem_sep (by prove_def)).1 h1 |>.2
    · rintro ⟨n, hn, h1⟩
      exact ⟨q, j_mem_j_iff.1 h1.2.1, (mem_sep (by prove_def)).2 ⟨h1.2.1, n, hn, h1⟩, rfl⟩
  let E : EndEmb K.Ext G.Ext := Generic.evEmb G.chkEmb hg'
  have hE : ∀ x, E (K.chkEmb x) = G.chkEmb x := fun x => Generic.evEmb_chk G.chkEmb hg' x
  -- the values of the real
  have hzf := mem_Rl.1 hz
  have hval : ∀ k, k ∈ (omega : V) → ∃ m q, m ∈ (omega : V) ∧ app z ((uf G).j k) = (uf G).j m ∧
      q ∈ K ∧ opair q (opair k m) ∈ τ := fun k hk => by
    have hk' : (uf G).j k ∈ (omega : (uf G).Ult) := mem_omega_ult_iff.2 ⟨k, hk, rfl⟩
    obtain ⟨m, hm, h5⟩ := mem_omega_ult_iff.1 (hzf.app_mem hk')
    obtain ⟨n, hn, h6⟩ := hdc _ hk'
    obtain ⟨p, hp⟩ := hsX n hn
    rw [h5, hp] at h6
    obtain ⟨q, h7, h8⟩ := (up_j_iff (P := fun _ c => Dec (c 0) (c 1) (c 2) (c 3) (c 4) (c 5))
      (by prove_up) (uf G) ![ℙ.P, ℙ.R, τ, k, m, p]).1 h6
    exact ⟨m, q, hm, h5, (hK q).2 ⟨n, hn, hp ▸ hle.2 h7⟩, h8⟩
  have hr : ∀ k m, k ∈ (omega : V) → m ∈ (omega : V) →
      (opair (K.chkEmb k) (K.chkEmb m) ∈ rdn (K.chkEmb τ) K.gen ↔
        app z ((uf G).j k) = (uf G).j m) := fun k m hk hm => by
    obtain ⟨m', q', hm', h1, hq', h2⟩ := hval k hk
    rw [opair_mem_rdn]
    constructor
    · rintro ⟨-, q, hq₀, h3⟩
      obtain ⟨q, hq, rfl⟩ := K.mem_gen.1 hq₀
      rw [← K.chkEmb_apply, ← K.chkEmb.map_opair, ← K.chkEmb.map_opair, K.chkEmb.mem_iff] at h3
      obtain ⟨r, -, h4, h5⟩ := K.dir hq hq'
      rw [h1, hτ.2 r q q' k m m' h4 h5 h3 h2]
    · intro h3
      obtain rfl := j_eq_j_iff.1 (h1.symm.trans h3)
      refine ⟨⟨K.chkEmb.mem_omega_iff.2 hk, K.chkEmb.mem_omega_iff.2 hm⟩, _,
        K.chk_mem_gen.2 hq', ?_⟩
      rw [← K.chkEmb_apply, ← K.chkEmb.map_opair, ← K.chkEmb.map_opair, K.chkEmb.mem_iff]
      exact h2
  have hrf : IsFunc (rdn (K.chkEmb τ) K.gen) omega omega := by
    refine ⟨fun u hu => ((mem_sep (by prove_def)).1 hu).1, fun u hu => ?_⟩
    obtain ⟨k, hk, rfl⟩ := K.chkEmb.exists_omega hu
    obtain ⟨m, -, hm, h1, -⟩ := hval k hk
    refine ⟨_, (hr k m hk hm).2 h1, fun w hw => ?_⟩
    obtain ⟨m', hm', rfl⟩ := K.chkEmb.exists_omega (opair_mem_rdn.1 hw).1.2
    rw [j_eq_j_iff.1 (h1.symm.trans ((hr k m' hk hm').1 hw))]
  refine ⟨K, E, hE, fun p hp => (hK p).2 ⟨∅, empty_mem_omega, ?_⟩, mem_Rl.2 hrf,
    E.mem_Rl_iff.2 (mem_Rl.2 hrf), hz, fun k m hk hm => ?_⟩
  · rw [hp]; exact hpo.refl (hd _ empty_mem_omega).2.1
  · rw [← hE, ← hE, ← E.map_app, E.eq_iff, ← hr k m hk hm,
      hrf.isFn.opair_mem_iff (K.chkEmb.mem_omega_iff.2 hk)]
    exact eq_comm

end Trace

section Correct

variable {V : Type u} [L.Structure V] [IsZFC V] {δ : V} {θ χ : L.BoundedFormula Empty 2} {c : V}

/-- The formula `θ` with the parameter `c` is **correct for the countable tower** of length `δ`:
for each generic filter `G ⊆ ℚ_{<δ}`, each extension `V[K]` inside `V[G]` by a partial order in
`V_δ`, and each real `r` of `V[K]` that belongs to the generic ultrapower `M`, the model `V[K]`
satisfies `θ(r, c)` if and only if `M` satisfies `θ(r, j(c))`. -/
def TowerCorrect (h : Suits (some omega) δ) (θ : L.BoundedFormula Empty 2) (c : V) : Prop :=
  ∀ (G : Generic (towF (some omega) δ h)) (ℙ : ForcingNotion V) (K : Generic ℙ)
    (E : EndEmb K.Ext G.Ext) (r : K.Ext) (z : (uf G).Ult), ℙ.P ∈ Vs δ → ℙ.R ∈ Vs δ →
    (∀ x, E (K.chkEmb x) = G.chkEmb x) → r ∈ Rl K.Ext → IsRealOf G (E r) z →
    (HoldsAt θ r (K.chkEmb c) ↔ HoldsAt θ z ((uf G).j c))

theorem TowerCorrect.not {h : Suits (some omega) δ} (hθ : TowerCorrect h θ c) :
    TowerCorrect h (∼θ) c := fun G ℙ K E r z hP hR hE hr hz => by
  rw [holdsAt_not, holdsAt_not, hθ G ℙ K E r z hP hR hE hr hz]

/-- If `θ` is correct for the countable tower, then the set of the countable subsets of `V_{ρ+1}`
that are missed by `θ` is not stationary. -/
theorem not_isStat_missN_of_correct [Countable V] {h : Suits (some omega) δ} {ρ : V}
    (hθ : TowerCorrect h θ c) (hρ : IsLim ρ) (hρδ : ρ ∈ δ) :
    ¬ (IsStat (missN θ c ρ) ∧ sUnion (missN θ c ρ) = Vs (succ ρ)) := fun ⟨hst, hU⟩ => by
  have hl := h.lim
  have hsρ : Vs (succ ρ) ∈ Vs δ := Vs_mem_Vs hl (hl.2.2 _ hρδ)
  have hρδ' : Vs ρ ⊆ Vs δ := isTrans_Vs hl.1 _ (Vs_mem_Vs hl hρδ)
  -- the missed sets belong to a generic filter
  have hb : missN θ c ρ ∈ condQ δ := mem_condQ.2 ⟨isTrans_mem_Vs hl (fun x hx =>
    mem_power.2 (mem_missN.1 hx).1) (power_mem_Vs hl hsρ), hst, fun x hx => (mem_missN.1 hx).2.1⟩
  obtain ⟨b, hbt, hU', hpr⟩ := exists_mem_tow_of_mem_condQ h hb
  rw [hU] at hU' hpr
  obtain ⟨G, hG⟩ := exists_generic (towF (some omega) δ h) hbt
  -- the trace of `V_{ρ+1}` is missed in the ultrapower
  have h1 : im G (Vs (succ ρ)) ∈ (uf G).j (missN θ c ρ) := by
    have h2 := (mem_gen_iff_im_mem_j G hbt).1 hG
    have h3 := (up_j_iff (P := fun _ c => ∀ A, A ∈ c 0 → A ∩ c 1 ∈ c 2) (by prove_up) (uf G)
      ![b, Vs (succ ρ), missN θ c ρ]).2 hpr _ h2
    have h4 : im G (sUnion b) ∩ (uf G).j (Vs (succ ρ)) = im G (Vs (succ ρ)) := ext fun u => by
      rw [mem_inter, mem_im (gen_sUnion_mem_Vs hG), mem_im hsρ]
      constructor
      · rintro ⟨⟨x, -, rfl⟩, h5⟩; exact ⟨x, j_mem_j_iff.1 h5, rfl⟩
      · rintro ⟨x, hx, rfl⟩; exact ⟨⟨x, hU' x hx, rfl⟩, j_mem_j_iff.2 hx⟩
    exact h4 ▸ h3
  have h2 : (uf G).j (missN θ c ρ) = missN θ ((uf G).j c) ((uf G).j ρ) :=
    (up_j_iff (P := fun _ d => d 0 = missN θ (d 1) (d 2)) (by prove_up) (uf G)
      ![missN θ c ρ, c, ρ]).2 rfl
  rw [h2] at h1
  obtain ⟨-, -, P, R, τ, s, z, h3⟩ := mem_missN.1 h1
  have hv : ∀ u, u ∈ im G (Vs (succ ρ)) ↔ ∃ x, x ∈ Vs (succ ρ) ∧ u = (uf G).j x :=
    fun u => mem_im hsρ
  obtain ⟨P, -, rfl⟩ := (hv _).1 h3.P_mem.1
  obtain ⟨R, -, rfl⟩ := (hv _).1 h3.R_mem.1
  obtain ⟨τ, -, rfl⟩ := (hv _).1 h3.τ_mem
  obtain ⟨p, -, hp⟩ := (hv _).1 (h3.func.app_mem empty_mem_omega)
  have hVρ : ∀ {x}, (uf G).j x ∈ Vs ((uf G).j ρ) → x ∈ Vs ρ := fun {x} hx =>
    (up_j_iff (P := fun _ c => c 0 ∈ Vs (c 1)) (by prove_up) (uf G) ![x, ρ]).1 hx
  let ℙ : ForcingNotion V := ⟨P, R, (up_j_iff (P := fun _ c => IsPoset (c 0) (c 1)) (by prove_up)
    (uf G) ![P, R]).1 h3.poset⟩
  have hcoh : Coh ℙ.P ℙ.R τ := (up_j_iff (P := fun _ c => Coh (c 0) (c 1) (c 2)) (by prove_up)
    (uf G) ![P, R, τ]).1 h3.coh
  obtain ⟨K, E, hE, hK, hr, hz⟩ := exists_generic_of_seq_ult (ℙ := ℙ) hρ.1 (hVρ h3.P_mem.2) hcoh hv
    h3.func h3.desc h3.meets h3.dec h3.fail.1
  have hfc : FcN θ ℙ.P ℙ.R τ c p := (up_j_iff (P := fun _ d => FcN θ (d 0) (d 1) (d 2) (d 3) (d 4))
    (by prove_up) (uf G) ![P, R, τ, c, p]).1 (by have := h3.forces; rwa [hp] at this)
  exact h3.fail.2 ((hθ G ℙ K E _ z (hρδ' _ (hVρ h3.P_mem.2)) (hρδ' _ (hVρ h3.R_mem.2)) hE hr hz).1
    ((holdsAt_rdn_iff K).2 ⟨p, hK p hp.symm, hfc⟩))

/-- **Trees for the extensions by `Col(ω, <δ)`.** Let `δ` be strongly inaccessible, and let two
trees complement each other in the extensions by all partial orders in `V_δ`. Then they project to
complements in the extensions by `Col(ω, <δ)`: a real of such an extension belongs to an extension
by `Col(ω, <γ)`, for some `γ < δ`. -/
theorem complProj_levyCol_of_isCompl [Countable V] (hδ : IsInacc δ) {A S T γ : V}
    (hc : ∀ ℙ : ForcingNotion V, ℙ.P ∈ Vs δ → ℙ.R ∈ Vs δ → IsCompl ℙ A S T γ) :
    ComplProj (levyCol δ) S T γ := fun H => by
  have hl : IsLim δ := hδ.1.1
  have hω : omega ∈ δ := hδ.2.1
  have hcol : ∀ β, β ∈ δ → IsCompl (levyCol β) A S T γ := fun β hβ =>
    hc _ (colP_mem_Vs hl hω hβ) (colR_mem_Vs hl hω hβ)
  have h0 := hcol ∅ (empty_mem_lim hl)
  refine ext fun y => ⟨fun hy => mem_sdiff.2 ⟨mem_Rl.2 (mem_proj.1 hy).1, fun hy' => ?_⟩,
    fun hy => ?_⟩
  · obtain ⟨x, hx, hx'⟩ := (H.chkEmb.disjoint_proj h0.tree₀ h0.tree₁).1 ⟨y, hy, hy'⟩
    rw [h0.proj₀] at hx
    rw [h0.proj₁] at hx'
    exact (mem_sdiff.1 hx').2 hx
  · obtain ⟨hyR, hy'⟩ := mem_sdiff.1 hy
    have hyf := mem_Rl.1 hyR
    obtain ⟨β, hβ, k, s, -, hs, a, rfl⟩ := H.exists_restrict_of_seq hδ hyf.isFn fun n hn =>
      (H.chkEmb.exists_omega (hyf.app_mem hn)).imp fun _ h => h.2
    have hs' : ∀ q, H.chkEmb q ∈ s ↔ q ∈ k := fun q => (hs _).trans
      ⟨fun ⟨q', h, h'⟩ => H.chkEmb.inj h' ▸ h, fun h => ⟨q, h, rfl⟩⟩
    let E : EndEmb k.Ext H.Ext := Generic.evEmb H.chkEmb hs'
    have hE : ∀ x, E (k.chkEmb x) = H.chkEmb x := fun x => Generic.evEmb_chk H.chkEmb hs' x
    have hE' : ev s (H.chkEmb a) = E (k.val a) := (Generic.evEmb_val H.chkEmb hs' a).symm
    have h1 := hcol β hβ
    rw [hE'] at hy' hyR ⊢
    rw [← hE, ← hE, E.mem_proj_iff (k.chkEmb.isTreeOn h1.tree₁)] at hy'
    rw [← hE, ← hE, E.mem_proj_iff (k.chkEmb.isTreeOn h1.tree₀), h1.generic k]
    exact mem_sdiff.2 ⟨E.mem_Rl_iff.1 hyR, hy'⟩

/-- **The trees of a property that is correct for the countable tower.** -/
theorem exists_trees_of_correct [Countable V] (hδ : IsInacc δ) {h : Suits (some omega) δ}
    (hχ : TowerCorrect h χ c) : ∃ γ S T, IsOrd γ ∧ IsTreeOn S γ ∧ IsTreeOn T γ ∧
      proj S γ = sep (Rl V) (fun r => HoldsAt χ r c) ∧ ComplProj (levyCol δ) S T γ := by
  obtain ⟨S, T, γ, hc⟩ := exists_isCompl_holdsAt_sup (φ := χ) (c := c) h.lim
    (fun ξ hξ => by
      obtain ⟨ρ, hρ, h1, h2, -⟩ := hδ.smallCard.exists_isLim hξ
      exact ⟨ρ, hρ, h1, h2⟩)
    (fun ρ hρ hρl => not_isStat_missN_of_correct hχ hρl hρ)
    (fun ρ hρ hρl => not_isStat_missN_of_correct hχ.not hρl hρ)
  have h1 := complProj_levyCol_of_isCompl hδ hc
  have h0 := empty_mem_lim h.lim
  have h2 := hc (levyCol ∅) (colP_mem_Vs h.lim h.omega_mem h0) (colR_mem_Vs h.lim h.omega_mem h0)
  exact ⟨γ, S, T, h2.isOrd, h2.tree₀, h2.tree₁, h2.proj₀, h1⟩

end Correct

end Larson2012
