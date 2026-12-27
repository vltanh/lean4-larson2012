module

public import Larson2012.Basic.ChangModel.Comparison
public import Larson2012.Factoring.Factoring
public import Larson2012.Wellfoundedness.CollapseMap
public import Larson2012.Wellfoundedness.Closure
public import SetModel.HODWoodin.ConeExtender

/-!
# The Chang model of an extension by the countable tower

Let `δ` be a Woodin cardinal, let `G` be a generic filter on the countable tower `ℚ_{<δ}`, and let
`π` be the collapse of `Ult(V, G)` onto a transitive class `M` of `V[G]`.

* `IsCollOf.exists_ord`: the class `M` contains the ordinals of `V[G]`.
* `IsCollOf.exists_graph`: the restriction of `π ∘ j` to a set of `V` belongs to `V[G]`.
* `changJ`: the restriction of `j` to the Chang model of `V`, as an elementary embedding into the
  Chang model of `Ult(V, G)`.
* `exists_sameSeq_tower`: `M` and `V[G]` have the same `ω`-sequences of ordinals.
* `isOmega1_chk_tower`: the cardinal `δ` is the `ω₁` of `V[G]`.
* `exists_isGen_tower`: if `δ` is a limit of Woodin cardinals, then `G ∩ ℚ_{<β}` is `V`-generic for
  unboundedly many Woodin cardinals `β < δ`.
* `collapseLike_tower`: it follows that `V[G]` looks like an extension of `V` by `Col(ω, <δ)`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] {o : Option V} {α δ : V}

section Collapse

variable {h : Suits o α} {G : Generic (towF o α h)} {π : (uf G).Ult → G.Ext}

theorem IsCollOf.isOrd_j (hπ : IsCollOf G π) {ξ : V} (hξ : IsOrd ξ) : IsOrd (π ((uf G).j ξ)) :=
  hπ.emb.isOrd_iff.2 ((up_j_iff (P := fun _ c => IsOrd (c 0)) (by prove_up) (uf G) ![ξ]).2 hξ)

/-- For an ordinal `ξ` of `V`, the ordinal `π (j ξ)` is at least `ξ`: a least counterexample exists
in `V[G]`, because the restriction of `π ∘ j` to a set of `V` belongs to `V[G]`. -/
theorem IsCollOf.subset_j (hπ : IsCollOf G π) {ξ : V} (hξ : IsOrd ξ) :
    G.chkEmb ξ ⊆ π ((uf G).j ξ) := by
  obtain ⟨a, ha⟩ := G.exists_mem
  have hF : DT fun c : Fin 1 → V => lam a fun _ => c 0 := by prove_def
  obtain ⟨g, hg⟩ := hπ.amenable (repl (succ ξ) fun t => lam a fun _ => t)
  have h1 : ∀ t, t ∈ succ ξ → ∀ y, opair (G.chkEmb (lam a fun _ => t)) y ∈ g ↔
      y = π ((uf G).j t) := fun t ht y => by
    rw [← cl_const ha]
    exact hg _ ((mem_repl hF).2 ⟨t, ht, rfl⟩) ⟨a, ha, isFn_lam a⟩ y
  let F := lam (succ ξ) fun t => lam a fun _ => t
  let B : G.Ext := sep (G.chkEmb (succ ξ)) fun t =>
    ∃ y, opair (app (G.chkEmb F) t) y ∈ g ∧ ¬ t ⊆ y
  have hB : ∀ t, t ∈ succ ξ → (G.chkEmb t ∈ B ↔ ¬ G.chkEmb t ⊆ π ((uf G).j t)) := fun t ht => by
    rw [mem_sep, ← G.chkEmb.map_app, app_lam ht hF, and_iff_right (G.chkEmb.mem_iff.2 ht)]
    exact ⟨fun ⟨y, h2, h3⟩ => (h1 t ht y).1 h2 ▸ h3, fun h2 => ⟨_, (h1 t ht _).2 rfl, h2⟩⟩
  by_contra h2
  obtain ⟨u, hu, h3⟩ := exists_disjoint (nonempty_iff.2 ⟨_, (hB ξ (mem_succ.2 (.inr rfl))).2 h2⟩)
  obtain ⟨t, ht, rfl⟩ := G.chkEmb.mem_map.1 ((mem_sep).1 hu).1
  have htO := hξ.succ.mem ht
  refine (hB t ht).1 hu fun z hz => ?_
  obtain ⟨s, hs, rfl⟩ := G.chkEmb.mem_map.1 hz
  have hsξ := hξ.succ.trans hs ht
  have h4 : G.chkEmb s ⊆ π ((uf G).j s) := by
    by_contra h5; exact h3 _ hz ((hB s hsξ).2 h5)
  have h5 : π ((uf G).j s) ∈ π ((uf G).j t) := (hπ.mem_iff _ _).2 (j_mem_j_iff.2 hs)
  have hsO := htO.mem hs
  rcases ((G.chkEmb.isOrd_iff.2 hsO).subset_iff (hπ.isOrd_j hsO)).1 h4 with h6 | h6
  · exact (hπ.isOrd_j htO).trans h6 h5
  · exact h6 ▸ h5

/-- The transitive collapse of the generic ultrapower contains the ordinals of `V[G]`. -/
theorem IsCollOf.exists_ord (hπ : IsCollOf G π) {β : G.Ext} (hβ : IsOrd β) : ∃ u, π u = β := by
  obtain ⟨b, rfl⟩ := G.exists_eq_chk_of_isOrd hβ
  have hb := G.chkEmb.isOrd_iff.1 hβ
  rcases (hβ.subset_iff (hπ.isOrd_j hb)).1 (hπ.subset_j hb) with h2 | h2
  · obtain ⟨u, hu⟩ := hπ.trans _ _ h2; exact ⟨u, hu.symm⟩
  · exact ⟨_, h2.symm⟩

/-- The restriction of `π ∘ j` to a set of `V` belongs to `V[G]`. -/
theorem IsCollOf.exists_graph (hπ : IsCollOf G π) (x : V) : ∃ f : G.Ext, ∀ z, z ∈ f ↔
    ∃ y, y ∈ x ∧ z = opair (G.chkEmb y) (π ((uf G).j y)) := by
  obtain ⟨a, ha⟩ := G.exists_mem
  have hF : DT fun c : Fin 1 → V => lam a fun _ => c 0 := by prove_def
  obtain ⟨g, hg⟩ := hπ.amenable (repl x fun t => lam a fun _ => t)
  let F := lam x fun t => lam a fun _ => t
  have h1 : ∀ t, t ∈ x → ∀ y, opair (app (G.chkEmb F) (G.chkEmb t)) y ∈ g ↔
      y = π ((uf G).j t) := fun t ht y => by
    rw [← G.chkEmb.map_app, app_lam ht hF, ← cl_const ha]
    exact hg _ ((mem_repl hF).2 ⟨t, ht, rfl⟩) ⟨a, ha, isFn_lam a⟩ y
  refine ⟨sep (prod (G.chkEmb x) (ran g)) fun w => opair (app (G.chkEmb F) (pfst w)) (psnd w) ∈ g,
    fun z => ⟨fun hz => ?_, fun ⟨y, hy, hz⟩ => ?_⟩⟩
  · obtain ⟨h2, h3⟩ := (mem_sep).1 hz
    obtain ⟨t, y, ht, -, rfl⟩ := mem_prod.1 h2
    obtain ⟨t, ht', rfl⟩ := G.chkEmb.mem_map.1 ht
    rw [pfst_opair, psnd_opair] at h3
    exact ⟨t, ht', by rw [(h1 t ht' y).1 h3]⟩
  · subst hz
    have h2 := (h1 y hy _).2 rfl
    refine (mem_sep).2 ⟨opair_mem_prod.2 ⟨G.chkEmb.mem_iff.2 hy, mem_ran.2 ⟨_, h2⟩⟩, ?_⟩
    rwa [pfst_opair, psnd_opair]

end Collapse

/-- The elementary embedding of the Chang model of `V` in the Chang model of `Ult(V, G)` that is the
restriction of `j`. -/
noncomputable def changJ {h : Suits o α} (G : Generic (towF o α h)) :
    Chang V ↪ₑ[L] Chang (uf G).Ult :=
  elemOf (fun x => ⟨(uf G).j x.1, (up_j_iff (P := fun _ c => InChang (c 0)) (by prove_up) (uf G)
    ![x.1]).2 x.2⟩) fun n φ x => by
      have hφ : UP.{u} fun N (d : Fin n → N) => φ.Realize Empty.elim d := ⟨φ, fun _ _ => Iff.rfl⟩
      have h1 := up_j_iff (P := fun M (c : Fin n → M) => relP (InChang (V := M))
        (fun N d => φ.Realize Empty.elim d) c) (UP.relP_Chang hφ fun i => .var i) (uf G)
        fun i => (x i).1
      rwa [SetModel.relP_iff (fun i => (⟨(uf G).j (x i).1, _⟩ : Chang (uf G).Ult)) fun _ => rfl,
        SetModel.relP_iff x fun _ => rfl] at h1

@[simp] theorem changJ_val {h : Suits o α} (G : Generic (towF o α h)) (x : Chang V) :
    (changJ G x : (uf G).Ult) = (uf G).j x := rfl

section Tower

variable {h : Suits (some omega) δ}

/-- **Theorem 6.2**, first claim of the proof (`thm:6.2-ult`), in terms of sequences: for a Woodin
cardinal `δ` and a generic filter `G` on `ℚ_{<δ}`, the generic ultrapower and `V[G]` have the same
`ω`-sequences of ordinals. So they have the same Chang model. The collapse maps `j(ω₁)` to `δ`. -/
theorem exists_sameSeq_tower (hδ : IsWoodin δ) (G : Generic (towF (some omega) δ h)) :
    ∃ (π : (uf G).Ult → G.Ext) (hπ : IsCollOf G π), π ((uf G).j (csucc omega)) = G.chkEmb δ ∧
      SameSeq hπ.emb (EndEmb.id G.Ext) := by
  obtain ⟨-, π, hπ, h1, h2, -⟩ := exercise3_13_closed hδ hδ.1.2.1 G
  refine ⟨π, hπ, h1, fun a ha => hπ.exists_ord ha, fun a _ => ⟨a, rfl⟩, fun β s _ _ => ⟨_, rfl⟩,
    fun β s hβ hs => ?_⟩
  obtain ⟨u, hu⟩ := h2 omega hδ.1.2.1 s (by rw [G.chkEmb.map_omega]; exact hs.isFn) fun y hy => by
    obtain ⟨n, hn⟩ := mem_ran.1 hy
    obtain ⟨u, hu⟩ := hπ.exists_ord (hβ.mem (opair_mem_prod.1 (hs.1 _ hn)).2)
    exact ⟨u, hu.symm⟩
  exact ⟨u, hu.symm⟩

/-- **The cardinal `δ` is the `ω₁` of `V[G]`.** A surjection of `ω` onto an ordinal is an
`ω`-sequence of ordinals, so that `V[G]` has the same countable ordinals as `Ult(V, G)`. -/
theorem isOmega1_chk_tower (hδ : IsWoodin δ) (G : Generic (towF (some omega) δ h)) :
    IsOmega1 (G.chkEmb δ) := by
  obtain ⟨π, hπ, h1, h2⟩ := exists_sameSeq_tower hδ G
  have h3 : IsOmega1 ((uf G).j (csucc omega)) :=
    (up_j_iff (P := fun _ c => IsOmega1 (c 0)) (by prove_up) (uf G) ![csucc omega]).2 isOmega1_csucc
  have h4 : π omega = omega := hπ.emb.map_omega
  rw [← h1]
  refine ⟨hπ.emb.isOrd_iff.2 h3.1, fun β => ⟨fun hβ => ?_, fun ⟨hβ, hβω⟩ => ?_⟩⟩
  · obtain ⟨b, hb, rfl⟩ := hπ.emb.mem_map.1 hβ
    obtain ⟨h5, h6⟩ := (h3.2 b).1 hb
    exact ⟨hπ.emb.isOrd_iff.2 h5, by have := hπ.emb.leC h6; rwa [hπ.emb.map_omega] at this⟩
  · obtain ⟨b, rfl⟩ := hπ.exists_ord hβ
    have hb : IsOrd b := hπ.emb.isOrd_iff.1 hβ
    refine (hπ.mem_iff _ _).2 ((h3.2 b).2 ⟨hb, ?_⟩)
    by_cases h5 : b = ∅
    · rw [h5]; exact leC_of_subset fun _ h => (notMem_empty _ h).elim
    · obtain ⟨f, h6, h7⟩ := exists_onto_of_leC (X := π b) (fun h6 => h5 (hπ.emb.eq_iff.1 (h6.trans
          hπ.emb.map_empty.symm))) (Subset.refl _) hβω
      obtain ⟨t, ht⟩ := h2.right (π b) (lam omega (app f)) hβ
        ((isFn_lam _).isFunc fun n hn => by rw [app_lam hn]; exact h6 n hn)
      refine leC_of_surj_ord isOrd_omega (F := app t) fun x hx => ?_
      obtain ⟨n, hn, h8⟩ := h7 _ ((hπ.mem_iff _ _).2 hx)
      obtain ⟨n, hn', rfl⟩ := hπ.emb.exists_omega hn
      refine ⟨n, hn', hπ.injective ?_⟩
      have h9 := hπ.emb.map_app t n
      rw [ht] at h9
      exact h9.trans ((app_lam hn).trans h8)

/-- **Unboundedly many factors.** Let `δ` be a limit of Woodin cardinals. For every `ρ < δ` there is
a Woodin cardinal `β` with `ρ < β < δ` such that `G ∩ ℚ_{<β}` is `V`-generic for `ℚ_{<β}`. By
Lemma 5.1 the self-generic submodels of `V_{β+1}` form a condition that is compatible with every
element of `ℚ_{<β}`, and Remark 5.2 applies. -/
theorem exists_isGen_tower (hδ : ∀ α, α ∈ δ → ∃ β, α ∈ β ∧ β ∈ δ ∧ IsWoodin β)
    (G : Generic (towF (some omega) δ h)) {ρ : V} (hρ : ρ ∈ δ) :
    ∃ β, ρ ∈ β ∧ β ∈ δ ∧ IsWoodin β ∧ IsGen (tow (some omega) β) (towerRel (tow (some omega) β))
      {d | d ∈ G ∧ d ∈ tow (some omega) β} := by
  obtain ⟨p, hp⟩ := G.exists_mem
  obtain ⟨c, hc, -, β, hβ, hρβ, hβW, h1, h2⟩ := gen_dense hp
    (D := fun c => ∃ β, β ∈ δ ∧ ρ ∈ β ∧ IsWoodin β ∧
      c ⊆ selfGen (some omega) β ∩ pkEq (Vs (succ β)) omega ∧ sUnion c = Vs (succ β))
    (fun b hb _ => by
      have hbδ := (mem_tow.1 hb).1
      have hO := h.lim.1
      obtain ⟨β, h1, hβ, hβW⟩ := hδ (ρ ∪ succ (rk b))
        (hO.union_mem hρ (h.lim.2.2 _ ((mem_Vs hO).1 hbδ)))
      have hβO := hO.mem hβ
      have hbβ : b ∈ Vs β := (mem_Vs hβO).2 (hβO.trans (mem_succ.2 (.inr rfl))
        ((hO.mem (h.lim.2.2 _ ((mem_Vs hO).1 hbδ))).mem_of_subset_of_mem hβO
          (fun z hz => mem_union.2 (.inr hz)) h1))
      have hZ : Vs (succ β) ∈ Vs δ := Vs_mem_Vs h.lim (h.lim.2.2 _ hβ)
      have hbU := (mem_tow.1 hb).2
      have h3 := (lemma5_1_stat hβW).2 b (mem_tow.2 ⟨hbβ, hbU⟩)
      have h4 : IsStatIn (pkEq (Vs (succ β)) omega) (Vs (succ β))
          (sep (selfGen (some omega) β ∩ pkEq (Vs (succ β)) omega) fun X => X ∩ sUnion b ∈ b) := by
        obtain ⟨h4, -, h5⟩ := isStatIn_iff.1 h3
        refine isStatIn_iff.2 ⟨h4, fun X hX => mem_power.2
          (mem_pkEq.1 (mem_inter.1 ((mem_sep).1 hX).1).2).1, fun f hf => ?_⟩
        obtain ⟨A, hA, h6, h7⟩ := h5 f hf
        obtain ⟨h8, -, h9⟩ := (mem_sep).1 hA
        exact ⟨A, (mem_sep).2 ⟨mem_inter.2 ⟨h8, h6⟩, h9⟩, h6, h7⟩
      obtain ⟨h5, h6⟩ := mem_tow_of_isStatIn h.lim hZ
        (fun X hX => (mem_inter.1 ((mem_sep).1 hX).1).2) h4
      refine ⟨_, h5, ⟨?_, fun X hX => ((mem_sep).1 hX).2⟩, β, hβ,
        (hO.mem hρ).mem_of_subset_of_mem hβO (fun z hz => mem_union.2 (.inl hz)) h1, hβW,
        fun X hX => ((mem_sep).1 hX).1, h6⟩
      rw [h6]
      exact fun z hz => Vs_subset_succ hβO z
        (isTrans_Vs hβO _ (sUnion_mem_Vs hβW.1.1.1 hbβ) z hz)) (by prove_def)
  refine ⟨β, hρβ, hβ, hβW, (remark5_2 hβW hβ G).1 (gen_mono hc h1 fun X hX => ?_).1⟩
  rw [h2]; exact (mem_inter.1 hX).2

/-- **The extension by the countable tower looks like an extension by `Col(ω, <δ)`**, for a Woodin
limit `δ` of Woodin cardinals. Countably many conditions of `G` decide the values of an
`ω`-sequence of elements of `V`. They belong to `ℚ_{<β}` for some Woodin cardinal `β < δ` such that
`G ∩ ℚ_{<β}` is `V`-generic, because `δ` is the `ω₁` of `V[G]`. -/
theorem collapseLike_tower (hδ : IsWoodin δ)
    (hδ' : ∀ α, α ∈ δ → ∃ β, α ∈ β ∧ β ∈ δ ∧ IsWoodin β)
    (G : Generic (towF (some omega) δ h)) : CollapseLike G.chkEmb δ := by
  have hω₁ := isOmega1_chk_tower hδ G
  have hO := h.lim.1
  refine ⟨hδ.1, fun F hF hFv => ?_, hω₁, fun a ha =>
    let ⟨b, hb⟩ := G.exists_eq_chk_of_isOrd ha; ⟨b, hb.symm⟩⟩
  obtain ⟨Q, hQ, hQ1, -⟩ := G.exists_decides F
  have hQd : ∀ {n : ℕ} {f g h : (Fin n → V) → V},
      DT f → DT g → DT h → DP fun c => Q (f c) (g c) (h c) :=
    fun hf hg hh => DP.comp₃ hQ hf hg hh
  obtain ⟨ζ, hζ⟩ := G.exists_eq_chk_of_isOrd (isOrd_rk (repl omega (app F)))
  have hζO : IsOrd ζ := G.chkEmb.isOrd_iff.1 (hζ ▸ isOrd_rk _)
  let T : V := sep (prod (prod omega (Vs ζ)) (tow (some omega) δ)) fun w =>
    Q (psnd w) (pfst (pfst w)) (psnd (pfst w))
  have hT : ∀ q n v, opair (opair n v) q ∈ T ↔
      ((n ∈ (omega : V) ∧ v ∈ Vs ζ) ∧ q ∈ tow (some omega) δ) ∧ Q q n v := fun q n v => by
    rw [show opair (opair n v) q ∈ T ↔ _ from mem_sep, opair_mem_prod, opair_mem_prod]
    simp only [pfst_opair, psnd_opair]
  obtain ⟨f, -, hf⟩ := exists_fn_of_leC_ord hω₁.1 (.refl _)
    (R := fun n ξ => ∃ q, q ∈ G.gen ∧ rk q = ξ ∧
      ∃ v, opair (opair n v) q ∈ G.chkEmb T) omega fun n hn => by
    obtain ⟨n, hn', rfl⟩ := G.chkEmb.exists_omega hn
    obtain ⟨v, hv⟩ := hFv _ hn
    obtain ⟨q, hq, h1⟩ := (hQ1 n v).2 hv
    refine ⟨_, ?_, G.chkEmb q, G.chk_mem_gen.2 hq, rfl, G.chkEmb v, ?_⟩
    · rw [← G.chkEmb.map_rk, G.chkEmb.mem_iff]; exact (mem_Vs hO).1 (gen_mem_Vs hq)
    · rw [← G.chkEmb.map_opair, ← G.chkEmb.map_opair, G.chkEmb.mem_iff, hT]
      refine ⟨⟨⟨hn', (mem_Vs hζO).2 ?_⟩, G.mem_P hq⟩, h1⟩
      have h2 := rk_mem (mem_repl_of_mem (F := app F) hn)
      rwa [hv, ← hζ, ← G.chkEmb.map_rk, G.chkEmb.mem_iff] at h2
  obtain ⟨ρ, hρ, h1⟩ := hω₁.smallCard.bounded (hω₁.sizeLt_iff.2 (.refl omega)) (F := app f)
    (by prove_def) fun n hn => (hf n hn).1
  obtain ⟨ρ, hρ', rfl⟩ := G.chkEmb.mem_map.1 hρ
  obtain ⟨β, hρβ, hβ, hβW, hgen⟩ := exists_isGen_tower hδ' G hρ'
  have hβO := hO.mem hβ
  have h2 : Suits (some omega) β :=
    suits_some_of_isInacc hβW.1 isCard_omega (Subset.refl _) hβW.1.2.1
  let k : Generic (towF (some omega) β h2) := hgen.generic
  have hk : ∀ q, q ∈ k ↔ q ∈ G ∧ q ∈ tow (some omega) β := fun q => Iff.rfl
  have hs : ∀ x, x ∈ G.gen ∩ G.chkEmb (tow (some omega) β) ↔ ∃ q, q ∈ k ∧ x = G.chkEmb q :=
    fun x => by
      rw [mem_inter]
      constructor
      · rintro ⟨h3, h4⟩
        obtain ⟨q, hq, rfl⟩ := G.chkEmb.mem_map.1 h4
        exact ⟨q, (hk q).2 ⟨G.chk_mem_gen.1 h3, hq⟩, rfl⟩
      · rintro ⟨q, hq, rfl⟩
        exact ⟨G.chk_mem_gen.2 ((hk q).1 hq).1, G.chkEmb.mem_iff.2 ((hk q).1 hq).2⟩
  refine ⟨towF (some omega) β h2, isTrans_mem_Vs h.lim (fun q hq => (mem_tow.1 hq).1)
    (Vs_mem_Vs h.lim hβ), k, _, hs, G.exists_name_of_decides k (fun q hq => ((hk q).1 hq).1) hF hQ
    (fun n v => (hQ1 n v).1) (fun n hn => ?_) hs⟩
  obtain ⟨-, q', hq', h3, v', h4⟩ := hf _ (G.chkEmb.mem_omega_iff.2 hn)
  obtain ⟨w, hw, h5⟩ := G.chkEmb.mem_map.1 h4
  obtain ⟨m, v, q, rfl⟩ : ∃ m v q, w = opair (opair m v) q := by
    obtain ⟨x, q, hx, -, rfl⟩ := mem_prod.1 ((mem_sep).1 hw).1
    obtain ⟨m, v, -, -, rfl⟩ := mem_prod.1 hx
    exact ⟨m, v, q, rfl⟩
  rw [G.chkEmb.map_opair, G.chkEmb.map_opair, opair_inj, opair_inj] at h5
  obtain ⟨⟨h6, rfl⟩, rfl⟩ := h5
  obtain rfl := G.chkEmb.inj h6
  have h7 := G.chk_mem_gen.1 hq'
  refine ⟨q, (hk q).2 ⟨h7, mem_tow.2 ⟨(mem_Vs hβO).2 (hβO.trans ?_ hρβ),
    (mem_tow.1 (gen_mem_tow h7)).2⟩⟩, v, ((hT _ _ _).1 hw).2⟩
  have h8 := h1 _ (G.chkEmb.mem_omega_iff.2 hn)
  rwa [← h3, ← G.chkEmb.map_rk, G.chkEmb.mem_iff] at h8

end Tower

end Larson2012
