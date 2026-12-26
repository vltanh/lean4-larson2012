module

public import Larson2012.Wellfoundedness.ExistsCollapse

/-!
# Sequences and subsets in the collapse of a closed generic ultrapower

Let `π` be the Mostowski collapse of `Ult(V, G)` onto the transitive class `M` of `V[G]`, and
suppose that `Ult(V, G)` is closed under sequences of length `γ`.

* `IsCollOf.exists_eq_of_isFn`: every function of `V[G]` from `γ` to `M` belongs to `M`.
* `IsCollOf.exists_eq_of_subset`: every subset in `V[G]` of a set of `M` that has size at most `γ`
  in `M` belongs to `M`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] {o : Option V} {α γ : V} {h : Suits o α}
  {G : Generic (towF o α h)} {π : (uf G).Ult → G.Ext}

/-- The elements of `j(N)` are represented by functions with values in `N`. -/
theorem exists_repr_of_mem_j {N : V} {u : (uf G).Ult} (hu : u ∈ (uf G).j N) :
    ∃ f, f ∈ fnS (tow o α) N ∧ (∃ a, a ∈ G ∧ IsFn f a) ∧ u = cl G f := by
  obtain ⟨a, f', ha, hf', rfl⟩ := exists_cl u
  rw [← cl_const ha, cl_mem_iff ha ha hf' (isFn_lam a)] at hu
  obtain ⟨c, hc, hca, -, h1⟩ := hu
  refine ⟨lam c fun A => app f' (A ∩ sUnion a), mem_fnS.2 ?_, ⟨c, hc, isFn_lam c⟩,
    (cl_lift ha hf' hc hca).symm⟩
  rw [(isFn_lam c).dom_eq]
  refine ⟨gen_mem_tow hc, isFn_lam c, fun A hA => ?_⟩
  have h2 := h1 A hA
  rw [app_lam (hca.2 A hA)] at h2
  rwa [app_lam hA]

/-- The restriction of the embedding `V → M` to a set of `V` belongs to `V[G]`. -/
theorem IsCollOf.exists_jmap (hπ : IsCollOf G π) (S : V) :
    ∃ c : G.Ext, IsFn c (G.chkEmb S) ∧ ∀ x, x ∈ S → app c (G.chkEmb x) = π ((uf G).j x) := by
  let i := G.chkEmb
  obtain ⟨a, ha⟩ := G.exists_mem
  have hF : DT fun c : Fin 1 → V => lam a fun _ => c 0 := by prove_def
  obtain ⟨g, hg⟩ := hπ.amenable (repl S fun x => lam a fun _ => x)
  have h1 : ∀ x, x ∈ S → ∀ y, opair (lam (i a) fun _ => i x) y ∈ g ↔ y = π ((uf G).j x) :=
    fun x hx y => by
      rw [← i.map_lam (F := fun _ => x) (fun _ _ => rfl), ← cl_const ha x]
      exact hg _ ((mem_repl hF).2 ⟨x, hx, rfl⟩) ⟨a, ha, isFn_lam a⟩ y
  obtain ⟨c, hc, hc'⟩ := exists_fn (R := fun x y => opair (lam (i a) fun _ => x) y ∈ g) (i S)
    fun x' hx' => by
      obtain ⟨x, hx, rfl⟩ := i.mem_map.1 hx'
      exact ⟨_, (h1 x hx _).2 rfl⟩
  exact ⟨c, hc, fun x hx => (h1 x hx _).1 (hc' _ (i.mem_iff.2 hx))⟩

/-- The collapse maps the element of the ultrapower that represents an ordinal `α` to `α`. -/
theorem IsCollOf.map_isOrdOf (hπ : IsCollOf G π) {u : (uf G).Ult} (hu : IsOrdOf G u α) :
    π u = G.chkEmb α := ext fun z => by
  rw [G.chkEmb.mem_map]
  constructor
  · intro hz
    obtain ⟨v, rfl⟩ := hπ.trans _ _ hz
    obtain ⟨γ, hγ, rfl⟩ := (hu v).1 ((hπ.mem_iff _ _).1 hz)
    exact ⟨γ, hγ, hπ.map_wf (ord_mem_Vs h.lim hγ)⟩
  · rintro ⟨γ, hγ, rfl⟩
    rw [← hπ.map_wf (ord_mem_Vs h.lim hγ), hπ.mem_iff]
    exact (hu _).2 ⟨γ, hγ, rfl⟩

/-- The ordinals of the collapse reach the ordinals of `V`: `β ≤ j(β)`. -/
theorem IsCollOf.chk_subset (hπ : IsCollOf G π) {β : V} (hβ : IsOrd β) :
    G.chkEmb β ⊆ π ((uf G).j β) := by
  let i := G.chkEmb
  obtain ⟨c, -, hc⟩ := hπ.exists_jmap (succ β)
  by_contra hcon
  obtain ⟨x, hx, hxy, hmin⟩ := exists_minimal (x := i (succ β)) (P := fun x => ¬ x ⊆ app c x)
    ⟨i β, i.mem_iff.2 (by simp), by rwa [hc β (by simp)]⟩
  obtain ⟨γ, hγ, rfl⟩ := i.mem_map.1 hx
  rw [hc γ hγ] at hxy
  refine hxy fun z hz => ?_
  obtain ⟨ξ, hξ, rfl⟩ := i.mem_map.1 hz
  have hγO := hβ.succ.mem hγ
  have hξβ := hβ.succ.trans hξ hγ
  have h1 : i ξ ⊆ π ((uf G).j ξ) := by
    by_contra h2
    exact hmin _ hz (i.mem_iff.2 hξβ) (by rwa [hc ξ hξβ])
  have h2 : IsOrd ((uf G).j γ) :=
    (up_j_iff (P := fun _ c => IsOrd (c 0)) (by prove_up) (uf G) ![γ]).2 hγO
  exact (i.isOrd_iff.2 (hγO.mem hξ)).mem_of_subset_of_mem (hπ.emb.isOrd_iff.2 h2) h1
    ((hπ.mem_iff _ _).2 (j_mem_j_iff.2 hξ))

/-- If the generic ultrapower is closed under sequences of length `γ`, then its transitive collapse
`M` contains the functions of `V[G]` from `γ` to `M`. In `V[G]` the values of such a function have
representatives in one set of `V`, by the axiom of choice. -/
theorem IsCollOf.exists_eq_of_isFn (hπ : IsCollOf G π) (hc : ClosedUnderSeq G γ) (hγ : γ ∈ α)
    {s : G.Ext} (hs : IsFn s (G.chkEmb γ)) (hv : ∀ y, y ∈ ran s → ∃ u, y = π u) :
    ∃ u, s = π u := by
  let i := G.chkEmb
  let e := hπ.emb
  have hv' : ∀ ξ, ξ ∈ i γ → ∃ u, app s ξ = π u := fun ξ hξ =>
    hv _ (mem_ran.2 ⟨ξ, hs.opair_app_mem hξ⟩)
  -- the values have representatives in one set
  obtain ⟨S, hS⟩ : ∃ S : V, ∀ ξ, ξ ∈ i γ → ∃ f, f ∈ S ∧ (∃ a, a ∈ G ∧ IsFn f a) ∧
      app s ξ = π (cl G f) := by
    obtain ⟨β, hβ⟩ := G.exists_eq_chk_of_isOrd (isOrd_rk (ran s)).succ
    have hβO : IsOrd β := i.isOrd_iff.1 (by rw [hβ]; exact (isOrd_rk _).succ)
    have hjO : IsOrd ((uf G).j (succ β)) :=
      (up_j_iff (P := fun _ c => IsOrd (c 0)) (by prove_up) (uf G) ![succ β]).2 hβO.succ
    have hjV : (uf G).j (Vs (succ β)) = Vs ((uf G).j (succ β)) :=
      (up_j_iff (P := fun _ c => c 0 = Vs (c 1)) (by prove_up) (uf G) ![Vs (succ β), succ β]).2 rfl
    refine ⟨fnS (tow o α) (Vs (succ β)), fun ξ hξ => ?_⟩
    obtain ⟨u, hu⟩ := hv' ξ hξ
    have h1 : rk (app s ξ) ∈ i (succ β) := by
      rw [i.map_succ, hβ]
      exact mem_succ.2 (.inl (mem_succ.2 (.inl (rk_mem (mem_ran.2 ⟨ξ, hs.opair_app_mem hξ⟩)))))
    have h2 : rk u ∈ (uf G).j (succ β) := by
      have h3 := hπ.chk_subset hβO.succ _ h1
      rw [hu] at h3
      exact e.mem_iff.1 ((e.map_rk u).symm ▸ h3 : e (rk u) ∈ π ((uf G).j (succ β)))
    have h3 : u ∈ (uf G).j (Vs (succ β)) := hjV ▸ (mem_Vs hjO).2 h2
    obtain ⟨f, hf, hfa, rfl⟩ := exists_repr_of_mem_j h3
    exact ⟨f, hf, hfa, hu⟩
  obtain ⟨c, hc'⟩ := hπ.amenable S
  obtain ⟨F, hF, hF'⟩ := exists_fn (R := fun ξ φ => φ ∈ i S ∧ (∃ a, a ∈ G.gen ∧ IsFn φ a) ∧
      opair φ (app s ξ) ∈ c) (i γ) fun ξ hξ => by
    obtain ⟨f, hf, ⟨a, ha, hfa⟩, h1⟩ := hS ξ hξ
    exact ⟨i f, i.mem_iff.2 hf, ⟨i a, G.chk_mem_gen.2 ha, i.isFn_iff.2 hfa⟩,
      (hc' f hf ⟨a, ha, hfa⟩ _).2 h1⟩
  have h1 : ∀ ξ, ∃ f, ξ ∈ γ → app F (i ξ) = i f ∧ (∃ a, a ∈ G ∧ IsFn f a) ∧
      app s (i ξ) = π (cl G f) := fun ξ => by
    by_cases hξ : ξ ∈ γ
    · obtain ⟨h2, ⟨a, ha, h3⟩, h4⟩ := hF' (i ξ) (i.mem_iff.2 hξ)
      obtain ⟨f, hf, h5⟩ := i.mem_map.1 h2
      obtain ⟨a, haG, rfl⟩ := G.mem_gen.1 ha
      rw [h5] at h3 h4
      have h6 : ∃ a, a ∈ G ∧ IsFn f a := ⟨a, haG, i.isFn_iff.1 h3⟩
      exact ⟨f, fun _ => ⟨h5, h6, (hc' f hf h6 _).1 h4⟩⟩
    · exact ⟨∅, fun h' => (hξ h').elim⟩
  choose r hr using h1
  obtain ⟨g, hg, h2⟩ := hc F r hF (fun ξ hξ => (hr ξ hξ).1) fun ξ hξ => (hr ξ hξ).2.1
  have hγV : γ ∈ Vs α := ord_mem_Vs h.lim hγ
  have h3 : IsFn (π g) (i γ) := by
    rw [← hπ.map_wf hγV]; exact e.isFn_iff.2 hg
  refine ⟨g, hs.ext h3 fun ξ hξ => ?_⟩
  obtain ⟨ζ, hζ, rfl⟩ := i.mem_map.1 hξ
  rw [(hr ζ hζ).2.2, ← h2 ζ hζ, ← hπ.map_wf (h.mem_Vs_of_mem hζ hγV)]
  exact e.map_app _ _

/-- A set of elements of `M` that has size at most `γ` in `V[G]` belongs to `M`, if the generic
ultrapower is closed under sequences of length `γ`: it is the range of a function on `γ`. -/
theorem IsCollOf.exists_eq_of_leC (hπ : IsCollOf G π) (hc : ClosedUnderSeq G γ) (hγ : γ ∈ α)
    {x : G.Ext} (hs : x ≼ᶜ G.chkEmb γ) (hx : ∀ y, y ∈ x → ∃ u, y = π u) : ∃ u, x = π u := by
  let e := hπ.emb
  by_cases h0 : x = ∅
  · exact ⟨∅, h0.trans e.map_empty.symm⟩
  obtain ⟨g, h1, h2⟩ := exists_onto_of_leC h0 (Subset.refl x) hs
  have h4 : ran (lam (G.chkEmb γ) (app g)) = x := ext fun y => by
    rw [mem_ran]
    constructor
    · rintro ⟨ξ, hξ⟩
      obtain ⟨ξ', hξ', h3⟩ := (mem_lam (by prove_def)).1 hξ
      rw [(opair_inj.1 h3).2]; exact h1 ξ' hξ'
    · intro hy
      obtain ⟨ξ, hξ, rfl⟩ := h2 y hy
      exact ⟨ξ, (mem_lam (by prove_def)).2 ⟨ξ, hξ, rfl⟩⟩
  obtain ⟨u, hu⟩ := hπ.exists_eq_of_isFn hc hγ (isFn_lam _) fun y hy => hx y (h4 ▸ hy)
  exact ⟨ran u, h4.symm.trans ((congrArg ran hu).trans (e.map_ran u).symm)⟩

/-- A subset of `π(A)` in `V[G]` belongs to `M`, if `A` has size at most `γ` in `M` and the generic
ultrapower is closed under sequences of length `γ`. -/
theorem IsCollOf.exists_eq_of_subset (hπ : IsCollOf G π) (hc : ClosedUnderSeq G γ) (hγ : γ ∈ α)
    {A : (uf G).Ult} (hA : A ≼ᶜ wf G γ) {x : G.Ext} (hx : x ⊆ π A) : ∃ u, x = π u := by
  obtain ⟨g, hg⟩ := hA
  refine hπ.exists_eq_of_leC hc hγ ((leC_of_subset hx).trans ⟨π g, ?_⟩) fun y hy =>
    hπ.trans _ _ (hx y hy)
  rw [← hπ.map_wf (ord_mem_Vs h.lim hγ)]
  exact hπ.emb.isInj_iff.2 hg

/-- The elements of `V_β^M`, for `β ∈ M`, are the elements of `M` of rank less than `β` in `V[G]`.
-/
theorem IsCollOf.mem_Vs_iff (hπ : IsCollOf G π) {β u : (uf G).Ult} (hβ : IsOrd β) :
    π u ∈ Vs (π β) ↔ u ∈ Vs β := hπ.emb.mem_Vs_iff hβ

/-- **The equality `V_δ^M = V_δ^{V[G]}` in Corollary 3.11**, by induction on ranks: suppose that the
generic ultrapower is closed under sequences of length less than `α`, and that for each `γ < α` the
set `V_γ^M` injects in `M` into an ordinal below `α`. If `M` contains the elements of a set `x` of
rank `γ < α` in `V[G]`, then `x` is a subset of `V_γ^M`, so that it belongs to `M`. -/
theorem IsCollOf.exists_eq_of_mem_Vs (hπ : IsCollOf G π) (hc : ∀ γ, γ ∈ α → ClosedUnderSeq G γ)
    (hs : ∀ γ, γ ∈ α → ∃ μ, μ ∈ α ∧ Vs (wf G γ) ≼ᶜ wf G μ) {x : G.Ext}
    (hx : x ∈ Vs (G.chkEmb α)) : ∃ u, x = π u := by
  let i := G.chkEmb
  let e := hπ.emb
  have hα := h.lim.1
  have hiα : IsOrd (i α) := i.isOrd_iff.2 hα
  have hjα : IsOrd ((uf G).j α) :=
    (up_j_iff (P := fun _ c => IsOrd (c 0)) (by prove_up) (uf G) ![α]).2 hα
  have h1 : ∀ u, π u ∈ Vs (i α) → π u ∈ π (Vs ((uf G).j α)) := fun u hu => by
    rw [hπ.mem_iff, ← hπ.mem_Vs_iff hjα]
    exact Vs_mono hiα (hπ.emb.isOrd_iff.2 hjα) (hπ.chk_subset hα) _ hu
  suffices key : x ∈ Vs (i α) → x ∈ π (Vs ((uf G).j α)) from hπ.trans _ _ (key hx)
  refine mem_induction (P := fun x => x ∈ Vs (i α) → x ∈ π (Vs ((uf G).j α))) (by prove_def)
    (fun x ih hx => ?_) x
  obtain ⟨γ, hγ, h2⟩ := i.mem_map.1 ((mem_Vs hiα).1 hx)
  obtain ⟨μ, hμ, h3⟩ := hs γ hγ
  have hγO := isOrd_wf (G := G) (hα.mem hγ)
  obtain ⟨u, rfl⟩ := hπ.exists_eq_of_subset (hc μ hμ) hμ h3 (x := x) fun y hy => by
    obtain ⟨u, rfl⟩ := hπ.trans _ _ (ih y hy (isTrans_Vs hiα _ hx y hy))
    rw [hπ.mem_iff, ← hπ.mem_Vs_iff hγO.1, hπ.map_wf (ord_mem_Vs h.lim hγ)]
    exact (mem_Vs (i.isOrd_iff.2 (hα.mem hγ))).2 (h2 ▸ rk_mem hy)
  exact h1 u hx

end Larson2012
