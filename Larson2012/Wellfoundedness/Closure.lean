module

public import Larson2012.CompletelyJonsson.WoodinLimit
public import Larson2012.Wellfoundedness.ClosedSequences
public import Larson2012.Wellfoundedness.CollapseClosure
public import Larson2012.Wellfoundedness.DecidingAntichains
public import Larson2012.Wellfoundedness.SizeTowerCollapse
public import Larson2012.Wellfoundedness.StronglyCompactSemiProper
public import Larson2012.Wellfoundedness.SupercompactMeasures
public import Larson2012.Wellfoundedness.SupercompactSemiProper

/-!
# Closure of the generic ultrapower (Section 3, 3.8 to 3.15)

`ClosedUnderSeq G γ` says that `Ult(V, G)` is closed under sequences of length `γ` in `V[G]`. For
the size-`χ` tower with an uncountable `χ`, the results are about the generic filters `G` with
`MeetsSize G`, which contain `[χ]^χ`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] {κ δ χ : V}

/-- **Lemma 3.8** (`lem:3.8`). Suppose that `κ` is strongly inaccessible, `γ < κ` is a cardinal, and
for every family `D_ξ` (`ξ < γ`) of predense subsets of `ℙ_{<κ}` there is a `ℶ`-fixed point `λ < κ`
such that each `D_ξ ∩ V_λ` is semi-proper. Then `Ult(V, G)` is closed under sequences of length `γ`,
for every generic filter `G ⊆ ℙ_{<κ}`. The paper leaves `λ < κ` implicit; its proof needs it,
because the set `c` that it defines from `λ` has to be a condition of `ℙ_{<κ}`.

The proof is that of the paper: `c` consists of the `X` with `X ∩ ⋃ b ∈ b` that capture an element
of `D_ξ` for each `ξ ∈ X ∩ γ`, and it is stationary because the captures can be iterated `γ` times
(`stat_captureSet`). At a limit step of this iteration the union must have size less than `λ`. For a
singular `λ` this holds because all extensions have a common bound of their size below `λ`
(`IsElemSub.exists_bound_of_singular`). -/
theorem lemma3_8 (_hκ : IsInacc κ) {γ : V} (hγ : IsCard γ) (hγκ : γ ∈ κ)
    (hD : ∀ D, (∀ ξ, ξ ∈ γ → Predense (tow none κ) (app D ξ)) →
      ∃ l, l ∈ κ ∧ IsBethFixed l ∧ ∀ ξ, ξ ∈ γ → IsSemiProper l (app D ξ ∩ Vs l))
    {h : Suits none κ} (G : Generic (towF none κ h)) : ClosedUnderSeq G γ :=
  closedUnderSeq_of_semiProper hγ.1 hγκ (fun _ h => by cases h) (fun _ h => by cases h)
    fun D hD' => by
      obtain ⟨l, h1, h2, h3⟩ := hD D hD'
      exact ⟨l, h1, (fun _ h => by cases h), h2, h3⟩

/-- **Exercise 3.9** (`ex:3.9`). Lemma 3.8 for the tower `ℚ^χ_{<κ}` and a cardinal `γ ≤ χ`. The
hypothesis asks for `χ < λ`, because for `λ < χ` the definition of semi-proper sets for `ℚ^χ_{<λ}`
is empty: no elementary submodel of `V_{λ+1}` of size less than `λ` has size `χ`. -/
theorem exercise3_9 (_hκ : IsInacc κ) (hχ : χ ∈ κ) {γ : V} (hγ : IsCard γ) (hγχ : γ ⊆ χ)
    (hD : ∀ D, (∀ ξ, ξ ∈ γ → Predense (tow (some χ) κ) (app D ξ)) →
      ∃ l, l ∈ κ ∧ χ ∈ l ∧ IsBethFixed l ∧
        ∀ ξ, ξ ∈ γ → IsSemiProperFor (some χ) l (app D ξ ∩ Vs l))
    {h : Suits (some χ) κ} (G : Generic (towF (some χ) κ h)) (hG : MeetsSize G) :
    ClosedUnderSeq G γ :=
  closedUnderSeq_of_semiProper hγ.1 (hγ.1.mem_of_subset_of_mem h.lim.1 hγχ hχ) hG
    (fun _ h => Option.some.inj h ▸ ⟨hχ, leC_of_subset hγχ⟩) fun D hD' => by
      obtain ⟨l, h1, h2, h3, h4⟩ := hD D hD'
      exact ⟨l, h1, (fun _ h => Option.some.inj h ▸ h2), h3, h4⟩

/-- **Theorem 3.10** (`thm:3.10`). Suppose that `δ` is a Woodin cardinal, and let `D_ξ` (`ξ < δ`) be
predense subsets of `ℙ_{<δ}`. Then there is a measurable cardinal `λ < δ` such that `D_ξ ∩ V_λ` is
semi-proper for each `ξ < λ`.

The proof (`exists_isMeasurable_semiProper`) is that of the paper. Let `f : δ → δ` be a function
such that, for `ξ < α`, if `D_ξ ∩ V_α` is not semi-proper, then some element of `D_ξ ∩ V_{f(α)}` is
compatible with the set of the counterexamples at `α` (`IsCaptureFun`). There is an elementary
embedding `j` with a critical point `λ`, `j(f)(λ) = f(λ)`, `V_{f(λ)+ω} ⊆ M`, and
`j(D_ξ) ∩ V_{f(λ)} = D_ξ ∩ V_{f(λ)}` for `ξ < λ`. If `D_ξ ∩ V_λ` is not semi-proper, then this holds
in `M`, and in `M` there is an element `b` of `j(D_ξ) ∩ V_{f(λ)}` that is compatible with the set
`a` of the counterexamples at `λ`. So `b ∈ D_ξ`, and `b` is compatible with `a` in `V`. For an
elementary submodel `X` with `X ∩ ⋃ a ∈ a` and `X ∩ ⋃ b ∈ b` that is closed under `j`, a hull
`Y ∈ M` of `b`, `j(X ∩ V_{λ+1})` and `X ∩ (⋃ a ∪ ⋃ b)` shows that `X ∩ V_{λ+1}` is not a
counterexample.

Departure from the paper: a Woodin cardinal is given by embeddings `j : V_μ → M` of sets, with
`λ < μ`, and not by embeddings of `V`. So `j(f)` and `j(D_ξ)` are the images of the restriction of
`f` to `λ` and of `D_ξ ∩ V_λ`, and `j(δ) = δ` has no meaning. That `M` is closed under sequences of
length `λ` is not needed, because `X ∩ V_{λ+1}` belongs to `V_μ`. For the elementarity of `j`, the
clause about `f(α)` is evaluated in `V_{f(α)}`, and `f(α)` is an inaccessible cardinal, where the
paper asks for a `ℶ`-fixed point. -/
theorem theorem3_10 (hδ : IsWoodin δ) {D : V}
    (hD : ∀ ξ, ξ ∈ δ → Predense (tow none δ) (app D ξ)) :
    ∃ l, l ∈ δ ∧ IsMeasurable l ∧ ∀ ξ, ξ ∈ l → IsSemiProper l (app D ξ ∩ Vs l) := by
  have hδl : IsLim δ := hδ.1.1.1
  obtain ⟨l, h1, -, h2, h3⟩ := exists_isMeasurable_semiProper (o := none) (D := D) hδ
    (fun γ h => by cases h) (empty_mem_lim hδl)
  exact ⟨l, h1, h2, fun ξ hξ => h3 ξ hξ ⟨(hD ξ (hδl.1.trans hξ h1)).1, fun a ha _ =>
    (hD ξ (hδl.1.trans hξ h1)).2 a ha⟩⟩

theorem isInacc_j_iff {o : Option V} {h : Suits o δ} {G : Generic (towF o δ h)} :
    IsInacc ((uf G).j κ) ↔ IsInacc κ :=
  up_j_iff (P := fun _ c => IsInacc (c 0)) (by unfold IsInacc; prove_up) (uf G) ![κ]

/-- **Corollary 3.11** (`cor:3.11`). Suppose that `δ` is a Woodin cardinal, `G ⊆ ℙ_{<δ}` is a
generic filter and `j : V → M` is the corresponding elementary embedding. Then `j(δ) = δ`, `M` is
closed under sequences of length less than `δ`, and `V_δ^M = V_δ^{V[G]}`. Here `M` is the image of
the Mostowski collapse `π` of `Ult(V, G)`, which is wellfounded. -/
theorem corollary3_11 (hδ : IsWoodin δ) {h : Suits none δ} (G : Generic (towF none δ h)) :
    (∀ γ, γ ∈ δ → ClosedUnderSeq G γ) ∧ ∃ π, IsCollOf G π ∧ π ((uf G).j δ) = G.chkEmb δ ∧
      (∀ γ, γ ∈ δ → ∀ s : G.Ext, IsFn s (G.chkEmb γ) →
        (∀ y, y ∈ ran s → ∃ u, y = π u) → ∃ u, s = π u) ∧
      ∀ x, x ∈ Vs (G.chkEmb δ) ↔ ∃ u, u ∈ Vs ((uf G).j δ) ∧ x = π u := by
  have hc : ∀ γ, γ ∈ δ → ClosedUnderSeq G γ := fun γ hγ =>
    closedUnderSeq_of_isWoodin hδ (meetsSize_full G) hγ fun _ h => by cases h
  obtain ⟨π, hπ⟩ := (hc _ h.omega_mem).exists_isCollOf
  have hj := theorem2_5_reg hδ.isLimJonsson hδ.1.1 G
  have hπj := hπ.map_isOrdOf hj
  have hI : IsInacc ((uf G).j δ) := isInacc_j_iff.2 hδ.1
  refine ⟨hc, π, hπ, hπj, fun γ hγ s hs hv => hπ.exists_eq_of_isFn (hc γ hγ) hγ hs hv,
    fun x => ?_⟩
  rw [← hπj]
  constructor
  · intro hx
    obtain ⟨u, rfl⟩ := hπ.exists_eq_of_mem_Vs hc (fun γ hγ => by
      obtain ⟨μ', hμ', h1⟩ := hI.sizeLt_Vs ((hj _).2 ⟨γ, hγ, rfl⟩)
      obtain ⟨μ, hμ, rfl⟩ := (hj _).1 hμ'
      exact ⟨μ, hμ, h1⟩) (hπj ▸ hx)
    exact ⟨u, (hπ.mem_Vs_iff hI.1.1.1).1 hx, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    exact (hπ.mem_Vs_iff hI.1.1.1).2 hu

/-- **Proof of Corollary 3.11** (`cor:3.11-inacc`). For a Woodin cardinal `δ` and a generic filter
`G ⊆ ℙ_{<δ}`, the ordinal `δ` is strongly inaccessible in `Ult(V, G)`: it is `j(δ)`. -/
theorem corollary3_11_inacc (hδ : IsWoodin δ) {h : Suits none δ} (G : Generic (towF none δ h)) :
    IsInacc ((uf G).j δ) ∧ IsOrdOf G ((uf G).j δ) δ :=
  ⟨isInacc_j_iff.2 hδ.1, theorem2_5_reg hδ.isLimJonsson hδ.1.1 G⟩

/-- The set of the elements of `A` that are compatible with `b` in the tower `tow o δ`. -/
noncomputable def compatSet (o : Option V) (δ A b : V) : V :=
  sep A fun a => ∃ c, c ∈ tow o δ ∧ Pr c a ∧ Pr c b

/-- For fewer than `δ` many antichains `A_ξ`, densely many conditions of the tower for the Woodin
cardinal `δ` are compatible with fewer than `δ` many elements of each `A_ξ`. For the size-`χ` tower
this holds below `[χ]^χ`. -/
theorem exists_sizeLt_compatSet {o : Option V} (hδ : IsWoodin δ) {γ A : V} (hγ : γ ∈ δ)
    (ho : ∀ χ, o = some χ → IsCard χ ∧ omega ⊆ χ ∧ χ ∈ δ ∧ γ ≼ᶜ χ)
    (hA : ∀ ξ, ξ ∈ γ → IsAnti (tow o δ) (app A ξ)) {b₀ : V} (hb₀ : b₀ ∈ tow o δ)
    (hbχ : ∀ χ, o = some χ → Pr b₀ (pkEq χ χ)) : ∃ b, b ∈ tow o δ ∧ Pr b b₀ ∧
      ∀ ξ, ξ ∈ γ → SizeLt (compatSet o δ (app A ξ) b) δ := by
  let D : V := lam γ fun ξ => sep (tow o δ) fun b => b ∈ app A ξ ∨
    ∀ e, e ∈ app A ξ → ¬ ∃ d, d ∈ tow o δ ∧ Pr d b ∧ Pr d e
  have hD : ∀ ξ, ξ ∈ γ → ∀ b, b ∈ app D ξ ↔ b ∈ tow o δ ∧ (b ∈ app A ξ ∨
      ∀ e, e ∈ app A ξ → ¬ ∃ d, d ∈ tow o δ ∧ Pr d b ∧ Pr d e) := fun ξ hξ b => by
    rw [show app D ξ = _ from app_lam hξ, mem_sep]
  obtain ⟨l, q, hl, hlL, hγl, hq, hqb, hql, hqc⟩ := capturesAll_of_isWoodin hδ hγ ho (D := D)
    (fun ξ hξ => ⟨fun b hb => ((hD ξ hξ b).1 hb).1, fun a ha _ => by
      by_cases h : ∃ e, e ∈ app A ξ ∧ ∃ d, d ∈ tow o δ ∧ Pr d a ∧ Pr d e
      · obtain ⟨e, he, h1⟩ := h
        exact ⟨e, (hD ξ hξ e).2 ⟨(hA ξ hξ).1 e he, .inl he⟩, h1⟩
      · exact ⟨a, (hD ξ hξ a).2 ⟨ha, .inr fun e he h1 => h ⟨e, he, h1⟩⟩, a, ha, .refl a,
          .refl a⟩⟩) hb₀ hbχ
  refine ⟨q, hq, hqb, fun ξ hξ => .mono (leC_of_subset fun e he => ?_) (hδ.1.sizeLt_Vs hl)⟩
  obtain ⟨he, h1⟩ := (mem_sep (by prove_def)).1 he
  exact compatible_mem_of_capturesAll (hδ.1.suits fun χ h => ⟨(ho χ h).1, (ho χ h).2.1,
    (ho χ h).2.2.1⟩) hlL hγl hql hqc (fun ξ hξ b hb => (hD ξ hξ b).1 hb) hξ (hA ξ hξ) he h1

/-- **Exercise 3.12** (`ex:3.12`), corrected: if `δ` is a Woodin cardinal, `γ < δ`, and `A_ξ`
(`ξ < γ`) are antichains in `ℙ_{<δ}`, then for densely many `b ∈ ℙ_{<δ}`, the set of the elements of
`A_ξ` compatible with `b` has size less than `δ`, for each `ξ < γ`. The paper has `δ` many
antichains, for which this is false (`exercise3_12_false`). -/
theorem exercise3_12 (hδ : IsWoodin δ) {γ A : V} (hγ : γ ∈ δ)
    (hA : ∀ ξ, ξ ∈ γ → IsAnti (tow none δ) (app A ξ)) :
    ∀ b₀, b₀ ∈ tow none δ → ∃ b, b ∈ tow none δ ∧ Pr b b₀ ∧
      ∀ ξ, ξ ∈ γ → SizeLt (compatSet none δ (app A ξ) b) δ := fun _ hb₀ =>
  exists_sizeLt_compatSet hδ hγ (fun _ h => by cases h) hA hb₀ fun _ h => by cases h

/-- **Exercise 3.12** (`ex:3.12-false`) is false for `δ` many antichains: for a Woodin cardinal `δ`,
there are antichains `A_ξ` (`ξ < δ`) in `ℙ_{<δ}` such that, for each condition `b`, some `A_ξ` has
`δ` many elements compatible with `b`. The antichain `A_ξ` consists of the conditions
`{X ⊆ η : ot X = ξ}`, which decide the value `η` of `j(ξ)`. If `ν ≥ |⋃ b|` is an infinite cardinal,
then `b` is compatible with such conditions for `ξ = ν⁺` and cofinally many `η < δ`. -/
theorem exercise3_12_false (hδ : IsWoodin δ) :
    ∃ A, (∀ ξ, ξ ∈ δ → IsAnti (tow none δ) (app A ξ)) ∧
      ∀ b, b ∈ tow none δ → ∃ ξ, ξ ∈ δ ∧ ¬ SizeLt (compatSet none δ (app A ξ) b) δ := by
  have hA : ∀ ξ, ξ ∈ δ → app (lam δ (valueSet δ)) ξ = valueSet δ ξ := fun ξ hξ => app_lam hξ
  refine ⟨lam δ (valueSet δ), fun ξ hξ => hA ξ hξ ▸ isAnti_valueSet δ ξ, fun b hb => ?_⟩
  have hL := hδ.1.1.1
  -- a cardinal `ν < δ` with `|⋃ b| ≤ ν`
  obtain ⟨l, hl, hbl, hJ⟩ := hδ.isLimJonsson.2 _ ((mem_Vs hL.1).1
    (sUnion_mem_Vs hL (mem_tow_none.1 hb).1))
  have hlO := hJ.1.1.1.1
  have hlc := hJ.1.1.isCard
  have hω : omega ⊆ l := hlO.1 _ hJ.1.2.1
  have hbν : sUnion b ≼ᶜ l :=
    (leC_of_subset (isTrans_Vs hlO _ ((mem_Vs hlO).2 hbl))).trans hJ.1.Vs_leC
  have hνδ : csucc l ∈ δ := Crit.csucc_mem_of_isBethFixed hδ.1.isBethFixed (ord_mem_Vs hL hl)
  refine ⟨csucc l, hνδ, fun hs => ?_⟩
  rw [hA _ hνδ] at hs
  obtain ⟨ρ, hρ, h1⟩ := exists_bound_of_sizeLt_cof hL
    (a := compatSet none δ (valueSet δ (csucc l)) b) (by rwa [hδ.1.1.cof_eq]) (F := sUnion)
    fun a ha => by
      obtain ⟨h2, h3, -⟩ := mem_valueSet.1 ((mem_sep (by prove_def)).1 ha).1
      have h4 := sUnion_mem_Vs hL (mem_tow_none.1 h2).1
      rwa [mem_Vs hL.1, rk_ord h3] at h4
  obtain ⟨a, ha, h2, h3⟩ := exists_compatible_valueSet hδ.isLimJonsson hlc hω hl hb hbν hρ
  exact mem_irrefl _ (h2 _ (h1 a ((mem_sep (by prove_def)).2 ⟨ha, h3⟩)))

/-- **Theorem 3.10** for the tower `ℚ^χ_{<δ}` and `δ` many predense sets `D_ξ` (`ξ < δ`), where
`χ < δ` is an infinite cardinal: there is a measurable cardinal `λ` with `χ < λ < δ` such that
`D_ξ ∩ V_λ` is semi-proper for each `ξ < λ`. The proof is that of `theorem3_10`, where the
counterexamples at `α` are the elementary submodels `X` of size `χ` with `|X ∩ χ| = χ` that are not
in `sp(D_ξ ∩ V_α)`. -/
theorem theorem3_10_size (hδ : IsWoodin δ) (hχ : IsCard χ) (hω : omega ⊆ χ) (hχδ : χ ∈ δ) {D : V}
    (hD : ∀ ξ, ξ ∈ δ → Predense (tow (some χ) δ) (app D ξ)) :
    ∃ l, l ∈ δ ∧ χ ∈ l ∧ IsMeasurable l ∧
      ∀ ξ, ξ ∈ l → IsSemiProperFor (some χ) l (app D ξ ∩ Vs l) := by
  have hδO : IsOrd δ := hδ.1.1.1.1
  obtain ⟨l, h1, h2, h3, h4⟩ := exists_isMeasurable_semiProper (o := some χ) (D := D) hδ
    (fun γ h => Option.some.inj h ▸ ⟨hχ, hω, hχδ⟩) hχδ
  exact ⟨l, h1, h2, h3, fun ξ hξ => h4 ξ hξ ⟨(hD ξ (hδO.trans hξ h1)).1, fun a ha _ =>
    (hD ξ (hδO.trans hξ h1)).2 a ha⟩⟩

/-- **Exercise 3.13** (`ex:3.13`). Theorem 3.10 for the tower `ℚ^χ_{<δ}` and predense sets `D_ξ`
(`ξ < χ`), for an infinite cardinal `χ < δ`. -/
theorem exercise3_13 (hδ : IsWoodin δ) (hχ : IsCard χ) (hω : omega ⊆ χ) (hχδ : χ ∈ δ) {D : V}
    (hD : ∀ ξ, ξ ∈ χ → Predense (tow (some χ) δ) (app D ξ)) :
    ∃ l, l ∈ δ ∧ χ ∈ l ∧ IsMeasurable l ∧
      ∀ ξ, ξ ∈ χ → IsSemiProperFor (some χ) l (app D ξ ∩ Vs l) := by
  obtain ⟨D', -, h1⟩ := exists_fn (R := fun ξ y => (ξ ∈ χ → y = app D ξ) ∧
    (ξ ∉ χ → y = tow (some χ) δ)) δ fun ξ _ => by
      by_cases h : ξ ∈ χ
      · exact ⟨_, fun _ => rfl, fun h' => (h' h).elim⟩
      · exact ⟨_, fun h' => (h h').elim, fun _ => rfl⟩
  obtain ⟨l, h2, h3, h4, h5⟩ := theorem3_10_size hδ hχ hω hχδ (D := D') fun ξ hξ => by
    by_cases h : ξ ∈ χ
    · rw [(h1 ξ hξ).1 h]; exact hD ξ h
    · rw [(h1 ξ hξ).2 h]
      exact ⟨Subset.refl _, fun a ha => ⟨a, ha, a, ha, .refl a, .refl a⟩⟩
  have hδO : IsOrd δ := hδ.1.1.1.1
  refine ⟨l, h2, h3, h4, fun ξ hξ => ?_⟩
  rw [← (h1 ξ (hδO.trans hξ hχδ)).1 hξ]
  exact h5 ξ (h4.1.1.trans hξ h3)

/-- **Exercise 3.13** (`ex:3.13-closed`). It follows that the generic ultrapower by `ℚ^χ_{<δ}` is
closed under sequences of length `χ`, that `j(χ⁺) = δ`, and that `H_δ^M = H_δ^{V[G]}`, where `H_δ`
is the set of the elements of transitive sets of size less than `δ`. The paper prints
`V_δ^M = V_δ^{V[G]}`, which is false (`exercise3_13_closed_false`): in `V[G]`, `P(P(χ))` has more
than `δ` many elements, and at most `δ` many of them belong to `M`. -/
theorem exercise3_13_closed (hδ : IsWoodin δ) (hχδ : χ ∈ δ) {h : Suits (some χ) δ}
    (G : Generic (towF (some χ) δ h)) (hG : MeetsSize G) :
    ClosedUnderSeq G χ ∧ ∃ π, IsCollOf G π ∧ π ((uf G).j (csucc χ)) = G.chkEmb δ ∧
      (∀ s : G.Ext, IsFn s (G.chkEmb χ) → (∀ y, y ∈ ran s → ∃ u, y = π u) → ∃ u, s = π u) ∧
      ∀ x, (∃ T, IsTrans T ∧ x ∈ T ∧ SizeLt T (G.chkEmb δ)) ↔
        ∃ u, (∃ T, IsTrans T ∧ u ∈ T ∧ SizeLt T ((uf G).j (csucc χ))) ∧ x = π u := by
  have hc : ClosedUnderSeq G χ := closedUnderSeq_of_isWoodin hδ hG hχδ fun _ h =>
    Option.some.inj h ▸ ⟨hχδ, .refl _⟩
  obtain ⟨π, hπ⟩ := (closedUnderSeq_of_isWoodin hδ hG h.omega_mem fun _ h' =>
    Option.some.inj h' ▸ ⟨hχδ, leC_of_subset (h.size χ rfl).2.1⟩).exists_isCollOf
  exact ⟨hc, π, hπ, hπ.map_j_csucc hδ hG hχδ, fun s hs hv => hπ.exists_eq_of_isFn hc hχδ hs hv,
    fun x => hπ.hereditarily_iff hδ hG hχδ⟩

/-- **Exercise 3.13** (`ex:3.13-closed`) as printed is false: `V_δ^M ≠ V_δ^{V[G]}` for every generic
filter `G` that contains `[χ]^χ` and every transitive collapse `M` of the generic ultrapower. The
elements of `P(P(χ))^M` are represented by functions in `V_δ`, so that in `V[G]` their number is at
most `δ = χ⁺ ≤ 2^χ`, and `P(P(χ))` has more elements. -/
theorem exercise3_13_closed_false (hδ : IsWoodin δ) (hχδ : χ ∈ δ) {h : Suits (some χ) δ}
    (G : Generic (towF (some χ) δ h)) (hG : MeetsSize G) {π : (uf G).Ult → G.Ext}
    (hπ : IsCollOf G π) :
    ¬ ∀ x, x ∈ Vs (G.chkEmb δ) ↔ ∃ u, u ∈ Vs ((uf G).j (csucc χ)) ∧ x = π u := fun hcon => by
  obtain ⟨x, hx, h1⟩ := hπ.exists_not_mem_Vs hδ hG hχδ
  obtain ⟨u, -, h2⟩ := (hcon x).1 hx
  exact h1 u h2

/-- **Exercise 3.13** (`ex:3.13-antichains`). Exercise 3.12 for the tower `ℚ^χ_{<δ}` and `χ` many
antichains. For an uncountable `χ`, the density is below the condition `[χ]^χ`. -/
theorem exercise3_13_antichains (hδ : IsWoodin δ) (hχ : IsCard χ) (hω : omega ⊆ χ) (hχδ : χ ∈ δ)
    {A : V} (hA : ∀ ξ, ξ ∈ χ → IsAnti (tow (some χ) δ) (app A ξ)) :
    ∀ b₀, b₀ ∈ tow (some χ) δ → (χ = omega ∨ Pr b₀ (pkEq χ χ)) →
      ∃ b, b ∈ tow (some χ) δ ∧ Pr b b₀ ∧
        ∀ ξ, ξ ∈ χ → SizeLt (compatSet (some χ) δ (app A ξ) b) δ := fun b₀ hb₀ h => by
  have ho : ∀ χ', some χ = some χ' → IsCard χ' ∧ omega ⊆ χ' ∧ χ' ∈ δ ∧ χ ≼ᶜ χ' := fun _ h =>
    Option.some.inj h ▸ ⟨hχ, hω, hχδ, .refl _⟩
  obtain ⟨b₁, h1, h2, h3⟩ : ∃ b₁, b₁ ∈ tow (some χ) δ ∧ Pr b₁ b₀ ∧ Pr b₁ (pkEq χ χ) := by
    rcases h with rfl | h
    · exact exists_pr_pkEq_omega (hδ.1.suits fun χ h => ⟨(ho χ h).1, (ho χ h).2.1,
        (ho χ h).2.2.1⟩) hb₀
    · exact ⟨b₀, hb₀, .refl _, h⟩
  obtain ⟨b, h4, h5, h6⟩ := exists_sizeLt_compatSet hδ hχδ ho hA h1 fun _ h =>
    Option.some.inj h ▸ h3
  exact ⟨b, h4, h5.trans h2, h6⟩

/-- **Definition 3.14** (`def:3.14`) in terms of measures: for `κ ≤ l`, the cardinal `κ` is
`l`-supercompact if and only if there is a `κ`-complete, fine and normal ultrafilter on the set of
the subsets of `l` of size less than `κ`. An embedding `j` gives the measure of the sets `A` with
`j[l] ∈ j(A)`, and a measure gives the embedding in its ultrapower. -/
theorem definition3_14_iff {l : V} (hκ : IsCard κ) (hω : omega ∈ κ) (hl : IsOrd l) (hκl : κ ⊆ l) :
    IsSupercompactFor κ l ↔ ∃ U, IsNormalMeasure U κ l :=
  ⟨fun h => h.exists_isNormalMeasure hκ.1 hω hl,
    fun ⟨_, hU⟩ => isSupercompactFor_of_isNormalMeasure hκ hω hl hκl hU⟩

/-- **Exercise 3.15** (`ex:3.15`). If `κ` is `2^κ`-supercompact, then every predense subset of
`ℙ_{<κ}` is semi-proper. -/
theorem exercise3_15 (hω : omega ∈ κ) (hκ : IsCard κ)
    (hs : IsSupercompactFor κ (card (power κ))) {D : V}
    (hD : Predense (tow none κ) D) : IsSemiProper κ D :=
  hs.isSemiProperFor (o := none) hκ hω (fun _ h => by cases h) ⟨hD.1, fun a ha _ => hD.2 a ha⟩

/-- **Exercise 3.15** (`ex:3.15-size`) for the tower `ℚ^λ_{<κ}`, where `λ < κ` is an infinite
cardinal. -/
theorem exercise3_15_size {l : V} (hω : omega ∈ κ) (hκ : IsCard κ)
    (hs : IsSupercompactFor κ (card (power κ))) (hl : IsCard l) (hlω : omega ⊆ l) (hlκ : l ∈ κ)
    {D : V} (hD : PredenseIn (some l) κ D) : IsSemiProperFor (some l) κ D :=
  hs.isSemiProperFor hκ hω (fun _ h => Option.some.inj h ▸ ⟨hl, hlω, hlκ⟩) hD

/-- **After Exercise 3.15** (`rem:3.15`). Exercise 3.15 holds for strongly compact cardinals as
well. The paper gives no proof. In place of an embedding, the argument uses a `κ`-complete
ultrafilter on the subsets of `V_{κ+1}` of size less than `κ`: it reflects the stationary set of the
bad submodels to such a subset `S` (`exists_stat_badSet_subsets`), and an injection of `S` in `V_κ`
maps the reflected set to a condition. -/
theorem remark3_15 (hκ : IsStronglyCompact κ) :
    (∀ D, Predense (tow none κ) D → IsSemiProper κ D) ∧
    ∀ l, IsCard l → omega ⊆ l → l ∈ κ → ∀ D, PredenseIn (some l) κ D →
      IsSemiProperFor (some l) κ D :=
  ⟨fun _ hD => hκ.isSemiProperFor (o := none) (fun _ h => by cases h)
    ⟨hD.1, fun a ha _ => hD.2 a ha⟩, fun _ hl hω hlκ _ hD =>
      hκ.isSemiProperFor (fun _ h => Option.some.inj h ▸ ⟨hl, hω, hlκ⟩) hD⟩

end Larson2012
