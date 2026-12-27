module

public import Larson2012.Basic.Forcing.MaximalPrinciple
public import Larson2012.Basic.ChangModel.Comparison
public import SetModel.UniversallyBaire.CountableSystem
public import SetModel.UniversallyBaire.SmallExtensionMeasures

/-!
# Two generic filters with the same countable sequences of ordinals

Let `δ` be inaccessible in `W`, and suppose that each `ω`-sequence of `U` of elements of `W` belongs
to an extension of `W` by a forcing of `V_δ`.

* `EndEmb.Caught.exists_factor`: such a sequence is the composition of an `ω`-sequence of ordinals
  below `δ` with a function of `W`.
* `SameSeq.of_caught`: two extensions of `W` with this property have the same `ω`-sequences of
  ordinals if they have the same `ω`-sequences of ordinals below `δ`.
* `Generic.exists_evEmb_iff`: the `ω`-sequences of ordinals below `δ` of an extension of `W` are the
  values of the names in one set, so that this is a statement about a filter and sets of `W`.
* `exists_sameSeq_iff`: that a model contains generic filters on two forcing notions of `V` whose
  extensions have the same `ω`-sequences of ordinals is one uniformly definable statement about
  elements of `V`.
* `exists_names_collapseFilters`: the partial order of the generic filters on the initial segments
  of `Col(ω, <δ)` has a name.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

universe u

namespace SetModel

section Factor

variable {W U : Type u} [L.Structure W] [L.Structure U] [IsZFC W] [IsZFC U] {e : EndEmb W U} {δ : W}

/-- **Countable sequences factor through `δ`.** Let `s = ẏ_k`, for a name `ẏ` and a generic filter
`k` on `ℚ ∈ V_δ`. The value `s(n)` is determined by `n` and a condition of `k` that decides it, and
the pairs of a natural number and a condition can be coded by ordinals below `δ`. -/
theorem EndEmb.Caught.exists_factor (hc : e.Caught δ) (hδ : IsInacc δ) {s : U} (hs : IsFn s omega)
    (hv : ∀ n, n ∈ (omega : U) → ∃ v, app s n = e v) : ∃ (c : W) (t : U),
      IsFunc t omega (e δ) ∧ ∀ n, n ∈ (omega : U) → app s n = app (e c) (app t n) := by
  obtain ⟨ℚ, hℚ, k, g, hg, a, rfl⟩ := hc s hs hv
  have hg' : ∀ q, e q ∈ g ↔ q ∈ k := fun q =>
    (hg _).trans ⟨fun ⟨q', h1, h2⟩ => e.eq_iff.1 h2 ▸ h1, fun h1 => ⟨q, h1, rfl⟩⟩
  let E : EndEmb k.Ext U := k.evEmb e hg'
  have hE : ∀ x, E (k.chkEmb x) = e x := fun x => k.evEmb_chk e hg' x
  obtain ⟨Q, hQ, hQ1, -⟩ := k.exists_decides (k.val a)
  have hQd : ∀ {n : ℕ} {f g h : (Fin n → W) → W},
      DT f → DT g → DT h → DP fun c => Q (f c) (g c) (h c) :=
    fun hf hg hh => DP.comp₃ hQ hf hg hh
  have hpQ : prod omega ℚ.P ∈ Vs δ :=
    prod_mem_Vs hδ.1.1 (ord_mem_Vs hδ.1.1 hδ.2.1) hℚ
  obtain ⟨i, hi, hinj⟩ : prod omega ℚ.P ≼ᶜ δ :=
    (leC_of_subset fun z hz => (isTrans_Vs hδ.1.1.1 _ hpQ z hz)).trans hδ.Vs_leC
  obtain ⟨c, -, hc'⟩ := exists_fn (R := fun ξ v => ∀ n q, n ∈ (omega : W) → q ∈ ℚ.P →
      app i (opair n q) = ξ → (∃ v', Q q n v') → Q q n v) δ (fun ξ _ => by
    by_cases h1 : ∃ n q, n ∈ (omega : W) ∧ q ∈ ℚ.P ∧ app i (opair n q) = ξ ∧ ∃ v', Q q n v'
    · obtain ⟨n, q, hn, hq, h2, v, h3⟩ := h1
      refine ⟨v, fun n' q' hn' hq' h4 _ => ?_⟩
      obtain ⟨rfl, rfl⟩ := opair_inj.1 (hinj _ _ (opair_mem_prod.2 ⟨hn', hq'⟩)
        (opair_mem_prod.2 ⟨hn, hq⟩) (h4.trans h2.symm))
      exact h3
    · exact ⟨∅, fun n q hn hq h2 h3 => (h1 ⟨n, q, hn, hq, h2, h3⟩).elim⟩) (by prove_def)
  obtain ⟨t, ht, ht'⟩ := exists_fn_of_leC_ord (e.isOrd_iff.2 hδ.1.1.1) (.refl (e δ))
    (R := fun n ξ => app (ev g (e a)) n = app (e c) ξ) omega fun n hn => by
    obtain ⟨n, hn', rfl⟩ := e.exists_omega hn
    obtain ⟨v, h1⟩ := hv _ hn
    have h2 : app (k.val a) (k.chkEmb n) = k.chkEmb v := E.inj (by
      rw [E.map_app, hE, hE, ← h1]; rfl)
    obtain ⟨q, hq, h3⟩ := (hQ1 n v).2 h2
    have hnq := opair_mem_prod.2 ⟨hn', k.mem_P hq⟩
    refine ⟨e (app i (opair n q)), e.mem_iff.2 (hi.app_mem hnq), ?_⟩
    have h4 := (hQ1 n _).1
      ⟨q, hq, hc' _ (hi.app_mem hnq) n q hn' (k.mem_P hq) rfl ⟨v, h3⟩⟩
    rw [h1, ← e.map_app, k.chkEmb.eq_iff.1 (h2.symm.trans h4)]
  exact ⟨c, t, ht.isFunc fun n hn => (ht' n hn).1, fun n hn => (ht' n hn).2⟩

end Factor

/-- The `ω`-sequences of elements of `X` in the extension of `W` by the filter `k`, as elements of a
larger model `U`, are the values of the names in the set `P((ω × X) × ℚ)` of `W`. -/
theorem Generic.exists_evEmb_iff {W U : Type u} [L.Structure W] [L.Structure U] [IsZF W] [IsZF U]
    (e : EndEmb W U) {ℚ : ForcingNotion W} (k : Generic ℚ) {g : U}
    (hg : ∀ q, e q ∈ g ↔ q ∈ k) {X : W} {s : U} (hs : IsFunc s omega (e X)) :
    (∃ a, k.evEmb e hg a = s) ↔
      ∃ t, t ∈ e (power (prod (prod omega X) ℚ.P)) ∧ s = vlN g t := by
  have h1 : ∀ τ, k.evEmb e hg (k.sel τ) = vlN g (e τ) := fun τ => by
    rw [Generic.sel, evEmb_val, vlN_eq, e.map_selN]
  constructor
  · rintro ⟨a, rfl⟩
    have h2 : a ⊆ k.chkEmb (prod omega X) := by
      rw [← (k.evEmb e hg).subset_iff, k.chkEmb_apply, evEmb_chk, e.map_prod, e.map_omega]
      exact hs.1
    obtain ⟨τ, hτ, rfl⟩ := k.exists_sel_eq h2
    exact ⟨e τ, e.mem_iff.2 (mem_power.2 hτ), h1 τ⟩
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨τ, -, rfl⟩ := e.mem_map.1 ht
    exact ⟨_, h1 τ⟩

end SetModel

namespace Larson2012

open SetModel

/-- Two extensions of `W` in which the `ω`-sequences of elements of `W` are caught by forcing
notions of `V_δ` have the same `ω`-sequences of ordinals if they have the same `ω`-sequences of
ordinals below `δ`. -/
theorem SameSeq.of_caught {W A B C : Type u} [L.Structure W] [L.Structure A] [L.Structure B]
    [L.Structure C] [IsZFC W] [IsZFC A] [IsZFC B] [IsZF C] {e₁ : EndEmb W A} {e₂ : EndEmb W B}
    {E₁ : EndEmb A C} {E₂ : EndEmb B C} {δ : W} (hδ : IsInacc δ) (h₁ : e₁.Caught δ)
    (h₂ : e₂.Caught δ) (hE : ∀ x, E₁ (e₁ x) = E₂ (e₂ x))
    (hO : ∀ a : C, IsOrd a → ∃ b, a = E₁ (e₁ b))
    (h : ∀ s : C, IsFunc s omega (E₁ (e₁ δ)) → ((∃ a, E₁ a = s) ↔ ∃ b, E₂ b = s)) :
    SameSeq E₁ E₂ := by
  have key : ∀ {A B : Type u} [L.Structure A] [L.Structure B] [IsZFC A] [IsZFC B] {e₁ : EndEmb W A}
      {e₂ : EndEmb W B} {E₁ : EndEmb A C} {E₂ : EndEmb B C}, e₁.Caught δ →
      (∀ x, E₁ (e₁ x) = E₂ (e₂ x)) → (∀ a : C, IsOrd a → ∃ b, a = E₁ (e₁ b)) →
      (∀ s : C, IsFunc s omega (E₁ (e₁ δ)) → (∃ a, E₁ a = s) → ∃ b, E₂ b = s) →
      ∀ β s : A, IsOrd β → IsFunc s omega β → ∃ t, E₂ t = E₁ s := by
    intro A B _ _ _ _ e₁ e₂ E₁ E₂ h₁ hE hO h β s hβ hs
    obtain ⟨c, t, ht, h3⟩ := h₁.exists_factor hδ hs.isFn fun n hn =>
      let ⟨b, hb⟩ := hO _ (E₁.isOrd_iff.2 (hβ.mem (hs.app_mem hn))); ⟨b, E₁.inj hb⟩
    obtain ⟨t', ht'⟩ := h (E₁ t) (by rw [← E₁.map_omega]; exact E₁.isFunc_iff.2 ht) ⟨t, rfl⟩
    refine ⟨lam omega fun n => app (e₂ c) (app t' n), ?_⟩
    have h4 : IsFn (E₂ (lam omega fun n => app (e₂ c) (app t' n))) omega := by
      rw [← E₂.map_omega, E₂.isFn_iff]; exact isFn_lam _
    have h5 : IsFn (E₁ s) omega := by rw [← E₁.map_omega, E₁.isFn_iff]; exact hs.isFn
    refine h4.ext h5 fun n hn => ?_
    obtain ⟨n₁, hn₁, rfl⟩ := E₁.exists_omega hn
    obtain ⟨n₂, hn₂, h6⟩ := E₂.exists_omega hn
    rw [← E₁.map_app, h3 n₁ hn₁, E₁.map_app, E₁.map_app, hE, h6, ← E₂.map_app, app_lam hn₂,
      E₂.map_app, E₂.map_app, ht']
  exact ⟨fun a ha => let ⟨b, hb⟩ := hO a ha; ⟨_, hb.symm⟩,
    fun a ha => let ⟨b, hb⟩ := hO a ha; ⟨_, ((hE b).symm.trans hb.symm)⟩,
    key h₁ hE hO fun s hs => (h s hs).1,
    key h₂ (fun x => (hE x).symm) (fun a ha => let ⟨b, hb⟩ := hO a ha; ⟨b, hb.trans (hE b)⟩)
      fun s hs => (h s (by rwa [hE])).2⟩

/-- There are filters `g₁` and `g₂` that are generic for the partial orders `(c 0, c 1)` and
`(c 4, c 5)` with the sets `c 2` and `c 6` of dense sets, such that the names in the sets `c 3` and
`c 7` have the same `ω`-sequences of elements of `c 8` as values. -/
def SameSeqFilters (M : ZModel.{u}) (c : Fin 9 → M) : Prop :=
  ∃ g₁ g₂, GenIn (c 0) (c 1) (c 2) g₁ ∧ GenIn (c 4) (c 5) (c 6) g₂ ∧
    ∀ s, IsFunc s omega (c 8) → ((∃ t, t ∈ c 3 ∧ s = vlN g₁ t) ↔ ∃ t, t ∈ c 7 ∧ s = vlN g₂ t)

theorem up_sameSeqFilters : UP.{u} SameSeqFilters := by
  refine .ex (.ex (.and (UP.genIn.subst (t := ![_, _, _, _]) fun i => ?_)
    (.and (UP.genIn.subst (t := ![_, _, _, _]) fun i => ?_) (by prove_up))))
  · fin_cases i <;> [exact .var 0; exact .var 1; exact .var 2; exact .var 9]
  · fin_cases i <;> [exact .var 4; exact .var 5; exact .var 6; exact .var 10]

/-- The parameters of `SameSeqFilters` for the forcing notions `ℙ₁` and `ℙ₂` and the ordinal `δ`:
the conditions, the order, the subsets, and the names of `ω`-sequences of ordinals below `δ`. -/
noncomputable def seqParams {V : Type u} [L.Structure V] [IsZF V] (ℙ₁ ℙ₂ : ForcingNotion V)
    (δ : V) : Fin 9 → V :=
  ![ℙ₁.P, ℙ₁.R, power ℙ₁.P, power (prod (prod omega δ) ℙ₁.P),
    ℙ₂.P, ℙ₂.R, power ℙ₂.P, power (prod (prod omega δ) ℙ₂.P), δ]

section TwoFilters

variable {V C : Type u} [L.Structure V] [L.Structure C] [IsZFC V] [IsZF C] {δ : V}

/-- **Two filters with the same countable sequences.** Let `C` be a model that contains `V` and has
the ordinals of `V`. Whether `C` contains `V`-generic filters `G₁` and `G₂` on `ℙ₁` and `ℙ₂` such
that `V[G₁]` and `V[G₂]` have the same `ω`-sequences of ordinals is one uniformly definable
statement about elements of `V`. The hypotheses `h₁` and `h₂` hold for every filter, so that it
suffices to compare the `ω`-sequences of ordinals below `δ`. -/
theorem exists_sameSeq_iff {ℙ₁ ℙ₂ : ForcingNotion V} (hδ : IsInacc δ)
    (h₁ : ∀ G : Generic ℙ₁, G.chkEmb.Caught δ) (h₂ : ∀ G : Generic ℙ₂, G.chkEmb.Caught δ)
    (e : EndEmb V C) (hO : ∀ a : C, IsOrd a → ∃ b, a = e b) :
    SameSeqFilters ⟨C⟩ (fun i => e (seqParams ℙ₁ ℙ₂ δ i)) ↔
      ∃ (G₁ : Generic ℙ₁) (G₂ : Generic ℙ₂) (E₁ : EndEmb G₁.Ext C) (E₂ : EndEmb G₂.Ext C),
        (∀ x, E₁ (G₁.chkEmb x) = e x) ∧ (∀ x, E₂ (G₂.chkEmb x) = e x) ∧ SameSeq E₁ E₂ := by
  have hδO := hδ.1.1.1
  change (∃ g₁ g₂, GenIn (e ℙ₁.P) (e ℙ₁.R) (e (power ℙ₁.P)) g₁ ∧
    GenIn (e ℙ₂.P) (e ℙ₂.R) (e (power ℙ₂.P)) g₂ ∧ ∀ s, IsFunc s omega (e δ) →
      ((∃ t, t ∈ e (power (prod (prod omega δ) ℙ₁.P)) ∧ s = vlN g₁ t) ↔
        ∃ t, t ∈ e (power (prod (prod omega δ) ℙ₂.P)) ∧ s = vlN g₂ t)) ↔ _
  constructor
  · rintro ⟨g₁, g₂, h3, h4, h5⟩
    have key : ∀ {ℙ : ForcingNotion V} {g : C}, GenIn (e ℙ.P) (e ℙ.R) (e (power ℙ.P)) g →
        ∃ G : Generic ℙ, ∀ q, e q ∈ g ↔ q ∈ G := fun hg => by
      obtain ⟨G, hG⟩ := e.genIn_iff.1 hg
      exact ⟨G, fun q => (hG _).trans
        ⟨fun ⟨q', h6, h7⟩ => e.inj h7 ▸ h6, fun h6 => ⟨q, h6, rfl⟩⟩⟩
    obtain ⟨G₁, hg₁⟩ := key h3
    obtain ⟨G₂, hg₂⟩ := key h4
    have hF₁ : ∀ x, G₁.evEmb e hg₁ (G₁.chkEmb x) = e x := G₁.evEmb_chk _ hg₁
    have hF₂ : ∀ x, G₂.evEmb e hg₂ (G₂.chkEmb x) = e x := G₂.evEmb_chk _ hg₂
    refine ⟨G₁, G₂, _, _, hF₁, hF₂, .of_caught hδ (h₁ G₁) (h₂ G₂)
      (fun x => (hF₁ x).trans (hF₂ x).symm)
      (fun a ha => let ⟨b, hb⟩ := hO a ha; ⟨b, hb.trans (hF₁ b).symm⟩) fun s hs => ?_⟩
    rw [hF₁] at hs
    exact (G₁.exists_evEmb_iff _ hg₁ hs).trans ((h5 s hs).trans
      (G₂.exists_evEmb_iff _ hg₂ hs).symm)
  · rintro ⟨G₁, G₂, E₁, E₂, hE₁, hE₂, hS⟩
    -- the image of a filter, and the evaluation of names by it
    have key : ∀ {ℙ : ForcingNotion V} (G : Generic ℙ) (E : EndEmb G.Ext C),
        (∀ x, E (G.chkEmb x) = e x) → GenIn (e ℙ.P) (e ℙ.R) (e (power ℙ.P)) (E G.gen) ∧
          ∀ s, IsFunc s omega (e δ) → ((∃ a, E a = s) ↔
            ∃ t, t ∈ e (power (prod (prod omega δ) ℙ.P)) ∧ s = vlN (E G.gen) t) :=
        fun {ℙ} G E hE => by
      have hg : ∀ q, e q ∈ E G.gen ↔ q ∈ G := fun q => by
        rw [← hE, E.mem_iff]; exact G.chk_mem_gen
      have hE' : ∀ x, E x = G.evEmb e hg x := fun x => by
        obtain ⟨a, rfl⟩ := G.val_surjective x
        rw [Generic.evEmb_val, ← G.ev_gen, E.map_ev, hE]
      refine ⟨e.genIn_iff.2 ⟨G, fun x => ?_⟩, fun s hs => ?_⟩
      · rw [E.mem_map]
        exact ⟨fun ⟨y, hy, h4⟩ => by
          obtain ⟨q, hq, rfl⟩ := G.mem_gen.1 hy
          exact ⟨q, hq, h4.trans (hE q)⟩, fun ⟨q, hq, h4⟩ =>
            ⟨_, G.chk_mem_gen.2 hq, h4.trans (hE q).symm⟩⟩
      · rw [← G.exists_evEmb_iff e hg hs]; simp only [← hE']
    obtain ⟨h3, h4⟩ := key G₁ E₁ hE₁
    obtain ⟨h5, h6⟩ := key G₂ E₂ hE₂
    refine ⟨_, _, h3, h5, fun s hs => (h4 s hs).symm.trans (Iff.trans ?_ (h6 s hs))⟩
    constructor
    · rintro ⟨a, rfl⟩
      exact hS.left (G₁.chkEmb δ) a (G₁.chkEmb.isOrd_iff.2 hδO)
        (by rwa [← E₁.isFunc_iff, E₁.map_omega, hE₁])
    · rintro ⟨a, rfl⟩
      exact hS.right (G₂.chkEmb δ) a (G₂.chkEmb.isOrd_iff.2 hδO)
        (by rwa [← E₂.isFunc_iff, E₂.map_omega, hE₂])

end TwoFilters

/-- **Names for the partial order of the generic filters.** Two names have in each extension `V[G]`
the set of conditions and the order of `collapseFilters` as values. -/
theorem exists_names_collapseFilters {V : Type u} [L.Structure V] [IsZFC V] [Countable V]
    (ℙ : ForcingNotion V) (δ : V) : ∃ A R, ∀ G : Generic ℙ,
      G.val A = SymmetricCollapse.HP G.chkEmb δ ∧ G.val R = SymmetricCollapse.HR G.chkEmb δ := by
  obtain ⟨A, hA⟩ := exists_name_forall ℙ (n := 5) (Q := fun _ c => c 0 =
      sep (prod (c 1) (power (c 2))) fun z => GenIn (app (c 3) (pfst z)) (app (c 4) (pfst z))
        (app (c 5) (pfst z)) (psnd z)) (by prove_up)
    (fun i => chk ((![δ, colP δ, lam δ colP, lam δ colR, lam δ fun α => power (colP α)] :
      Fin 5 → V) i)) fun G => ⟨SymmetricCollapse.HP G.chkEmb δ, rfl⟩
  have hA' : ∀ G : Generic ℙ, G.val A = SymmetricCollapse.HP G.chkEmb δ := hA
  have hR' : ∀ G : Generic ℙ, SymmetricCollapse.HR G.chkEmb δ = sep (prod (G.val A) (G.val A))
      fun w => pfst (psnd w) ⊆ pfst (pfst w) ∧ psnd (psnd w) ⊆ psnd (pfst w) := fun G => by
    rw [hA']; rfl
  obtain ⟨R, hR⟩ := exists_name_forall ℙ (n := 1) (Q := fun _ c => c 0 = sep (prod (c 1) (c 1))
      fun w => pfst (psnd w) ⊆ pfst (pfst w) ∧ psnd (psnd w) ⊆ psnd (pfst w))
    (by prove_up) (fun _ => A) fun G => ⟨SymmetricCollapse.HR G.chkEmb δ, by
      simp only [Fin.cons_zero, Fin.cons_one]; exact hR' G⟩
  exact ⟨A, R, fun G => ⟨hA' G, (hR G).trans (hR' G).symm⟩⟩

end Larson2012
