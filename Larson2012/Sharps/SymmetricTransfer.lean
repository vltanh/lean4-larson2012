module

public import Larson2012.Sharps.HullPairLevels
public import SetModel.Reflection.HullLevel

/-!
# From the reals of a symmetric extension to the reals

Let `l` be the supremum of a sequence of Woodin cardinals `δ_0 < δ_1 < …`. A property of the set of
the reals of the symmetric extension by `Col(ω, <l)`, of two reals of `V` and of an ordinal that is
absolute between a model and its end extensions holds in `V` for the set of the reals of `V`, the
same two reals and some ordinal (`AbsProp.transfer`).

The proof takes a hull pair `X ⊆ Y` (`exists_hullPair_elem`). The reals of the collapse of `Y` are
the reals of a symmetric extension of the collapse of `X` (`HullPair.exists_symReals_eq`), and the
ordinals of the collapse of `X` are ordinals of the collapse of `Y`. So the property holds in `Y`
for the set of all reals.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

section Hull

variable {V : Type u} [L.Structure V]

/-- A level that reflects all formulas is an elementary submodel. -/
noncomputable def levelEmb [IsZF V] {Θ : V}
    (hr : ∀ (n : ℕ) (φ : L.BoundedFormula Empty n), Reflects φ Θ) : setSub (Vs Θ) ↪ₑ[L] V :=
  elemOf (fun x => (x : V)) fun _ φ x =>
    (hr _ φ _ fun i => (x i).property).symm.trans (rIn_iff φ x)

variable [IsZFC V]

/-- **Hull pairs in elementarily equivalent models.** Let `δ_0 < δ_1 < …` be Woodin cardinals with
the supremum `l`, `b` a condition of the countable tower at `δ_0` and `c₀` a parameter. There is a
hull pair in a model `A` with elements `δ', l', b', c'` that have the same properties as
`δ, l, b, c₀`, such that `b', c' ∈ X` and `b'` belongs to the first filter. -/
theorem exists_hullPair_elem [Countable V] {δ l b c₀ : V}
    (hδ : ∀ n, n ∈ (omega : V) → IsWoodin (app δ n))
    (hinc : ∀ n, n ∈ (omega : V) → app δ n ∈ app δ (succ n))
    (hsup : ∀ ξ, ξ ∈ l ↔ ∃ n, n ∈ (omega : V) ∧ ξ ∈ app δ n) (hb : b ∈ condQ (app δ ∅)) :
    ∃ (A N : Type u) (_ : L.Structure A) (_ : L.Structure N) (_ : IsZFC A) (_ : IsZFC N)
      (_ : Countable A) (_ : Countable N) (i : EndEmb A N) (δ' l' b' c' : A)
      (P : HullPair i δ' l'), b' ∈ P.X ∧ c' ∈ P.X ∧ P.tr (sUnion b') ∈ b' ∧
      ∀ Q : ∀ B : ZModel.{u}, B → B → B → B → Prop,
        (UP fun B (c : Fin 4 → B) => Q B (c 0) (c 1) (c 2) (c 3)) →
          (Q ⟨A⟩ δ' l' b' c' ↔ Q ⟨V⟩ δ l b c₀) := by
  have hlim : IsLim l := isLim_of_sup (fun n hn => (hδ n hn).1.1.1) hinc hsup
  obtain ⟨γ, hγ, hlγ, -⟩ := exists_card (Vs l)
  obtain ⟨κ, hκ, hγκ⟩ := exists_smallCard_mem hγ.1
  have hlκ : ∀ w, w ∈ Vs l → SizeLt (power w) κ := fun w hw =>
    ⟨γ, hγκ, (leC_of_subset (isTrans_Vs hlim.1 _ (power_mem_Vs hlim hw))).trans hlγ⟩
  obtain ⟨W, _, _, _, e, Θ, hΘ, hp, hcl, hr⟩ :=
    exists_reflecting_extension hκ.1 (opair (opair δ l) (opair b c₀))
  let f := levelEmb hr
  have : IsZFC (setSub (Vs Θ)) := by
    have : setSub (Vs Θ) ⊨ ZFC := (f.theory_model_iff ZFC).2 models_ZFC
    infer_instance
  have hop : ∀ x y, e (opair x y) = opair (e x) (e y) := fun x y =>
    UT.map_eq (f := fun _ c => opair (c 0) (c 1)) (by prove_up) e ![x, y]
  have hop' : ∀ {x y : W}, opair x y ∈ Vs Θ → x ∈ Vs Θ ∧ y ∈ Vs Θ := fun {x y} h =>
    have h1 := isTrans_Vs hΘ.1 _ h (upair x y) (by simp [opair])
    ⟨isTrans_Vs hΘ.1 _ h1 _ (by simp), isTrans_Vs hΘ.1 _ h1 _ (by simp)⟩
  rw [hop, hop, hop] at hp
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := And.imp hop' hop' (hop' hp)
  have hQ : ∀ Q : ∀ B : ZModel.{u}, B → B → B → B → Prop,
      (UP fun B (c : Fin 4 → B) => Q B (c 0) (c 1) (c 2) (c 3)) →
        (Q ⟨W⟩ (e δ) (e l) (e b) (e c₀) ↔ Q ⟨V⟩ δ l b c₀) := fun Q hQ =>
    hQ.map_iff e ![δ, l, b, c₀]
  have hW : ∀ n, n ∈ (omega : W) → IsWoodin (app (e δ) n) :=
    (hQ (fun B δ _ _ _ => ∀ n, n ∈ (omega : B) → IsWoodin (app δ n))
      (by unfold IsWoodin; prove_up)).2 hδ
  obtain ⟨P, h5, h6, h7⟩ := exists_hullPair_level (δ := ⟨e δ, h1⟩) (l := ⟨e l, h2⟩)
    (b := ⟨e b, h3⟩) (c₀ := ⟨e c₀, h4⟩) hΘ hcl (fun n hn => (hW n hn).hasStrongEmb)
    ((hQ (fun B δ _ _ _ => ∀ n, n ∈ (omega : B) → app δ n ∈ app δ (succ n)) (by prove_up)).2 hinc)
    ((UP.map_iff (P := fun B (c : Fin 2 → B) => ∀ w, w ∈ Vs (c 0) → SizeLt (power w) (c 1))
      (by unfold SizeLt; prove_up) e ![l, κ]).2 hlκ)
    ((hQ (fun B δ l _ _ => ∀ ξ, ξ ∈ l ↔ ∃ n, n ∈ (omega : B) ∧ ξ ∈ app δ n) (by prove_up)).2 hsup)
    ((hQ (fun _ δ _ b _ => b ∈ condQ (app δ ∅)) (by prove_up)).2 hb)
  refine ⟨setSub (Vs Θ), W, _, _, inferInstance, inferInstance, ?_, inferInstance, _, _, _, _, _, P,
    h5, h6, h7, fun Q hQ' => ?_⟩
  · exact inferInstanceAs (Countable {x // x ∈ setSub (Vs Θ)})
  · rw [← hQ Q hQ']
    exact (hQ'.map_iff f ![⟨e δ, h1⟩, ⟨e l, h2⟩, ⟨e b, h3⟩, ⟨e c₀, h4⟩]).symm

end Hull

/-! ### Properties of the reals of the symmetric extension -/

/-- The set of the reals of the symmetric extension of `V` that is given by the filter `H` on
`Col(ω, <l)`: the reals of the extensions by the restrictions of `H` to `Col(ω, <α)`, `α < l`. -/
noncomputable def symReals {V : Type u} [L.Structure V] [IsZF V] {l : V}
    (H : Generic (levyCol l)) : H.Ext := symR (H.chkEmb l) (H.chkEmb (symD l)) H.gen

theorem symReals_subset {V : Type u} [L.Structure V] [IsZF V] {l : V} (H : Generic (levyCol l)) :
    symReals H ⊆ Rl H.Ext := fun y h => by
  unfold symReals symR at h; rw [mem_sep] at h; exact h.1

/-- A property of four variables that one formula defines in all models of ZF, and that is absolute
between a model and its end extensions. -/
structure AbsProp (Φ : ∀ B : ZModel.{u}, B → B → B → B → Prop) : Prop where
  up : UP fun B (c : Fin 4 → B) => Φ B (c 0) (c 1) (c 2) (c 3)
  iff : ∀ {A N : Type u} [L.Structure A] [L.Structure N] [IsZF A] [IsZF N] (e : EndEmb A N)
    (R x r γ : A), Φ ⟨N⟩ (e R) (e x) (e r) (e γ) ↔ Φ ⟨A⟩ R x r γ

variable {Φ : ∀ B : ZModel.{u}, B → B → B → B → Prop}

/-- One formula defines, in all models, the conditions of `Col(ω, <l)` that force a property of the
reals of the symmetric extension and of the elements `x, r, γ` of the model. -/
theorem exists_forced (hΦ : UP fun B (c : Fin 4 → B) => Φ B (c 0) (c 1) (c 2) (c 3)) :
    ∃ F : ∀ B : ZModel.{u}, B → B → B → B → B → Prop,
      (UP fun B (c : Fin 5 → B) => F B (c 0) (c 1) (c 2) (c 3) (c 4)) ∧
      ∀ (V : Type u) [L.Structure V] [IsZF V] (l x r γ : V),
        (∀ q, F ⟨V⟩ q l x r γ → q ∈ colP l) ∧ ∀ H : Generic (levyCol l),
          Φ ⟨H.Ext⟩ (symReals H) (H.chkEmb x) (H.chkEmb r) (H.chkEmb γ) ↔
          ∃ q, q ∈ H ∧ F ⟨V⟩ q l x r γ := by
  obtain ⟨φ, hφ⟩ : UP fun B (c : Fin 6 → B) =>
      Φ B (symR (c 3) (c 4) (c 5)) (c 0) (c 1) (c 2) :=
    hΦ.subst (t := ![fun _ c => symR (c 3) (c 4) (c 5), fun _ c => c 0, fun _ c => c 1,
      fun _ c => c 2]) fun i => by fin_cases i <;> dsimp <;> prove_up
  let v : ∀ {V : Type u} [L.Structure V] [IsZF V], V → V → V → V → Fin 6 → V := fun l x r γ =>
    ![chk x, chk r, chk γ, chk l, chk (symD l), genN (colP l)]
  refine ⟨fun B q l x r γ => Forces (colP l) (colR l) φ q (v l x r γ), ?_,
    fun V _ _ l x r γ => ⟨fun q h => h.mem, fun H => ?_⟩⟩
  · refine (UP.forces φ (m := 5) (f := fun _ c => colP (c 1)) (g := fun _ c => colR (c 1))
      (h := fun _ c => c 0) (v := ![fun _ c => chk (c 2), fun _ c => chk (c 3),
        fun _ c => chk (c 4), fun _ c => chk (c 1), fun _ c => chk (symD (c 1)),
        fun _ c => genN (colP (c 1))]) (by prove_up) (by prove_up) (by prove_up)
        fun i => ?_).congr fun B c =>
          iff_of_eq (congrArg (Forces (colP (c 1)) (colR (c 1)) φ (c 0)) ?_)
    · fin_cases i <;>
        (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val]; prove_up)
    · ext i; fin_cases i <;> rfl
  · exact (hφ ⟨H.Ext⟩ fun i => H.val (v l x r γ i)).trans (H.realize_iff φ _)

/-- The collapse of `Y` gives the reals of a symmetric extension of the collapse of `X`. -/
theorem _root_.SetModel.HullPair.exists_symReals_eq {A N : Type u} [L.Structure A] [L.Structure N]
    [IsZFC A] [IsZFC N] [Countable A] {i : EndEmb A N} {δ l : A} (P : HullPair i δ l)
    (hinc : ∀ n, n ∈ (omega : A) → app δ n ∈ app δ (succ n))
    (hs : ∀ α, α ∈ l → SizeLt (Vs α) l) {q : P.X} (hq : q ∈ colP P.lX) :
    ∃ (H : Generic (levyCol P.lX)) (E : EndEmb H.Ext N), q ∈ H ∧ (∀ a, E (H.chkEmb a) = P.cX a) ∧
    E (symReals H) = P.cY (Rl P.Y) := by
  obtain ⟨H, E, h1, h2, h3⟩ := P.exists_filter hinc hs hq
  refine ⟨H, E, h1, h2, SetModel.ext fun y => ⟨fun h => ?_, fun h => ?_⟩⟩
  · obtain ⟨y, hy, rfl⟩ := E.mem_map.1 h
    have h4 := E.mem_Rl_iff.2 (symReals_subset H y hy)
    obtain ⟨r, h5⟩ := (h3 _ h4).1 h
    rw [h5]; exact P.cY.mem_iff.2 (P.cY_mem_Rl.1 (h5 ▸ h4))
  · obtain ⟨r, hr, rfl⟩ := P.cY.mem_map.1 h
    exact (h3 _ (P.cY_mem_Rl.2 hr)).2 ⟨r, rfl⟩

/-- The supremum of a sequence of inaccessible cardinals is a strong limit. -/
theorem sizeLt_Vs_of_sup {V : Type u} [L.Structure V] [IsZFC V] {δ l : V}
    (hδ : ∀ n, n ∈ (omega : V) → IsWoodin (app δ n))
    (hsup : ∀ ξ, ξ ∈ l ↔ ∃ n, n ∈ (omega : V) ∧ ξ ∈ app δ n) {α : V} (hα : α ∈ l) :
    SizeLt (Vs α) l := by
  obtain ⟨n, hn, h⟩ := (hsup α).1 hα
  obtain ⟨β, hβ, h1⟩ := (hδ n hn).1.sizeLt_Vs h
  exact ⟨β, (hsup β).2 ⟨n, hn, hβ⟩, h1⟩

/-- **The transfer from a symmetric extension.** Let `l` be the supremum of the Woodin cardinals
`δ_0 < δ_1 < …`. If an absolute property holds in the extension by `Col(ω, <l)` for the set of the
reals of the symmetric extension, two reals `x, r` of `V` and an ordinal, then it holds in `V` for
the set of the reals of `V`, the same `x, r` and an ordinal. -/
theorem AbsProp.transfer (hΦ : AbsProp Φ) {V : Type u} [L.Structure V] [IsZFC V] [Countable V]
    {δ l x r γ : V} (hδ : ∀ n, n ∈ (omega : V) → IsWoodin (app δ n))
    (hinc : ∀ n, n ∈ (omega : V) → app δ n ∈ app δ (succ n))
    (hsup : ∀ ξ, ξ ∈ l ↔ ∃ n, n ∈ (omega : V) ∧ ξ ∈ app δ n) (hx : x ∈ Rl V) (hr : r ∈ Rl V)
    (hγ : IsOrd γ) (H : Generic (levyCol l))
    (h : Φ ⟨H.Ext⟩ (symReals H) (H.chkEmb x) (H.chkEmb r) (H.chkEmb γ)) :
    ∃ γ', IsOrd γ' ∧ Φ ⟨V⟩ (Rl V) x r γ' := by
  obtain ⟨F, hF, hF'⟩ := exists_forced hΦ.up
  obtain ⟨q, -, hq⟩ := ((hF' V l x r γ).2 H).1 h
  have h0 := (hδ _ empty_mem_omega).1.1.1
  obtain ⟨A, N, _, _, _, _, _, _, i, δ', l', b', c', P, -, hc, -, hQ⟩ :=
    exists_hullPair_elem (b := upair ∅ ∅) (c₀ := opair (opair q x) (opair r γ)) hδ hinc hsup
      (mem_condQ.2 ⟨one_mem_Vs h0, isStat_one, fun z hz => by
        obtain rfl : z = ∅ := by simpa using hz
        exact leC_of_subset fun w hw => (notMem_empty w hw).elim⟩)
  -- the properties of the parameters
  obtain ⟨Q₀, hQ₀, hQ₀'⟩ : ∃ Q₀ : ∀ B : ZModel.{u}, B → B → Prop,
      (UP fun B (c : Fin 2 → B) => Q₀ B (c 0) (c 1)) ∧ ∀ (B : ZModel.{u}) (l c : B), Q₀ B l c ↔
        F B (pfst (pfst c)) l (psnd (pfst c)) (pfst (psnd c)) (psnd (psnd c)) ∧
          psnd (pfst c) ∈ Rl B ∧ pfst (psnd c) ∈ Rl B ∧ IsOrd (psnd (psnd c)) := by
    refine ⟨_, (hF.subst (t := ![fun _ c => pfst (pfst (c 1)), fun _ c => c 0,
      fun _ c => psnd (pfst (c 1)), fun _ c => pfst (psnd (c 1)), fun _ c => psnd (psnd (c 1))])
        fun i => by fin_cases i <;> dsimp <;> prove_up).and ?_, fun B l c => Iff.rfl⟩
    prove_up
  have h1 : Q₀ ⟨V⟩ l (opair (opair q x) (opair r γ)) := by
    rw [hQ₀']; simp only [pfst_opair, psnd_opair]; exact ⟨hq, hx, hr, hγ⟩
  have h2 : Q₀ ⟨A⟩ l' c' := (hQ (fun B _ l _ c => Q₀ B l c)
    (hQ₀.subst (t := ![fun _ c => c 1, fun _ c => c 3])
      fun i => by fin_cases i <;> dsimp <;> prove_up)).2 h1
  let c : P.X := ⟨c', hc⟩
  have h3 : Q₀ ⟨P.X⟩ P.lX c := (hQ₀.map_iff (Sub.inc P.X) ![P.lX, c]).1 h2
  obtain ⟨h3, h4, h5, h6⟩ := (hQ₀' _ _ _).1 h3
  have hinc' : ∀ n, n ∈ (omega : A) → app δ' n ∈ app δ' (succ n) :=
    (hQ (fun B δ _ _ _ => ∀ n, n ∈ (omega : B) → app δ n ∈ app δ (succ n)) (by prove_up)).2 hinc
  have hs' : ∀ α, α ∈ l' → SizeLt (Vs α) l' :=
    (hQ (fun B _ l _ _ => ∀ α, α ∈ l → SizeLt (Vs α) l) (by unfold SizeLt; prove_up)).2
      fun α hα => sizeLt_Vs_of_sup hδ hsup hα
  obtain ⟨H₁, E, hq₁, hE, hR⟩ := P.exists_symReals_eq hinc' hs' ((hF' _ _ _ _ _).1 _ h3)
  obtain ⟨β, hβ, h7⟩ := P.exists_ord_eq h6
  have h8 := (hΦ.iff E _ _ _ _).2 (((hF' _ _ _ _ _).2 H₁).2 ⟨_, hq₁, h3⟩)
  rw [hE, hE, hE, hR, ← P.cY_j_real h4, ← P.cY_j_real h5, h7] at h8
  have h9 := (hΦ.iff P.cY _ _ _ _).1 h8
  -- the statement in `V` for the parameter
  have hS : UP fun B (d : Fin 4 → B) => ∃ γ', IsOrd γ' ∧
      Φ B (Rl B) (psnd (pfst (d 3))) (pfst (psnd (d 3))) γ' :=
    .ex (.and (by prove_up) (hΦ.up.subst (t := ![fun B _ => Rl B,
      fun _ c => psnd (pfst (c 3)), fun _ c => pfst (psnd (c 3)), fun _ c => c 4])
        fun i => by fin_cases i <;> dsimp <;> prove_up))
  have h10 : P.j (psnd (pfst c)) = psnd (pfst (P.j c)) :=
    UT.map_eq (f := fun _ c => psnd (pfst (c 0))) (by prove_up) P.j ![c]
  have h11 : P.j (pfst (psnd c)) = pfst (psnd (P.j c)) :=
    UT.map_eq (f := fun _ c => pfst (psnd (c 0))) (by prove_up) P.j ![c]
  rw [h10, h11] at h9
  have h12 := (hQ (fun B _ _ _ c => ∃ γ', IsOrd γ' ∧ Φ B (Rl B) (psnd (pfst c)) (pfst (psnd c)) γ')
    hS).1 <| (hS.map_iff (Sub.inc P.Y) ![P.j c, P.j c, P.j c, P.j c]).2 ⟨β, hβ, h9⟩
  simpa only [pfst_opair, psnd_opair] using h12

end Larson2012
