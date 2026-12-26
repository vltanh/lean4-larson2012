module

public import Larson2012.Sharps.SharpTransfer
public import Larson2012.Sharps.SymmetricTransfer

/-!
# Hull pairs for a property of a symmetric extension (Section 7)

Let `l` be the supremum of an increasing sequence of Woodin cardinals of a countable model `V`. A
property of the reals of the symmetric extension by a generic filter for `Col(ω, <l)` and of a
parameter `p ∈ V` can be found in a hull pair `X ⊆ Y` of submodels of a transitive model `A`: the
collapse of `X` has a symmetric extension with this property whose reals are the reals of the
collapse of `Y` (`exists_hullPair_forced`). The model `A` is a transitive class of a model `N`, and
the images of `l` and `p` have the same properties in `A` and in `N` as `l` and `p` in `V`.

As a first application, the reals of the symmetric extension are the reals of the inner model that
they generate (`isRealsOf_symReals`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

variable {V : Type u} [L.Structure V] [IsZFC V]

/-- **Hull pairs in elementarily equivalent models.** Let `δ_0 < δ_1 < …` be Woodin cardinals with
the supremum `l`, and `c₀` a parameter. There is a hull pair in a transitive model `A` of a model
`N`, with elements `δ', l', c'` of `A` that have the same properties in `A` and in `N` as `δ, l, c₀`
in `V`, such that `c' ∈ X`. -/
theorem exists_hullPair_elem₂ [Countable V] {δ l c₀ : V}
    (hδ : ∀ n, n ∈ (omega : V) → IsWoodin (app δ n))
    (hinc : ∀ n, n ∈ (omega : V) → app δ n ∈ app δ (succ n))
    (hsup : ∀ ξ, ξ ∈ l ↔ ∃ n, n ∈ (omega : V) ∧ ξ ∈ app δ n) :
    ∃ (A N : Type u) (_ : L.Structure A) (_ : L.Structure N) (_ : IsZFC A) (_ : IsZFC N)
      (_ : Countable A) (_ : Countable N) (i : EndEmb A N) (δ' l' c' : A)
      (P : HullPair i δ' l'), c' ∈ P.X ∧
      ∀ Q : ∀ B : ZModel.{u}, B → B → B → Prop,
        (UP fun B (c : Fin 3 → B) => Q B (c 0) (c 1) (c 2)) →
        (Q ⟨A⟩ δ' l' c' ↔ Q ⟨V⟩ δ l c₀) ∧ (Q ⟨N⟩ (i δ') (i l') (i c') ↔ Q ⟨V⟩ δ l c₀) := by
  have hlim : IsLim l := isLim_of_sup (fun n hn => (hδ n hn).1.1.1) hinc hsup
  obtain ⟨γ, hγ, hlγ, -⟩ := exists_card (Vs l)
  obtain ⟨κ, hκ, hγκ⟩ := exists_smallCard_mem hγ.1
  have hlκ : ∀ w, w ∈ Vs l → SizeLt (power w) κ := fun w hw =>
    ⟨γ, hγκ, (leC_of_subset (isTrans_Vs hlim.1 _ (power_mem_Vs hlim hw))).trans hlγ⟩
  obtain ⟨W, _, _, _, e, Θ, hΘ, hp, hcl, hr⟩ :=
    exists_reflecting_extension hκ.1 (opair (opair δ l) c₀)
  let f := levelEmb hr
  have : IsZFC (setSub (Vs Θ)) := by
    have : setSub (Vs Θ) ⊨ ZFC := (f.theory_model_iff ZFC).2 models_ZFC
    infer_instance
  have hop : ∀ x y, e (opair x y) = opair (e x) (e y) := fun x y =>
    UT.map_eq (f := fun _ c => opair (c 0) (c 1)) (by prove_up) e ![x, y]
  have hop' : ∀ {x y : W}, opair x y ∈ Vs Θ → x ∈ Vs Θ ∧ y ∈ Vs Θ := fun {x y} h =>
    have h1 := isTrans_Vs hΘ.1 _ h (upair x y) (by simp [opair])
    ⟨isTrans_Vs hΘ.1 _ h1 _ (by simp), isTrans_Vs hΘ.1 _ h1 _ (by simp)⟩
  rw [hop, hop] at hp
  obtain ⟨⟨h1, h2⟩, h4⟩ := And.imp hop' id (hop' hp)
  have hQ : ∀ Q : ∀ B : ZModel.{u}, B → B → B → Prop,
      (UP fun B (c : Fin 3 → B) => Q B (c 0) (c 1) (c 2)) →
        (Q ⟨W⟩ (e δ) (e l) (e c₀) ↔ Q ⟨V⟩ δ l c₀) := fun Q hQ => hQ.map_iff e ![δ, l, c₀]
  have hW : ∀ n, n ∈ (omega : W) → IsWoodin (app (e δ) n) :=
    (hQ (fun B δ _ _ => ∀ n, n ∈ (omega : B) → IsWoodin (app δ n))
      (by unfold IsWoodin; prove_up)).2 hδ
  have h0 := (hW _ empty_mem_omega).1.1.1
  have hb : (upair ∅ ∅ : W) ∈ condQ (app (e δ) ∅) :=
    mem_condQ.2 ⟨one_mem_Vs h0, isStat_one, fun z hz => by
      obtain rfl : z = ∅ := by simpa using hz
      exact leC_of_subset fun w hw => (notMem_empty w hw).elim⟩
  obtain ⟨P, -, h6, -⟩ := exists_hullPair_level (δ := ⟨e δ, h1⟩) (l := ⟨e l, h2⟩)
    (b := ⟨upair ∅ ∅, one_mem_Vs hΘ⟩) (c₀ := ⟨e c₀, h4⟩) hΘ hcl (fun n hn => (hW n hn).hasStrongEmb)
    ((hQ (fun B δ _ _ => ∀ n, n ∈ (omega : B) → app δ n ∈ app δ (succ n)) (by prove_up)).2 hinc)
    ((UP.map_iff (P := fun B (c : Fin 2 → B) => ∀ w, w ∈ Vs (c 0) → SizeLt (power w) (c 1))
      (by unfold SizeLt; prove_up) e ![l, κ]).2 hlκ)
    ((hQ (fun B δ l _ => ∀ ξ, ξ ∈ l ↔ ∃ n, n ∈ (omega : B) ∧ ξ ∈ app δ n) (by prove_up)).2 hsup) hb
  refine ⟨setSub (Vs Θ), W, _, _, inferInstance, inferInstance, ?_, inferInstance, _, _, _, _, P,
    h6, fun Q hQ' => ⟨?_, hQ Q hQ'⟩⟩
  · exact inferInstanceAs (Countable {x // x ∈ setSub (Vs Θ)})
  · rw [← hQ Q hQ']
    exact (hQ'.map_iff f ![⟨e δ, h1⟩, ⟨e l, h2⟩, ⟨e c₀, h4⟩]).symm

/-- **A property of a symmetric extension in a hull pair.** If the property `Φ` holds in an
extension by `Col(ω, <l)` for the set of the reals of the symmetric extension and for `p ∈ V`, then
there are a hull pair `X ⊆ Y` for a transitive model `A` in a model `N`, elements `l', p'` of `A`
with the same properties in `A` and in `N` as `l, p` in `V`, and an extension of the collapse of `X`
that has the property `Φ` for `p'` and whose symmetric reals are the reals of the collapse of `Y`.
-/
theorem exists_hullPair_forced [Countable V] {δ l p : V}
    (hδ : ∀ n, n ∈ (omega : V) → IsWoodin (app δ n))
    (hinc : ∀ n, n ∈ (omega : V) → app δ n ∈ app δ (succ n))
    (hsup : ∀ ξ, ξ ∈ l ↔ ∃ n, n ∈ (omega : V) ∧ ξ ∈ app δ n)
    {Φ : ∀ B : ZModel.{u}, B → B → Prop} (hΦ : UP fun B (c : Fin 2 → B) => Φ B (c 0) (c 1))
    (H : Generic (levyCol l)) (h : Φ ⟨H.Ext⟩ (symReals H) (H.chkEmb p)) :
    ∃ (A N : Type u) (_ : L.Structure A) (_ : L.Structure N) (_ : IsZFC A) (_ : IsZFC N)
      (_ : Countable A) (_ : Countable N) (i : EndEmb A N) (δ' l' p' : A)
      (P : HullPair i δ' l') (hp : p' ∈ P.X) (H₁ : Generic (levyCol P.lX)) (E : EndEmb H₁.Ext N),
      (∀ Q : ∀ B : ZModel.{u}, B → B → Prop, (UP fun B (c : Fin 2 → B) => Q B (c 0) (c 1)) →
        (Q ⟨A⟩ l' p' ↔ Q ⟨V⟩ l p) ∧ (Q ⟨N⟩ (i l') (i p') ↔ Q ⟨V⟩ l p)) ∧
      (∀ a, E (H₁.chkEmb a) = P.cX a) ∧ E (symReals H₁) = P.cY (Rl P.Y) ∧
        Φ ⟨H₁.Ext⟩ (symReals H₁) (H₁.chkEmb ⟨p', hp⟩) := by
  obtain ⟨F, hF, hF'⟩ := exists_forced (Φ := fun B R x _ _ => Φ B R x)
    (hΦ.subst (t := ![fun _ c => c 0, fun _ c => c 1]) fun i => by
      fin_cases i <;> dsimp <;> prove_up)
  obtain ⟨q, -, hq⟩ := ((hF' V l p p p).2 H).1 h
  obtain ⟨A, N, sA, sN, zA, zN, kA, kN, i, δ', l', c', P, hc, hQ⟩ :=
    exists_hullPair_elem₂ (c₀ := opair q p) hδ hinc hsup
  -- the parameters
  have hc1 : c' = opair (pfst c') (psnd c') := ((hQ (fun _ _ _ c => c = opair (pfst c) (psnd c))
    (by prove_up)).1).2 (by rw [pfst_opair, psnd_opair])
  have hc2 : pfst c' ∈ P.X ∧ psnd c' ∈ P.X :=
    ⟨UT.mem_sub (f := fun _ c => pfst (c 0)) (by prove_up) P.X ![c'] fun j => by
      fin_cases j; exact hc, UT.mem_sub (f := fun _ c => psnd (c 0)) (by prove_up) P.X ![c']
        fun j => by fin_cases j; exact hc⟩
  have hFA : F ⟨A⟩ (pfst c') l' (psnd c') (psnd c') (psnd c') :=
    ((hQ (fun B _ l c => F B (pfst c) l (psnd c) (psnd c) (psnd c))
      (hF.subst (t := ![fun _ c => pfst (c 2), fun _ c => c 1, fun _ c => psnd (c 2),
        fun _ c => psnd (c 2), fun _ c => psnd (c 2)]) fun i => by
          fin_cases i <;> dsimp <;> prove_up)).1).2 (by rwa [pfst_opair, psnd_opair])
  let q' : P.X := ⟨pfst c', hc2.1⟩
  let p' : P.X := ⟨psnd c', hc2.2⟩
  have hFX : F ⟨P.X⟩ q' P.lX p' p' p' := (hF.map_iff (Sub.inc P.X) ![q', P.lX, p', p', p']).1 hFA
  have hinc' : ∀ n, n ∈ (omega : A) → app δ' n ∈ app δ' (succ n) :=
    ((hQ (fun B δ _ _ => ∀ n, n ∈ (omega : B) → app δ n ∈ app δ (succ n)) (by prove_up)).1).2 hinc
  have hs' : ∀ α, α ∈ l' → SizeLt (Vs α) l' :=
    ((hQ (fun B _ l _ => ∀ α, α ∈ l → SizeLt (Vs α) l) (by unfold SizeLt; prove_up)).1).2
      fun α hα => sizeLt_Vs_of_sup hδ hsup hα
  obtain ⟨H₁, E, hq₁, hE, hR⟩ := P.exists_symReals_eq hinc' hs' ((hF' _ _ _ _ _).1 _ hFX)
  have h2 := ((hF' _ _ _ _ _).2 H₁).2 ⟨_, hq₁, hFX⟩
  refine ⟨A, N, sA, sN, zA, zN, kA, kN, i, δ', l', psnd c', P, hc2.2, H₁, E, fun Q hQ' => ?_, hE,
    hR, h2⟩
  have h1 := hQ (fun B _ l c => Q B l (psnd c)) (hQ'.subst (t := ![fun _ c => c 1,
    fun _ c => psnd (c 2)]) fun i => by fin_cases i <;> dsimp <;> prove_up)
  rw [psnd_opair] at h1
  refine ⟨h1.1, ?_⟩
  rw [← h1.2, i.map_psnd]

/-- **The reals of the symmetric extension** by `Col(ω, <l)` are the reals of `L(ℝ*)`, for the set
`ℝ*` of these reals. -/
theorem isRealsOf_symReals [Countable V] {δ l : V}
    (hδ : ∀ n, n ∈ (omega : V) → IsWoodin (app δ n))
    (hinc : ∀ n, n ∈ (omega : V) → app δ n ∈ app δ (succ n))
    (hsup : ∀ ξ, ξ ∈ l ↔ ∃ n, n ∈ (omega : V) ∧ ξ ∈ app δ n) (H : Generic (levyCol l)) :
    IsRealsOf (symReals H) := by
  by_contra hcon
  obtain ⟨A, N, _, _, _, _, _, _, i, δ', l', p', P, hp, H₁, E, -, hE, hR, h1⟩ :=
    exists_hullPair_forced (p := (∅ : V)) (Φ := fun _ R _ => ¬ IsRealsOf R) hδ hinc hsup
      (by prove_up) H hcon
  refine h1 ⟨symReals_subset H₁, fun r hr ⟨α, hα, hrα⟩ => ?_⟩
  -- the ordinal `α` belongs to the collapse of `Y`
  obtain ⟨α, rfl⟩ := H₁.exists_eq_chk_of_isOrd hα
  obtain ⟨β, hβ, h2⟩ := P.exists_ord_eq (H₁.chkEmb.isOrd_iff.1 hα)
  have h3 := E.mem_iff.2 hrα
  rw [E.map_Lv, hR, hE, h2, ← P.cY.map_Lv] at h3
  obtain ⟨r', hr', h4⟩ := P.cY.mem_map.1 h3
  rw [← E.mem_iff, hR, h4, P.cY.mem_iff, ← P.cY_mem_Rl, ← h4]
  exact mem_Rl.2 (E.isReal_iff.2 (mem_Rl.1 hr))

end Larson2012
