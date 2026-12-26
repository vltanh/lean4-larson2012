module

public import Larson2012.Sharps.WoodinSequences

/-!
# The limit model of Section 7

Let `λ` be the supremum of an increasing sequence `⟨δ_i : i < ω⟩` of Woodin cardinals, let `α > λ`
be a limit ordinal, and let `G ⊆ ℙ_{<α}` be a generic filter whose traces `G_i = G ∩ ℚ_{<δ_i}` are
generic. The direct limit `N` of the ultrapowers `Ult(V, G_i)` under the factor embeddings is
realized as an elementary submodel of `Ult(V, G)`: the union of the images of the `Ult(V, G_i)`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

/-- The union of a directed family of images of elementary embeddings is an elementary substructure,
by the Tarski–Vaught test. -/
theorem isElementary_of_directed {ι M : Type u} [L.Structure M] [Nonempty ι] {A : ι → Type u}
    [∀ i, L.Structure (A i)] (k : ∀ i, A i ↪ₑ[L] M)
    (hk : ∀ i j, ∃ l, Set.range (k i) ⊆ Set.range (k l) ∧ Set.range (k j) ⊆ Set.range (k l)) :
    (classSub fun u => ∃ i, u ∈ Set.range (k i)).IsElementary := by
  refine Substructure.isElementary_of_exists _ fun n φ x a h => ?_
  have h1 : ∀ m (y : Fin m → classSub fun u => ∃ i, u ∈ Set.range (k i)),
      ∃ i, ∀ t, (y t : M) ∈ Set.range (k i) := by
    intro m
    induction m with
    | zero => exact fun _ => ⟨Classical.arbitrary ι, fun t => t.elim0⟩
    | succ m ih =>
      intro y
      obtain ⟨i, hi⟩ := ih (Fin.init y)
      obtain ⟨j, hj⟩ := (y (Fin.last m)).2
      obtain ⟨l, h2, h3⟩ := hk i j
      exact ⟨l, fun t => Fin.lastCases (h3 hj) (fun t => h2 (hi t)) t⟩
  obtain ⟨i, hi⟩ := h1 n x
  choose y hy using hi
  have h2 : (∃' φ).Realize (default : Empty → M) (k i ∘ y) := by
    refine BoundedFormula.realize_ex.2 ⟨a, ?_⟩
    rwa [show k i ∘ y = ((↑) : _ → M) ∘ x from funext hy]
  obtain ⟨b, h3⟩ := BoundedFormula.realize_ex.1 (((k i).map_boundedFormula (∃' φ)
    (default : Empty → A i) y).1 (by rwa [Subsingleton.elim (k i ∘ default) default]))
  refine ⟨⟨k i b, i, b, rfl⟩, ?_⟩
  have h4 := ((k i).map_boundedFormula φ (default : Empty → A i) (Fin.snoc y b)).2 h3
  rw [Subsingleton.elim (k i ∘ default) default, Fin.comp_snoc,
    show k i ∘ y = ((↑) : _ → M) ∘ x from funext hy] at h4
  exact h4

variable {V : Type u} [L.Structure V] [IsZFC V]

theorem tow_some_subset_none {κ : V} (α : V) : tow (some κ) α ⊆ tow none α := fun _ hb =>
  mem_tow_none.2 ⟨(mem_tow.1 hb).1, (mem_tow.1 hb).2.1⟩

section SubGeneric

variable {o o' : Option V} {α β : V} {h : Suits o β} {h' : Suits o' α} {G : Generic (towF o β h)}
  {G' : Generic (towF o' α h')}

/-- The version of `los_factor_iff` for towers with different parameters: a formula holds of
functions with domains in `G' ⊆ G` in `Ult(V, G)` if and only if it holds of them in `Ult(V, G')`.
-/
theorem los_subGeneric_iff (hG : ∀ a, a ∈ G' → a ∈ G) {k : ℕ} (φ : L.BoundedFormula Empty k)
    {f a : Fin k → V} (ha : ∀ i, a i ∈ G') (hf : ∀ i, IsFn (f i) (a i)) :
    φ.Realize Empty.elim (fun i => cl G (f i)) ↔ φ.Realize Empty.elim fun i => cl G' (f i) := by
  have h1 : ∀ ψ : L.BoundedFormula Empty k, ψ.Realize Empty.elim (fun i => cl G' (f i)) →
      ψ.Realize Empty.elim fun i => cl G (f i) := fun ψ hψ => by
    obtain ⟨c, hc, h2⟩ := (los_cl_iff ψ ha hf).1 hψ
    exact (los_cl_iff ψ (fun i => hG _ (ha i)) hf).2 ⟨c, hG c hc, h2⟩
  refine ⟨fun h2 => ?_, h1 φ⟩
  by_contra h3
  exact BoundedFormula.realize_not.1 (h1 φ.not (BoundedFormula.realize_not.2 h3)) h2

/-- The factor embedding `k : Ult(V, G') → Ult(V, G)` with `k([f]_{G'}) = [f]_G`, for generic
filters `G' ⊆ G` of towers with possibly different parameters. -/
noncomputable def subGenericMap (hG : ∀ a, a ∈ G' → a ∈ G) : (uf G').Ult ↪ₑ[L] (uf G).Ult :=
  elemOf (Quotient.lift (fun f : (uf G').Fnc => cl G f.val) fun f g ⟨c, hc, h1, h2, h3⟩ =>
    (cl_eq_iff (hG _ f.dm_mem) (hG _ g.dm_mem) f.isFn g.isFn).2 ⟨c, hG c hc, h1, h2, h3⟩)
    fun _ φ u => by
      choose f hf using fun i => (uf G').cls_surjective (u i)
      obtain rfl : (fun i => (uf G').cls (f i)) = u := funext hf
      refine (los_subGeneric_iff hG φ (fun i => (f i).dm_mem) fun i => (f i).isFn).trans ?_
      rw [show (fun i => cl G' (f i).val) = fun i => (uf G').cls (f i) from
        funext fun i => cl_eq_cls (f i).dm_mem (f i).isFn]

theorem subGenericMap_cl (hG : ∀ a, a ∈ G' → a ∈ G) {f a : V} (ha : a ∈ G') (hf : IsFn f a) :
    subGenericMap hG (cl G' f) = cl G f := by
  rw [cl_eq_cls ha hf]; rfl

theorem subGenericMap_j (hG : ∀ a, a ∈ G' → a ∈ G) (x : V) :
    subGenericMap hG ((uf G').j x) = (uf G).j x := by
  obtain ⟨a, ha⟩ := G'.exists_mem
  rw [← cl_const ha, subGenericMap_cl hG ha (isFn_lam _), cl_const (hG a ha)]

end SubGeneric

section Limit

variable {d α : V}

/-- The condition of Section 7: the countable elements of the set of Exercise 5.3. By the definition
of `selfGenSeq` its elements contain the sequence `⟨δ_i : i < ω⟩`, which Exercise 5.3 asks for and
Section 7 does not. The two sets differ by a nonstationary set, because the sets that contain a
given element of `V_{λ+1}` include a club. -/
noncomputable def ctblGenSeq (d : V) : V :=
  selfGenSeq (some omega) d ∩ pkEq (Vs (succ (supSeq d))) omega

/-- `N` is the limit model of Section 7 for the generic filter `G`: the direct limit of the generic
ultrapowers `M_i` that are induced by the filters `G_i = G ∩ ℚ_{<δ_i}`, under the factor embeddings
of Remark 5.4. The map `k i` is the embedding of `M_i` in `N`, and `jN` the embedding of `V`. -/
structure IsLimModel {h : Suits none α} (G : Generic (towF none α h))
    (h' : ∀ i, i ∈ (omega : V) → Suits (some omega) (app d i))
    (G' : ∀ i hi, Generic (towF (some omega) (app d i) (h' i hi)))
    (N : Type u) [L.Structure N] (jN : V ↪ₑ[L] N) (k : ∀ i hi, (uf (G' i hi)).Ult ↪ₑ[L] N) :
    Prop where
  trace : ∀ i hi b, b ∈ G' i hi ↔ b ∈ G ∧ b ∈ tow (some omega) (app d i)
  comm : ∀ i hi x, k i hi ((uf (G' i hi)).j x) = jN x
  factor : ∀ i l hi hl f b, i ⊆ l → b ∈ G' i hi → IsFn f b →
    k l hl (cl (G' l hl) f) = k i hi (cl (G' i hi) f)
  surj : ∀ u, ∃ i hi v, u = k i hi v

/-- The element `r'` of `N` is the real `r` of an extension `W` of `V`: they are functions from `ω`
to `ω` with the same values. The maps `i : V → W` and `j : V → N` give the natural numbers of `W`
and of `N`. -/
def SameReal {W N : Type u} [L.Structure W] [IsZF W] [L.Structure N] [IsZF N] (i : V → W)
    (j : V → N) (r : W) (r' : N) : Prop :=
  r ∈ Rl W ∧ r' ∈ Rl N ∧ ∀ k m, k ∈ (omega : V) → m ∈ (omega : V) →
    (app r (i k) = i m ↔ app r' (j k) = j m)

/-- The limit model exists, and it is an elementary submodel of `Ult(V, G)`: the set of the classes
of the functions with a domain in one of the filters `G_i`. -/
theorem exists_limModel (hd : IsWoodinSeq d) {h : Suits none α} (G : Generic (towF none α h))
    {h' : ∀ i, i ∈ (omega : V) → Suits (some omega) (app d i)}
    (G' : ∀ i hi, Generic (towF (some omega) (app d i) (h' i hi)))
    (hG' : ∀ i hi b, b ∈ G' i hi ↔ b ∈ G ∧ b ∈ tow (some omega) (app d i)) :
    ∃ (N : Type u) (_ : L.Structure N) (jN : V ↪ₑ[L] N)
      (k : ∀ i hi, (uf (G' i hi)).Ult ↪ₑ[L] N), IsLimModel G h' G' N jN k ∧
      ∃ m : N ↪ₑ[L] (uf G).Ult, ∀ i hi f b, b ∈ G' i hi → IsFn f b →
        m (k i hi (cl (G' i hi) f)) = cl G f := by
  have h1 : ∀ i hi b, b ∈ G' i hi → b ∈ G := fun i hi b hb => ((hG' i hi b).1 hb).1
  have h2 : ∀ i l hi hl, i ⊆ l → ∀ b, b ∈ G' i hi → b ∈ G' l hl := fun i l hi hl hil b hb => by
    obtain ⟨h3, h4⟩ := (hG' i hi b).1 hb
    refine (hG' l hl b).2 ⟨h3, ?_⟩
    rcases ((isOrd_of_mem_omega hi).subset_iff (isOrd_of_mem_omega hl)).1 hil with h5 | rfl
    · exact tow_subset_tow (isOrd_woodinSeq hd hl) (woodinSeq_mono hd hl i h5) b h4
    · exact h4
  let ι := {i : V // i ∈ (omega : V)}
  have : Nonempty ι := ⟨⟨∅, empty_mem_omega⟩⟩
  let q : ∀ i : ι, (uf (G' i.1 i.2)).Ult ↪ₑ[L] (uf G).Ult := fun i => subGenericMap (h1 i.1 i.2)
  have h3 : ∀ i : ι, ∀ u, u ∈ Set.range (q i) ↔ ∃ b f, b ∈ G' i.1 i.2 ∧ IsFn f b ∧ u = cl G f := by
    intro i u
    constructor
    · rintro ⟨v, rfl⟩
      obtain ⟨f, rfl⟩ := (uf (G' i.1 i.2)).cls_surjective v
      exact ⟨_, f.val, f.dm_mem, f.isFn, rfl⟩
    · rintro ⟨b, f, hb, hf, rfl⟩
      exact ⟨_, subGenericMap_cl (h1 i.1 i.2) hb hf⟩
  have h4 : ∀ i l : ι, i.1 ⊆ l.1 → Set.range (q i) ⊆ Set.range (q l) := fun i l hil u hu => by
    obtain ⟨b, f, hb, hf, rfl⟩ := (h3 i u).1 hu
    exact (h3 l _).2 ⟨b, f, h2 _ _ i.2 l.2 hil b hb, hf, rfl⟩
  have h5 := isElementary_of_directed q fun i l => by
    rcases (isOrd_of_mem_omega i.2).mem_or_subset (isOrd_of_mem_omega l.2) with h5 | h5
    · exact ⟨l, h4 i l ((isOrd_of_mem_omega l.2).1 _ h5), subset_rfl⟩
    · exact ⟨i, subset_rfl, h4 l i h5⟩
  let S : L.ElementarySubstructure (uf G).Ult := ⟨_, h5⟩
  let k : ∀ i hi, (uf (G' i hi)).Ult ↪ₑ[L] S := fun i hi =>
    elemOf (fun v => ⟨q ⟨i, hi⟩ v, ⟨i, hi⟩, v, rfl⟩) fun n φ x =>
      (realize_emb S.subtype φ _).symm.trans (realize_emb (q ⟨i, hi⟩) φ x)
  have h7 : ∀ i hi x, S.subtype (k i hi ((uf (G' i hi)).j x)) = (uf G).j x := fun i hi x =>
    subGenericMap_j (h1 i hi) x
  have h8 : ∀ i hi f b, b ∈ G' i hi → IsFn f b → S.subtype (k i hi (cl (G' i hi) f)) = cl G f :=
    fun i hi f b hb hf => subGenericMap_cl (h1 i hi) hb hf
  refine ⟨S, inferInstance, (k ∅ empty_mem_omega).comp
    (elemOf _ fun _ => (uf (G' ∅ empty_mem_omega)).realize_j), k,
    ⟨hG', fun i hi x => S.subtype.injective ?_, fun i l hi hl f b hil hb hf =>
      S.subtype.injective ?_, fun u => ?_⟩, S.subtype, h8⟩
  · exact (h7 i hi x).trans (h7 _ _ x).symm
  · rw [h8 i hi f b hb hf, h8 l hl f b (h2 i l hi hl hil b hb) hf]
  · obtain ⟨i, v, hv⟩ := u.2
    exact ⟨i.1, i.2, v, Subtype.ext hv.symm⟩

end Limit

end Larson2012
