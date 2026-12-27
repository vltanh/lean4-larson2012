module

public import Larson2012.Basic.StationaryTower.Defs
public import Larson2012.Basic.StationaryTower.Generics
public import Larson2012.Basic.SetTheory.CardinalArithmetic
public import SetModel.SetTheory.ReflectingExtension

/-!
# The generic ultrapower (Section 1, 1.6 to 1.10)

For an uncountable cardinal `κ`, some statements about the size-`κ` tower need a hypothesis that the
paper does not state. The elements of the conditions of `ℚ^κ_{<α}` have size exactly `κ`, and the
intersection of a set of size `κ` with `X` can be smaller, even if `|X| ≥ κ`. So the projection of a
condition to `X` need not be a condition. If Chang's Conjecture holds, then the set of the `X ⊆ ω₂`
of order type `ω₁` with `X ∩ ω₁` countable is a condition of `ℚ^{ω₁}_{<α}` that is incompatible with
`[ω₁]^{ω₁}`, and Remark 1.7 fails for the generic filters that contain it
(`remark1_7_false_of_chang`). It also fails for every uncountable `κ` with a completely Jónsson
cardinal between `κ` and `α` (`remark1_7_false_of_isComplJonsson`). The hypothesis is `MeetsSize G`:
the generic filter contains `[Z]^κ` for some set `Z` of size `κ`. It is equivalent to Remark 1.7 for
`G` (`remark1_7_size_iff`), and it holds for all generic filters on the full tower and on the
countable tower (`meetsSize_full`, `meetsSize_countable`).

The maps of Remark 1.9 are `kMap G hX hY hXY : Ult(V, G_X) → Ult(V, G_Y)` for `X ⊆ Y`, and
`kInf G X hX : Ult(V, G_X) → Ult(V, G)`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] {o : Option V} {α κ : V} {h : Suits o α}

/-- **Definition 1.6** (`def:1.6-ult`). The relations `∈` and `=` of `Ult(V, G)`: for functions `f`
and `g` with domains `a, b ∈ G`, `[f]_G R [g]_G` if and only if the set of the `X ⊆ ⋃ a ∪ ⋃ b` with
`X ∩ ⋃ a ∈ a`, `X ∩ ⋃ b ∈ b` and `f(X ∩ ⋃ a) R g(X ∩ ⋃ b)` belongs to `G`, as a stationary subset of
`P(⋃ a ∪ ⋃ b)`. Every element of the ultrapower is represented by such a function. -/
theorem definition1_6_ult (G : Generic (towF o α h)) :
    (∀ f g a b, a ∈ G → b ∈ G → IsFn f a → IsFn g b →
      (cl G f ∈ cl G g ↔ OnLevel G (sUnion a ∪ sUnion b) (sep (meet a b) fun X =>
        app f (X ∩ sUnion a) ∈ app g (X ∩ sUnion b))) ∧
      (cl G f = cl G g ↔ OnLevel G (sUnion a ∪ sUnion b) (sep (meet a b) fun X =>
        app f (X ∩ sUnion a) = app g (X ∩ sUnion b)))) ∧
    ∀ u : (uf G).Ult, ∃ a f, a ∈ G ∧ IsFn f a ∧ u = cl G f := by
  refine ⟨fun f g a b ha hb hf hg => ?_, exists_cl⟩
  have h1 : ∀ X, X ∩ (sUnion a ∪ sUnion b) ∩ sUnion a = X ∩ sUnion a := fun X =>
    inter_inter_of fun z hz => mem_union.2 (.inl hz)
  have h2 : ∀ X, X ∩ (sUnion a ∪ sUnion b) ∩ sUnion b = X ∩ sUnion b := fun X =>
    inter_inter_of fun z hz => mem_union.2 (.inr hz)
  exact ⟨(cl_mem_iff ha hb hf hg).trans (gen_meet_iff ha hb fun X => by rw [h1, h2]),
    (cl_eq_iff ha hb hf hg).trans (gen_meet_iff ha hb fun X => by rw [h1, h2])⟩

/-- **Definition 1.6** (`def:1.6-ult`), read literally, is false for every generic filter on the
full tower: the set of the `X` with `f(X ∩ ⋃ a) = g(X ∩ ⋃ b)` can belong to `G` as a stationary
subset of `P(Z)` for a proper subset `Z` of `⋃ a ∪ ⋃ b`. For `a = b = P({0, 1})`,
`f(X) = X ∖ {0}` and `g(X) = 0`, this set is `P({0})`, which belongs to `G`, and
`[f]_G ≠ [g]_G`. -/
theorem definition1_6_false_literal {h : Suits none α} (G : Generic (towF none α h)) :
    ¬ ∀ f g a b, a ∈ G → b ∈ G → IsFn f a → IsFn g b →
      (cl G f = cl G g ↔ sep (meet a b) (fun X =>
        app f (X ∩ sUnion a) = app g (X ∩ sUnion b)) ∈ G) := by
  intro hcon
  have h1 : ∀ k, k ∈ (omega : V) → k ≠ ∅ → power k ∈ G := fun k hk h0 =>
    gen_subs_of_fits (o := none) (fun _ hκ => by cases hκ)
      (ord_mem_Vs h.lim (h.lim.1.trans hk h.omega_mem)) ⟨h0, fun _ hκ => by cases hκ⟩
  have h2 := succ_mem_omega (empty_mem_omega (V := V))
  have ha := h1 _ (succ_mem_omega h2) (succ_ne_empty _)
  have hU : ∀ k : V, sUnion (power k) = k := fun k => ext fun z => by
    rw [mem_sUnion]
    exact ⟨fun ⟨y, hy, hz⟩ => mem_power.1 hy z hz, fun hz => ⟨k, mem_power.2 (Subset.refl k), hz⟩⟩
  have hF : ∀ X, X \ succ ∅ = ∅ ↔ X ⊆ (succ ∅ : V) := fun X => by
    rw [eq_empty_iff]
    exact ⟨fun h' z hz => by_contra fun h'' => h' z (mem_sdiff.2 ⟨hz, h''⟩),
      fun h' z hz => (mem_sdiff.1 hz).2 (h' z (mem_sdiff.1 hz).1)⟩
  have hf : IsFn (lam (power (succ (succ ∅))) fun X => X \ succ ∅) (power (succ (succ (∅ : V)))) :=
    isFn_lam _
  have hg : IsFn (lam (power (succ (succ ∅))) fun _ => ∅) (power (succ (succ (∅ : V)))) :=
    isFn_lam _
  have h3 := (hcon _ _ _ _ ha ha hf hg).2 (by
    refine (congrArg (· ∈ G) (ext fun X => ?_)).mpr (h1 _ h2 (succ_ne_empty _))
    rw [mem_sep, meet, mem_sep, hU]
    constructor
    · rintro ⟨⟨h3, h4, -⟩, h5⟩
      rw [app_lam h4, app_lam h4, hF] at h5
      exact mem_power.2 fun z hz => h5 z (mem_inter.2 ⟨hz, by simpa using mem_power.1 h3 z hz⟩)
    · intro h3
      have h4 : X ⊆ succ (succ ∅) := fun z hz => mem_succ.2 (.inl (mem_power.1 h3 z hz))
      rw [inter_eq_left_of h4, app_lam (mem_power.2 h4), app_lam (mem_power.2 h4), hF]
      exact ⟨⟨mem_power.2 fun z hz => mem_union.2 (.inl (h4 z hz)), mem_power.2 h4,
        mem_power.2 h4⟩, mem_power.1 h3⟩)
  obtain ⟨-, h4⟩ := (cl_eq_iff_sep ha hf hg).1 h3
  rw [hU] at h4
  have h5 : succ ∅ ∈ succ (succ (∅ : V)) := by simp
  rw [← h4] at h5
  obtain ⟨X, hX, h5⟩ := mem_sUnion.1 h5
  rw [mem_sep] at hX
  rw [app_lam hX.1, app_lam hX.1, hF] at hX
  exact mem_irrefl _ (hX.2 _ h5)

/-- **Remark 1.7** (`rem:1.7`) for the full tower: a club `c ∈ ℙ_{<α}` belongs to every generic
filter. By the projection lemma `P(⋃ c)` belongs to `G`, and almost all of its elements are closed
under the function that defines `c`. -/
theorem remark1_7_full {h : Suits none α} (G : Generic (towF none α h)) {c : V} (hc : c ∈ Vs α)
    (hcl : Club c) : c ∈ G := by
  obtain ⟨f, hf, h1⟩ := hcl
  have h2 := ne_empty_of_isFunc hf
  have h3 : power (sUnion c) ∈ G := gen_subs_of_fits (o := none) (fun _ hκ => by cases hκ)
    (sUnion_mem_Vs h.lim hc) ⟨h2, fun _ hκ => by cases hκ⟩
  have h4 : sUnion (power (sUnion c)) = sUnion c := gen_sUnion_subs (o := none) h3
  obtain ⟨h5, h6⟩ := gen_club h3 (Subset.refl _) (h4.symm ▸ hf)
  refine (gen_mono h5 (fun A hA => ?_) fun A hA => ?_).1
  · rw [mem_sep] at hA
    rw [inter_eq_left_of (subset_sUnion hA.1)] at hA
    exact (h1 A).2 hA
  · rw [h6, h4]; exact ((h1 A).1 hA).1

theorem meetsSize_full {h : Suits none α} (G : Generic (towF none α h)) : MeetsSize G :=
  fun _ hκ => by cases hκ

/-- For the countable tower, `[ω]^ω` belongs to every generic filter: if `ω ⊆ ⋃ b` and `b ∈ G`, then
almost all elements of `b` contain `ω`. -/
theorem meetsSize_countable {h : Suits (some omega) α} (G : Generic (towF (some omega) α h)) :
    MeetsSize G := by
  rintro κ ⟨⟩
  obtain ⟨a, ha⟩ := G.exists_mem
  obtain ⟨b, hb, -, h1⟩ := gen_exists_ge ha (ord_mem_Vs h.lim h.omega_mem)
  have h2 : omega ⊆ sUnion b := h1 ▸ fun z hz => mem_union.2 (.inr hz)
  obtain ⟨h3, h4⟩ := gen_subset_of_countable hb h2 (.refl omega)
  refine ⟨omega, .refl omega, (gen_of_inter h3 (nonempty_iff.2 ⟨∅, empty_mem_omega⟩) (h4 ▸ h2)
    (Subset.refl _) fun A hA => ?_).1⟩
  rw [mem_sep] at hA
  have h5 : A ∩ omega = omega := ext fun z => by
    rw [mem_inter]; exact ⟨fun hz => hz.2, fun hz => ⟨hA.2 z hz, hz⟩⟩
  rw [h5]; exact mem_pkEq.2 ⟨Subset.refl _, .refl _, .refl _⟩

/-- **Remark 1.7** (`rem:1.7`) for the size-`κ` tower: if `c` is the intersection of `[X]^κ` with a
club subset of `P(X)`, for a set `X ∈ V_α` of size at least `κ`, then `c` belongs to the generic
filter. The argument is that of `remark1_7_full`, with `[X]^κ` in place of `P(⋃ c)`. The module
docstring explains the hypothesis `MeetsSize G`. -/
theorem remark1_7_size {h : Suits (some κ) α} (G : Generic (towF (some κ) α h)) (hG : MeetsSize G)
    {X c : V} (hX : X ∈ Vs α) (hκX : κ ≼ᶜ X) (hc : IsClubIn (pkEq X κ) X c) : c ∈ G := by
  obtain ⟨f, hf, h1⟩ := hc
  have h3 : pkEq X κ ∈ G := gen_subs_of_fits (o := some κ) hG hX
    ⟨ne_empty_of_isFunc hf, fun _ hκ => Option.some.inj hκ ▸ hκX⟩
  have h4 : sUnion (pkEq X κ) = X := gen_sUnion_subs (o := some κ) h3
  obtain ⟨h5, h6⟩ := gen_club h3 (Subset.refl _) (h4.symm ▸ hf)
  refine (gen_mono h5 (fun A hA => ?_) fun A hA => ?_).1
  · rw [mem_sep] at hA
    rw [inter_eq_left_of (subset_sUnion hA.1)] at hA
    exact (h1 A).2 hA
  · rw [h6, h4]; exact ((h1 A).1 hA).1

/-- The hypothesis of `remark1_7_size` is necessary: some `X ∈ V_α` has size `κ`, and `[X]^κ`
belongs to `G` if a relative club of it does. -/
theorem remark1_7_size_iff {h : Suits (some κ) α} (G : Generic (towF (some κ) α h)) :
    (∀ X c, X ∈ Vs α → κ ≼ᶜ X → IsClubIn (pkEq X κ) X c → c ∈ G) ↔ MeetsSize G := by
  refine ⟨fun h1 => ?_, fun hG X c hX hκX hc => remark1_7_size G hG hX hκX hc⟩
  rintro κ ⟨⟩
  obtain ⟨X, hX, -, hF⟩ := h.exists_fits (S := ∅) (ord_mem_Vs h.lim (empty_mem_lim h.lim))
  obtain ⟨i, hi, hinj⟩ := hF.2 κ rfl
  have hm : ∀ ξ, ξ ∈ κ → app i ξ ∈ repl κ (app i) := fun ξ hξ =>
    (mem_repl (by prove_def)).2 ⟨ξ, hξ, rfl⟩
  have h2 : κ ≼ᶜ repl κ (app i) := leC_of (F := app i) hm hinj
  have h3 : repl κ (app i) ≼ᶜ κ := repl_leC _
  have h4 : repl κ (app i) ∈ Vs α := isTrans_mem_Vs h.lim (fun z hz => by
    obtain ⟨ξ, hξ, rfl⟩ := (mem_repl (by prove_def)).1 hz
    exact hi.app_mem hξ) hX
  have h5 := hm ∅ ((h.size κ rfl).2.1 _ empty_mem_omega)
  have h6 : IsFunc (lam (FinSeq (repl κ (app i))) fun _ => app i ∅) (FinSeq (repl κ (app i)))
      (repl κ (app i)) := (isFn_lam _).isFunc fun s hs => by rw [app_lam hs]; exact h5
  have h7 := h1 _ _ h4 h2 (isClubIn_clubOf h6)
  have h8 : repl κ (app i) ∈ pkEq (repl κ (app i)) κ := mem_pkEq.2 ⟨Subset.refl _, h3, h2⟩
  have h9 : sUnion (clubOf (pkEq (repl κ (app i)) κ)
      (lam (FinSeq (repl κ (app i))) fun _ => app i ∅)) = repl κ (app i) := by
    refine Subset.antisymm (fun z hz => ?_) (subset_sUnion (mem_clubOf.2 ⟨h8, closedSeq_self h6⟩))
    obtain ⟨A, hA, hz⟩ := mem_sUnion.1 hz
    exact (mem_pkEq.1 (mem_clubOf.1 hA).1).1 z hz
  exact ⟨_, h3, (gen_mono h7 (fun A hA => (mem_clubOf.1 hA).1) (by rw [h9]; exact Subset.refl _)).1⟩

/-- **Remark 1.7** (`rem:1.7`), second claim, for both towers: every element of `Ult(V, G)` is
represented by a function with domain `P(X)`, or `[X]^κ`, for some `X`. A function on `a ∈ G` is
extended to `P(⋃ a)`, or to `[⋃ a]^κ`. -/
theorem remark1_7_functions (G : Generic (towF o α h)) (u : (uf G).Ult) :
    ∃ X f, X ∈ Vs α ∧ subs o X ∈ G ∧ IsFn f (subs o X) ∧ u = cl G f := by
  obtain ⟨a, f, ha, hf, rfl⟩ := exists_cl u
  obtain ⟨g, hg, -, h1⟩ := exists_cl_subs ha hf
  exact ⟨sUnion a, g, gen_sUnion_mem_Vs ha, gen_subs ha, hg, h1.symm⟩

/-- **Lemma 1.8** (`lem:1.8`). The constant functions with value `x` on the elements of `G` all
represent the same element `j(x)` of `Ult(V, G)`, and `j` is elementary, by Łoś's theorem. -/
theorem lemma1_8 (G : Generic (towF o α h)) :
    (∀ a x, a ∈ G → cl G (lam a fun _ => x) = (uf G).j x) ∧
    ∀ {n : ℕ} (φ : L.BoundedFormula Empty n) (v : Fin n → V),
      φ.Realize Empty.elim (fun i => (uf G).j (v i)) ↔ φ.Realize Empty.elim v :=
  ⟨fun _ x ha => cl_const ha x, (uf G).realize_j⟩

/-! ### The ultrafilters `G_X` -/

/-- **Remark 1.9** (`rem:1.9`). `G_X` is the set of the `a ∈ G` with `⋃ a = X`, for a suitable `X`,
that is, one with `subs o X ∈ G`. As a tower ultrafilter it gives the ultrapower `Ult(V, G_X)`.

The paper writes `G_X = G ∩ P(P(X))`. This set also contains the `a ∈ G` with `⋃ a` a proper subset
of `X`, which are not stationary in `P(X)`. -/
def ufAt (G : Generic (towF o α h)) (X : V) (hX : subs o X ∈ G) : TowerUF V where
  J := {a | a ∈ G ∧ sUnion a = X}
  exists_mem := ⟨_, hX, gen_sUnion_subs hX⟩
  empty_notMem h0 := (uf G).empty_notMem h0.1
  dir a b ha hb := by
    obtain ⟨h1, h2⟩ := gen_inter ha.1 hb.1 (ha.2.trans hb.2.symm)
    exact ⟨a ∩ b, ⟨h1, h2.trans ha.2⟩, .of_subset (fun A hA => (mem_inter.1 hA).1) h2,
      .of_subset (fun A hA => (mem_inter.1 hA).2) (h2.trans (ha.2.trans hb.2.symm))⟩
  ultra a ha D := by
    have h1 : ∀ A, A ∈ a → A ∩ sUnion a = A := fun A hA => inter_eq_left_of (subset_sUnion hA)
    rcases gen_sep_or ha.1 (P := fun A => A ∈ D) with ⟨h2, h3⟩ | ⟨h2, h3⟩
    · refine ⟨_, ⟨h2, h3.trans ha.2⟩, .of_subset (fun A hA => ?_) h3, .inl fun A hA => ?_⟩
      · rw [mem_sep] at hA; exact hA.1
      · rw [mem_sep] at hA; rw [h1 A hA.1]; exact hA.2
    · refine ⟨_, ⟨h2, h3.trans ha.2⟩, .of_subset (fun A hA => ?_) h3, .inr fun A hA => ?_⟩
      · rw [mem_sep] at hA; exact hA.1
      · rw [mem_sep] at hA; rw [h1 A hA.1]; exact hA.2

/-- **Remark 1.9** (`rem:1.9`). `G_X` is a `V`-ultrafilter on `P(X)`, or on `[X]^κ`: for sets
`A, B ⊆ subs o X` of `V`. By genericity a subset of `P(X)` or its complement belongs to `G` as a
stationary subset of `P(X)`. -/
theorem remark1_9_ultrafilter (G : Generic (towF o α h)) {X : V} (hX : subs o X ∈ G) :
    (∀ A, A ∈ (ufAt G X hX).J → A ⊆ subs o X) ∧
    (∀ A B, A ∈ (ufAt G X hX).J → A ⊆ B → B ⊆ subs o X → B ∈ (ufAt G X hX).J) ∧
    (∀ A B, A ∈ (ufAt G X hX).J → B ∈ (ufAt G X hX).J → A ∩ B ∈ (ufAt G X hX).J) ∧
    ∀ A, A ⊆ subs o X → (A ∈ (ufAt G X hX).J ↔ subs o X \ A ∉ (ufAt G X hX).J) := by
  have hU := gen_sUnion_subs hX
  have hi : ∀ A B, A ∈ (ufAt G X hX).J → B ∈ (ufAt G X hX).J → A ∩ B ∈ (ufAt G X hX).J :=
    fun A B hA hB => by
      obtain ⟨h1, h2⟩ := gen_inter hA.1 hB.1 (hA.2.trans hB.2.symm)
      exact ⟨h1, h2.trans hA.2⟩
  refine ⟨fun A hA => hA.2 ▸ gen_subset hA.1, fun A B hA hAB hB => ?_, hi, fun A hA =>
    ⟨fun h1 h2 => ?_, fun h1 => ?_⟩⟩
  · obtain ⟨h1, h2⟩ := gen_mono hA.1 hAB (hA.2.symm ▸ hB)
    exact ⟨h1, h2.trans hA.2⟩
  · have h3 : A ∩ (subs o X \ A) = ∅ := eq_empty_iff.2 fun B hB =>
      (mem_sdiff.1 (mem_inter.1 hB).2).2 (mem_inter.1 hB).1
    exact (ufAt G X hX).empty_notMem (h3 ▸ hi _ _ h1 h2)
  · rcases gen_sep_or hX (P := fun B => B ∈ A) with h2 | h2
    · have h3 : sep (subs o X) (fun B => B ∈ A) = A := ext fun B => by
        rw [mem_sep]; exact ⟨fun h' => h'.2, fun h' => ⟨hA B h', h'⟩⟩
      rw [h3, hU] at h2
      exact h2
    · have h3 : sep (subs o X) (fun B => B ∉ A) = subs o X \ A := ext fun B => by
        rw [mem_sep, mem_sdiff]
      rw [h3, hU] at h2
      exact (h1 h2).elim

section Maps

variable {G : Generic (towF o α h)} {X Y : V} {hX : subs o X ∈ G} {hY : subs o Y ∈ G}

/-- A formula holds of functions with domains in `G_X` in `Ult(V, G)` if and only if it holds of
them in `Ult(V, G_X)`. -/
theorem los_ufAt_iff {k : ℕ} (φ : L.BoundedFormula Empty k) (f : Fin k → (ufAt G X hX).Fnc) :
    φ.Realize Empty.elim (fun i => cl G (f i).val) ↔
      φ.Realize Empty.elim fun i => (ufAt G X hX).cls (f i) := by
  refine (los_cl_iff φ (fun i => (f i).dm_mem.1) fun i => (f i).isFn).trans
    (Iff.trans ⟨?_, ?_⟩ ((ufAt G X hX).los φ f).symm)
  · rintro ⟨c, hc, h1, h2⟩
    obtain ⟨a, ha, -, h3⟩ := TowerUF.exists_common f _ (ufAt G X hX).exists_mem.choose_spec
    obtain ⟨d, hd, h4, h5⟩ := gen_dir ha.1 hc
    have hdef : DP fun c : Fin 1 → V => φ.Realize Empty.elim fun i => (f i).ev (c 0) :=
      (DP.of_formula φ).subst (t := fun i c => (f i).ev (c 0)) fun i => (f i).ev_def (.var 0)
    obtain ⟨h6, h7⟩ := gen_sep ha.1 hd h4
      (P := fun A => φ.Realize Empty.elim fun i => (f i).ev A) (fun A hA => by
        have h6 := h2 _ (h5.2 A hA)
        have h7 : ∀ i, (f i).ev (A ∩ sUnion a) = app (f i).val (A ∩ sUnion c ∩ sUnion (f i).dm) :=
          fun i => by rw [(f i).ev_inter (h3 i), inter_inter_of (h1 i).1]; rfl
        simpa only [h7] using h6) hdef
    exact ⟨_, ⟨h6, h7.trans ha.2⟩,
      fun i => (Pr.of_subset (fun A hA => ((mem_sep hdef).1 hA).1) h7).trans (h3 i),
      fun A hA => ((mem_sep hdef).1 hA).2⟩
  · rintro ⟨c, hc, h1, h2⟩
    exact ⟨c, hc.1, h1, h2⟩

variable (G X hX) in
/-- **Remark 1.9.** The embedding `k_{X,∞} : Ult(V, G_X) → Ult(V, G)`. -/
noncomputable def kInf : (ufAt G X hX).Ult ↪ₑ[L] (uf G).Ult :=
  elemOf (Quotient.lift (fun f : (ufAt G X hX).Fnc => cl G f.val) fun f g ⟨c, hc, h1, h2, h3⟩ =>
    (cl_eq_iff f.dm_mem.1 g.dm_mem.1 f.isFn g.isFn).2 ⟨c, hc.1, h1, h2, h3⟩) fun _ φ u => by
      choose f hf using fun i => (ufAt G X hX).cls_surjective (u i)
      obtain rfl : (fun i => (ufAt G X hX).cls (f i)) = u := funext hf
      exact los_ufAt_iff φ f

theorem kInf_cls (f : (ufAt G X hX).Fnc) : kInf G X hX ((ufAt G X hX).cls f) = cl G f.val := rfl

theorem kInf_j (x : V) : kInf G X hX ((ufAt G X hX).j x) = (uf G).j x :=
  cl_const (ufAt G X hX).exists_mem.choose_spec.1 x

/-- The function `f^Y(Z) = f(Z ∩ X)` represents in `Ult(V, G_Y)` the element of `Ult(V, G)` that `f`
represents. -/
theorem exists_kInf_eq (hXY : X ⊆ Y) (u : (ufAt G X hX).Ult) :
    ∃ v, kInf G Y hY v = kInf G X hX u := by
  obtain ⟨f, rfl⟩ := (ufAt G X hX).cls_surjective u
  have h1 : sUnion f.dm = X := f.dm_mem.2
  have h2 : sUnion (subs o Y) = Y := gen_sUnion_subs hY
  obtain ⟨c, hc, h3, h4⟩ := gen_dir f.dm_mem.1 hY
  have h7 : sUnion f.dm ⊆ Y := h1.symm ▸ hXY
  obtain ⟨h5, h6⟩ := gen_sep hY hc h4 (P := fun A => A ∩ sUnion f.dm ∈ f.dm) fun A hA => by
    rw [h2, inter_inter_of h7]; exact h3.2 A hA
  rw [h2] at h6
  refine ⟨(ufAt G Y hY).cls ⟨_, _, ⟨h5, h6⟩, isFn_lam _⟩, (kInf_cls _).trans
    ((cl_lift f.dm_mem.1 f.isFn h5 ⟨h6.symm ▸ h7, fun A hA => ?_⟩).trans (kInf_cls f).symm)⟩
  rw [mem_sep] at hA; exact hA.2

variable (G) in
/-- **Remark 1.9.** The embedding `k_{X,Y} : Ult(V, G_X) → Ult(V, G_Y)` for `X ⊆ Y`. -/
noncomputable def kMap (hX : subs o X ∈ G) (hY : subs o Y ∈ G) (hXY : X ⊆ Y) :
    (ufAt G X hX).Ult ↪ₑ[L] (ufAt G Y hY).Ult :=
  elemOf (fun u => (exists_kInf_eq (hY := hY) hXY u).choose) fun _ φ u => by
    rw [← realize_emb (kInf G Y hY), ← realize_emb (kInf G X hX)]
    simp only [fun i => (exists_kInf_eq (hY := hY) hXY (u i)).choose_spec]

theorem kInf_kMap (hXY : X ⊆ Y) (u : (ufAt G X hX).Ult) :
    kInf G Y hY (kMap G hX hY hXY u) = kInf G X hX u :=
  (exists_kInf_eq (hY := hY) hXY u).choose_spec

end Maps

/-- **Remark 1.9** (`rem:1.9-maps`). For suitable `X ⊆ Y` there are elementary embeddings
`k_{X,Y} : Ult(V, G_X) → Ult(V, G_Y)` with `k_{X,Y}([f]) = [f^Y]`, where `f^Y(Z) = f(Z ∩ X)`, and
`k_{X,∞} : Ult(V, G_X) → Ult(V, G)` with `k_{X,∞}([f]) = [f]_G`. They commute with each other and
with the embeddings of `V`. They are elementary by Łoś's theorem, since a property holds almost
everywhere for `G_X` if and only if it does for `G`. -/
theorem remark1_9_maps (G : Generic (towF o α h)) :
    ∃ (k : ∀ X Y (hX : subs o X ∈ G) (hY : subs o Y ∈ G), X ⊆ Y →
        (ufAt G X hX).Ult ↪ₑ[L] (ufAt G Y hY).Ult)
      (k' : ∀ X (hX : subs o X ∈ G), (ufAt G X hX).Ult ↪ₑ[L] (uf G).Ult),
      (∀ X Y hX hY hXY (f : (ufAt G X hX).Fnc) (g : (ufAt G Y hY).Fnc),
        (∀ Z, Z ∈ g.dm → app g.val Z = f.ev Z) →
          k X Y hX hY hXY ((ufAt G X hX).cls f) = (ufAt G Y hY).cls g) ∧
      (∀ X hX (f : (ufAt G X hX).Fnc), k' X hX ((ufAt G X hX).cls f) = cl G f.val) ∧
      (∀ X Y hX hY hXY u, k' Y hY (k X Y hX hY hXY u) = k' X hX u) ∧
      (∀ X hX x, k' X hX ((ufAt G X hX).j x) = (uf G).j x) ∧
      ∀ X Y hX hY hXY x, k X Y hX hY hXY ((ufAt G X hX).j x) = (ufAt G Y hY).j x := by
  refine ⟨fun _ _ hX hY hXY => kMap G hX hY hXY, kInf G, fun X Y hX hY hXY f g hfg => ?_,
    fun X hX f => kInf_cls f, fun X Y hX hY hXY u => kInf_kMap hXY u, fun X hX x => kInf_j x,
    fun X Y hX hY hXY x => (kInf G Y hY).injective ?_⟩
  · refine (kInf G Y hY).injective ?_
    rw [kInf_kMap, kInf_cls, kInf_cls]
    obtain ⟨c, hc, h1, h2⟩ := gen_dir f.dm_mem.1 g.dm_mem.1
    refine (cl_eq_iff f.dm_mem.1 g.dm_mem.1 f.isFn g.isFn).2 ⟨c, hc, h1, h2, fun A hA => ?_⟩
    rw [hfg _ (h2.2 A hA), TowerUF.Fnc.ev, inter_inter_of]
    rw [f.dm_mem.2, g.dm_mem.2]; exact hXY
  · rw [kInf_kMap, kInf_j, kInf_j]

/-- **Remark 1.9** (`rem:1.9-limit`). `Ult(V, G)` is the direct limit of the ultrapowers
`Ult(V, G_X)`: every element is in the range of some `k_{X,∞}`, that is, it is represented by a
function whose domain is in some `G_X`. -/
theorem remark1_9_limit (G : Generic (towF o α h)) (u : (uf G).Ult) :
    ∃ X, ∃ hX : subs o X ∈ G, ∃ f : (ufAt G X hX).Fnc, u = cl G f.val := by
  obtain ⟨a, f, ha, hf, rfl⟩ := exists_cl u
  exact ⟨sUnion a, gen_subs ha, ⟨f, a, ⟨ha, rfl⟩, hf⟩, rfl⟩

/-- **Remark 1.10** (`rem:1.10`). The set `{X}` is stationary for every nonempty set `X`: `X` is
closed under every function from `X^{<ω}` to `X`. -/
theorem remark1_10_stat {X : V} (hX : X ≠ ∅) : Stat (upair X X) := by
  have h1 : sUnion (upair X X) = X := ext fun z => by simp
  rw [stat_iff, h1]
  exact ⟨hX, fun f hf => ⟨X, by simp, closedSeq_self hf⟩⟩

/-- **Remark 1.10** (`rem:1.10-principal`). The condition `{X}` is in the generic filter `G` if and
only if `G_X` is principal. If `G_X` is generated by `{A}`, then `A = X`, because almost all
elements of `P(X)` contain a given element of `X`. -/
theorem remark1_10_principal (G : Generic (towF o α h)) {X : V} (hX : subs o X ∈ G) :
    upair X X ∈ G ↔ ∃ A, ∀ a, a ⊆ subs o X → (a ∈ (ufAt G X hX).J ↔ A ∈ a) := by
  obtain ⟨-, h2, h3, -⟩ := remark1_9_ultrafilter G hX
  have hU : sUnion (subs o X) = X := gen_sUnion_subs hX
  constructor
  · intro h1
    have h4 : upair X X ∈ (ufAt G X hX).J := ⟨h1, ext fun z => by simp⟩
    refine ⟨X, fun a ha => ⟨fun h5 => ?_, fun h5 => h2 _ _ h4 (fun z hz => ?_) ha⟩⟩
    · obtain ⟨B, hB⟩ := gen_ne_empty (h3 _ _ h5 h4).1
      obtain ⟨h6, h7⟩ := mem_inter.1 hB
      rw [mem_upair, or_self] at h7
      exact h7 ▸ h6
    · rw [mem_upair, or_self] at hz; exact hz ▸ h5
  · rintro ⟨A, hA⟩
    have h4 : A ∈ subs o X := (hA _ (Subset.refl _)).1 ⟨hX, hU⟩
    have h5 : A = X := Subset.antisymm (mem_power.1 (subs_subset o X A h4)) fun x hx => by
      obtain ⟨h5, h6⟩ := gen_fine hX (hU.symm ▸ hx)
      have h7 := (hA _ fun B hB => by rw [mem_sep] at hB; exact hB.1).1 ⟨h5, h6.trans hU⟩
      rw [mem_sep] at h7; exact h7.2
    subst h5
    exact ((hA _ fun B hB => by rw [mem_upair, or_self] at hB; exact hB ▸ h4).2 (by simp)).1

/-- A set of ordinals has order type `ω₁` if and only if it is uncountable and its proper initial
segments are countable. -/
theorem ot_eq_omega1_iff {ω₁ X : V} (h1 : IsOmega1 ω₁) (hX : ∀ x, x ∈ X → IsOrd x) :
    ot X = ω₁ ↔ ¬ X ≼ᶜ omega ∧ ∀ x, x ∈ X → X ∩ x ≼ᶜ omega := by
  obtain rfl := isOmega1_iff.1 h1
  have h2 : ∀ x, x ∈ X → (ot (X ∩ x) ∈ csucc omega ↔ X ∩ x ≼ᶜ omega) := fun x _ =>
    ot_mem_csucc_iff fun a ha => hX a (mem_inter.1 ha).1
  constructor
  · intro h3
    refine ⟨fun h4 => ?_, fun x hx => (h2 x hx).1 (h3 ▸ ot_inter_mem hX hx)⟩
    have h5 := (ot_mem_csucc_iff hX).2 h4
    rw [h3] at h5; exact mem_irrefl _ h5
  · rintro ⟨h3, h4⟩
    by_contra h5
    refine h3 ((ot_mem_csucc_iff hX).1 ((isOrd_ot hX).mem_of_subset (isOrd_csucc _)
      (fun ξ hξ => ?_) h5))
    obtain ⟨x, hx, rfl⟩ := (mem_ot_iff hX).1 hξ
    exact (h2 x hx).2 (h4 x hx)

/-- **Remark 1.7** (`rem:1.7`) fails for the size-`ω₁` tower if Chang's Conjecture holds: the set of
the `X ⊆ ω₂` of order type `ω₁` with `X ∩ ω₁` countable is a condition that is incompatible with
`[ω₁]^{ω₁}`. -/
theorem remark1_7_false_of_chang {ω₁ ω₂ : V} (h1 : IsOmega1 ω₁) (h2 : ω₂ = csucc ω₁) (hα : ω₂ ∈ α)
    {h : Suits (some ω₁) α}
    (hC : Stat (sep (power ω₂) fun X => ot X = ω₁ ∧ X ∩ ω₁ ≼ᶜ omega)) :
    (sep (power ω₂) fun X => ot X = ω₁ ∧ X ∩ ω₁ ≼ᶜ omega) ∈ tow (some ω₁) α ∧
    ∀ G : Generic (towF (some ω₁) α h),
      (sep (power ω₂) fun X => ot X = ω₁ ∧ X ∩ ω₁ ≼ᶜ omega) ∈ G → pkEq ω₁ ω₁ ∉ G := by
  have hO : ∀ X, X ⊆ ω₂ → ∀ x, x ∈ X → IsOrd x := fun X hX x hx =>
    (h2 ▸ isOrd_csucc ω₁).mem (hX x hx)
  have hm : ∀ X, X ∈ sep (power ω₂) (fun X => ot X = ω₁ ∧ X ∩ ω₁ ≼ᶜ omega) ↔
      X ⊆ ω₂ ∧ ot X = ω₁ ∧ X ∩ ω₁ ≼ᶜ omega := fun X => by rw [mem_sep, mem_power]
  refine ⟨mem_tow_some.2 ⟨isTrans_mem_Vs h.lim (fun X hX => mem_power.2 ((hm X).1 hX).1)
    (power_mem_Vs h.lim (ord_mem_Vs h.lim hα)), hC, fun X hX => ?_⟩, fun G hS hP => ?_⟩
  · obtain ⟨h3, h4, -⟩ := (hm X).1 hX
    exact h4 ▸ ⟨leC_ot (hO X h3), ot_leC (hO X h3)⟩
  · -- the union of the condition contains `ω₁`
    have h3 : ω₁ ⊆ sUnion (sep (power ω₂) fun X => ot X = ω₁ ∧ X ∩ ω₁ ≼ᶜ omega) := fun z hz => by
      obtain ⟨X, hX⟩ := hC.ne_empty
      obtain ⟨h3, h4, h5⟩ := (hm X).1 hX
      obtain ⟨h6, h7⟩ := (ot_eq_omega1_iff h1 (hO X h3)).1 h4
      have h8 : ∀ {A : V}, A ≼ᶜ omega → A ∪ upair z z ≼ᶜ omega := fun hA =>
        union_leC_ord isOrd_omega (Subset.refl _) hA (leC_of (F := fun _ => ∅)
          (fun _ _ => empty_mem_omega) fun a b ha hb _ => by
            rw [mem_upair, or_self] at ha hb; rw [ha, hb])
      have h9 : X ∪ upair z z ⊆ ω₂ := fun y hy => by
        rcases mem_union.1 hy with hy | hy
        · exact h3 y hy
        · rw [mem_upair, or_self] at hy; exact hy ▸ (h2 ▸ subset_csucc h1.1) z hz
      have h10 : ∀ y, (X ∪ upair z z) ∩ y ⊆ X ∩ y ∪ upair z z := fun y w hw => by
        simp only [mem_inter, mem_union] at hw ⊢; tauto
      refine mem_sUnion.2 ⟨X ∪ upair z z, (hm _).2 ⟨h9, (ot_eq_omega1_iff h1 (hO _ h9)).2
        ⟨fun h' => h6 ((leC_of_subset fun y hy => mem_union.2 (.inl hy)).trans h'),
          fun x hx => ?_⟩, (leC_of_subset (h10 ω₁)).trans (h8 h5)⟩, by simp⟩
      rcases mem_union.1 hx with hx | hx
      · exact (leC_of_subset (h10 x)).trans (h8 (h7 x hx))
      · rw [mem_upair, or_self] at hx
        exact (leC_of_subset fun y hy => (mem_inter.1 hy).2).trans (hx ▸ ((h1.2 z).1 hz).2)
    obtain ⟨d, hd, h4, h5⟩ := gen_dir hS hP
    obtain ⟨D, hD⟩ := gen_ne_empty hd
    have h6 := ((hm _).1 (h4.2 D hD)).2.2
    have h7 := h5.2 D hD
    rw [show sUnion (pkEq ω₁ ω₁) = ω₁ from gen_sUnion_subs (o := some ω₁) hP] at h7
    rw [inter_inter_of h3] at h6
    exact mem_irrefl ω₁ ((h1.2 ω₁).2 ⟨h1.1, (mem_pkEq.1 h7).2.2.trans h6⟩)

end Larson2012
