module

public import Larson2012.Tower
public import Larson2012.StationaryTower.StationarySets

/-!
# Generic filters on the stationary towers

General facts on a generic filter `G` on the tower `towF o α h`, and on the classes `[f]_G`.

* `gen_dense`: `G` meets every definable class that is dense below one of its elements.
* `gen_of_pr`: a set `b` of elements of `subs o (⋃ b)` that contains the projections of the elements
  of some `a ∈ G` belongs to `G`. In particular the projection of `a` to a smaller set belongs to
  `G` if it is a condition (`gen_proj`).
* `liftTo o a X`: the lift of `a` to a set `X ⊇ ⋃ a`. If `a ∈ G`, then it belongs to `G`
  (`gen_lift`).
* `gen_sep`: if a property holds for the projections to `⋃ a` of the elements of some `c ∈ G`, then
  the set of the elements of `a` with this property belongs to `G`, with the same union.
* `gen_club`, `gen_fine`, `gen_app`: almost all elements of `a ∈ G` are closed under a given
  function, contain a given element of `⋃ a`, are closed under a given function of one variable.
* `cl_mem_iff`, `cl_eq_iff`, `up_cl_iff`: Łoś's theorem in terms of one element of `G`, and
  `cl_mem_iff_sep`, `cl_eq_iff_sep`, `up_cl_iff_sep` in terms of the set of the arguments where the
  property holds, for functions with the same domain.
* `exists_cl`, `exists_cl_ge`: every element of the ultrapower is `[f]_G` for a function `f` with
  domain in `G`, and the domain can be taken to be `subs o X` for a set `X` that contains a given
  set.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

variable {V : Type u} [L.Structure V] {n : ℕ}

section ZF

variable [IsZF V] {o : Option V} {α a b c X Y Z A B : V}

/-- The lift of `a` to `X ⊇ ⋃ a`: the set of the `B ∈ subs o X` with `B ∩ ⋃ a ∈ a`. -/
noncomputable def liftTo (o : Option V) (a X : V) : V := sep (subs o X) fun B => B ∩ sUnion a ∈ a

@[defn] protected theorem DT.liftTo (o : Option V) {f g : (Fin n → V) → V} (hf : DT f)
    (hg : DT g) : DT fun c => liftTo o (f c) (g c) := by unfold Larson2012.liftTo; prove_def

theorem mem_liftTo : B ∈ liftTo o a X ↔ B ∈ subs o X ∧ B ∩ sUnion a ∈ a := by
  rw [liftTo, mem_sep]

theorem Fits.mono (h : Fits o X) (hXY : X ⊆ Y) : Fits o Y := by
  obtain ⟨x, hx⟩ := nonempty_iff.1 h.1
  exact ⟨nonempty_iff.2 ⟨x, hXY x hx⟩, fun κ hκ => (h.2 κ hκ).trans (leC_of_subset hXY)⟩

/-- The trace on `X` of an element of `subs o Y` has the right size if it contains a set that has
the right size. -/
theorem inter_mem_subs (hB : B ∈ subs o Y) (hA : A ∈ subs o Z) (hAB : A ⊆ B) (hAX : A ⊆ X) :
    B ∩ X ∈ subs o X := by
  have h1 : B ∩ X ⊆ X := fun z hz => (mem_inter.1 hz).2
  cases o with
  | none => exact mem_power.2 h1
  | some κ =>
    exact mem_pkEq.2 ⟨h1, (leC_of_subset fun z hz => (mem_inter.1 hz).1).trans (mem_pkEq.1 hB).2.1,
      (mem_pkEq.1 hA).2.2.trans (leC_of_subset fun z hz => mem_inter.2 ⟨hAB z hz, hAX z hz⟩)⟩

theorem subs_mono (hXY : X ⊆ Y) : subs o X ⊆ subs o Y := fun A hA => by
  cases o with
  | none => exact mem_power.2 (Subset.trans (mem_power.1 hA) hXY)
  | some κ =>
    obtain ⟨h1, h2⟩ := mem_pkEq.1 hA
    exact mem_pkEq.2 ⟨Subset.trans h1 hXY, h2⟩

/-- A set that is stationary in some `S ⊆ P(X)` is stationary in `P(X)`. -/
theorem IsStatIn.to_power {S : V} (h : IsStatIn S X a) : IsStatIn (power X) X a := by
  obtain ⟨h1, h2, h3⟩ := isStatIn_iff.1 h
  refine isStatIn_iff.2 ⟨h1, h2, fun f hf => ?_⟩
  obtain ⟨A, hA, -, hcl⟩ := h3 f hf
  exact ⟨A, hA, h2 A hA, hcl⟩

/-- A stationary set is stationary in every `S` that contains it. -/
theorem Stat.isStatIn {S : V} (h : Stat a) (hS : a ⊆ S) : IsStatIn S (sUnion a) a := by
  obtain ⟨h1, h2, h3⟩ := isStatIn_iff.1 h
  refine isStatIn_iff.2 ⟨h1, h2, fun f hf => ?_⟩
  obtain ⟨A, hA, -, hcl⟩ := h3 f hf
  exact ⟨A, hA, hS A hA, hcl⟩

theorem Stat.ne_empty (h : Stat a) : ∃ A, A ∈ a := by
  obtain ⟨x, hx⟩ := nonempty_iff.1 (stat_iff.1 h).1
  obtain ⟨A, hA, -⟩ := mem_sUnion.1 hx
  exact ⟨A, hA⟩

theorem fits_of_mem_tow (h : a ∈ tow o α) : Fits o (sUnion a) := by
  obtain ⟨-, h1, h2⟩ := mem_tow.1 h
  refine ⟨h1.1, fun κ hκ => ?_⟩
  subst hκ
  obtain ⟨A, hA⟩ := h1.ne_empty
  obtain ⟨h3, -, h4⟩ := mem_pkEq.1 (h2 A hA)
  exact h4.trans (leC_of_subset h3)

theorem sUnion_mem_Vs_of_mem_tow (hα : IsLim α) (h : a ∈ tow o α) : sUnion a ∈ Vs α :=
  sUnion_mem_Vs hα (mem_tow.1 h).1

/-- The union of a set of subsets of `X` that contains the traces on `X` of the elements of `a`. -/
theorem sUnion_eq_of_pr (h : X ⊆ sUnion a) (hb : b ⊆ power X)
    (h' : ∀ A, A ∈ a → A ∩ X ∈ b) : sUnion b = X := by
  refine Subset.antisymm (fun z hz => ?_) fun z hz => ?_
  · obtain ⟨A, hA, hz⟩ := mem_sUnion.1 hz
    exact mem_power.1 (hb A hA) z hz
  · obtain ⟨A, hA, hzA⟩ := mem_sUnion.1 (h z hz)
    exact mem_sUnion.2 ⟨_, h' A hA, mem_inter.2 ⟨hzA, hz⟩⟩

end ZF

section ZFC

variable [IsZFC V] {o : Option V} {α a b c d f g X Y Z : V}

/-- A set that contains the projections of the elements of a stationary set is stationary, by
Lemma 1.3(1). -/
theorem Stat.of_pr (ha : Stat a) (h : Pr a b) (hb : sUnion b ≠ ∅) : Stat b := by
  obtain ⟨-, -, h1⟩ := isStatIn_iff.1 (lemma1_3_1 hb h.1 ha)
  refine stat_iff.2 ⟨hb, fun f hf => ?_⟩
  obtain ⟨A, hA, -, hcl⟩ := h1 f hf
  obtain ⟨B, hB, rfl⟩ := (mem_repl (by prove_def)).1 hA
  exact ⟨_, h.2 B hB, hcl⟩

/-- **The lift of a condition**, by Lemma 1.3(2) and (3). -/
theorem Suits.lift (h : Suits o α) (ha : a ∈ tow o α) (hX : X ∈ Vs α) (haX : sUnion a ⊆ X) :
    liftTo o a X ∈ tow o α ∧ sUnion (liftTo o a X) = X ∧ Pr (liftTo o a X) a := by
  obtain ⟨h1, h2, h3⟩ := mem_tow.1 ha
  have h4 : IsStatIn (power X) X (liftTo o a X) := by
    cases o with
    | none => exact lemma1_3_2 haX h2
    | some κ =>
      obtain ⟨h4, h5, -⟩ := h.size κ rfl
      exact (lemma1_3_3 h4 h5 ((fits_of_mem_tow ha).2 κ rfl) haX (h2.isStatIn h3)).to_power
  have h5 : sUnion (liftTo o a X) = X := stat_sUnion h4
  have h6 : liftTo o a X ⊆ subs o X := fun B hB => (mem_liftTo.1 hB).1
  refine ⟨mem_tow.2 ⟨isTrans_mem_Vs h.lim (Subset.trans h6 (subs_subset o X))
    (power_mem_Vs h.lim hX), ?_, by rwa [h5]⟩, h5, by rwa [h5], fun B hB => (mem_liftTo.1 hB).2⟩
  rw [Stat, h5]; exact h4

/-- A function on the finite sequences of elements of `X ⊆ Y` extends to `Y`: the traces on `X` of
the closed sets of the extension are closed. -/
theorem exists_extend_seq (hf : IsFunc f (FinSeq X) X) (hXY : X ⊆ Y) :
    ∃ g, IsFunc g (FinSeq Y) Y ∧ ∀ A, ClosedSeq g A → A ⊆ Y → ClosedSeq f (A ∩ X) := by
  obtain ⟨g, hg, h1⟩ := exists_fn (R := fun s y => y ∈ Y ∧ (s ∈ FinSeq X → y = app f s)) (FinSeq Y)
    fun s _ => by
      by_cases hs : s ∈ FinSeq X
      · exact ⟨app f s, hXY _ (hf.app_mem hs), fun _ => rfl⟩
      · exact ⟨app f ∅, hXY _ (hf.app_mem (empty_mem_FinSeq X)), fun h => (hs h).elim⟩
  refine ⟨g, hg.isFunc fun s hs => (h1 s hs).1, fun A hcl hA s hs => ?_⟩
  have h2 := FinSeq_subset (fun z hz => (mem_inter.1 hz).1) s hs
  have h3 := FinSeq_subset (fun z hz => (mem_inter.1 hz).2) s hs
  have h4 := (h1 s (FinSeq_subset hA s h2)).2 h3
  exact mem_inter.2 ⟨h4 ▸ hcl s h2, hf.app_mem h3⟩

/-- Closure under a function of one variable is closure under a function on finite sequences. -/
theorem exists_seq_of_app (hX : X ≠ ∅) (h : ∀ x, x ∈ Z → x ∈ X → app g x ∈ X) :
    ∃ f, IsFunc f (FinSeq X) X ∧
      ∀ A, A ⊆ X → ClosedSeq f A → ∀ x, x ∈ A → x ∈ Z → app g x ∈ A := by
  obtain ⟨x₀, hx₀⟩ := nonempty_iff.1 hX
  obtain ⟨f, hf, h1⟩ := exists_fn (R := fun s y => y ∈ X ∧ (app s ∅ ∈ Z → app s ∅ ∈ X →
    y = app g (app s ∅))) (FinSeq X) fun s _ => by
      by_cases hs : app s ∅ ∈ Z ∧ app s ∅ ∈ X
      · exact ⟨_, h _ hs.1 hs.2, fun _ _ => rfl⟩
      · exact ⟨x₀, hx₀, fun h h' => (hs ⟨h, h'⟩).elim⟩
  refine ⟨f, hf.isFunc fun s hs => (h1 s hs).1, fun A hA hcl x hx hxZ => ?_⟩
  have h2 : (∅ : V) ∈ succ (∅ : V) := by simp
  have h3 : lam (succ ∅) (fun _ => x) ∈ FinSeq A := mem_FinSeq.2 ⟨succ ∅,
    succ_mem_omega empty_mem_omega, (isFn_lam _).isFunc fun i hi => by rwa [app_lam hi]⟩
  have h4 := (h1 _ (FinSeq_subset hA _ h3)).2
  rw [app_lam h2] at h4
  exact h4 hxZ (hA x hx) ▸ hcl _ h3

section Generic

variable {h : Suits o α} {G : Generic (towF o α h)}

theorem gen_mem_tow (ha : a ∈ G) : a ∈ tow o α := G.mem_P ha

theorem gen_stat (ha : a ∈ G) : Stat a := (mem_tow.1 (gen_mem_tow ha)).2.1

theorem gen_subset (ha : a ∈ G) : a ⊆ subs o (sUnion a) := (mem_tow.1 (gen_mem_tow ha)).2.2

theorem gen_mem_Vs (ha : a ∈ G) : a ∈ Vs α := (mem_tow.1 (gen_mem_tow ha)).1

theorem gen_sUnion_mem_Vs (ha : a ∈ G) : sUnion a ∈ Vs α :=
  sUnion_mem_Vs_of_mem_tow h.lim (gen_mem_tow ha)

theorem gen_fits (ha : a ∈ G) : Fits o (sUnion a) := fits_of_mem_tow (gen_mem_tow ha)

theorem gen_ne_empty (ha : a ∈ G) : ∃ A, A ∈ a := (gen_stat ha).ne_empty

theorem gen_dir (ha : a ∈ G) (hb : b ∈ G) : ∃ c, c ∈ G ∧ Pr c a ∧ Pr c b :=
  (uf G).dir a b ha hb

theorem gen_up (ha : a ∈ G) (hb : b ∈ tow o α) (hab : Pr a b) : b ∈ G :=
  G.up ha (le_towF.2 ⟨gen_mem_tow ha, hb, hab⟩)

/-- **Density.** If every condition below `a ∈ G` has an extension in a definable class, then some
element of `G` below `a` is in the class. -/
theorem gen_dense (ha : a ∈ G) {D : V → Prop}
    (hd : ∀ b, b ∈ tow o α → Pr b a → ∃ c, c ∈ tow o α ∧ Pr c b ∧ D c)
    (hD : DP fun c : Fin 1 → V => D (c 0) := by prove_def) : ∃ b, b ∈ G ∧ Pr b a ∧ D b := by
  obtain ⟨b, hb, hba, h1⟩ := G.meets_below hD ha fun q hq => by
    obtain ⟨h1, -, h2⟩ := le_towF.1 hq
    obtain ⟨c, h3, h4, h5⟩ := hd q h1 h2
    exact ⟨c, le_towF.2 ⟨h3, h1, h4⟩, h5⟩
  exact ⟨b, hb, (le_towF.1 hba).2.2, h1⟩

/-- A set `b` of elements of `subs o (⋃ b)` that contains the projections of the elements of some
`a ∈ G` belongs to `G`. -/
theorem gen_of_pr (ha : a ∈ G) (hab : Pr a b) (h0 : sUnion b ≠ ∅)
    (hb : b ⊆ subs o (sUnion b)) : b ∈ G := by
  refine gen_up ha (mem_tow.2 ⟨isTrans_mem_Vs h.lim (Subset.trans hb (subs_subset o _))
    (power_mem_Vs h.lim ?_), (gen_stat ha).of_pr hab h0, hb⟩) hab
  exact isTrans_mem_Vs h.lim hab.1 (gen_sUnion_mem_Vs ha)

/-- The same with the union of `b` given: `b` is a set of elements of `subs o X`. -/
theorem gen_of_inter (ha : a ∈ G) (h0 : X ≠ ∅) (hX : X ⊆ sUnion a) (hb : b ⊆ subs o X)
    (hab : ∀ A, A ∈ a → A ∩ X ∈ b) : b ∈ G ∧ sUnion b = X := by
  have h1 := sUnion_eq_of_pr hX (Subset.trans hb (subs_subset o X)) hab
  exact ⟨gen_of_pr ha (by rw [Pr, h1]; exact ⟨hX, hab⟩) (h1 ▸ h0) (by rwa [h1]), h1⟩

/-- **Upward projection.** The lift of an element of `G` belongs to `G`. -/
theorem gen_lift (ha : a ∈ G) (hX : X ∈ Vs α) (haX : sUnion a ⊆ X) :
    liftTo o a X ∈ G ∧ sUnion (liftTo o a X) = X ∧ Pr (liftTo o a X) a := by
  obtain ⟨h1, h2, h3⟩ := h.lift (gen_mem_tow ha) hX haX
  refine ⟨?_, h2, h3⟩
  obtain ⟨b, hb, -, h4⟩ := gen_dense ha (D := fun b => Pr b (liftTo o a X)) fun b hb hba => by
    have h4 := union_mem_Vs h.lim (sUnion_mem_Vs_of_mem_tow h.lim hb) hX
    obtain ⟨h5, h6, h7⟩ := h.lift hb h4 fun z hz => mem_union.2 (.inl hz)
    refine ⟨_, h5, h7, by rw [h2, h6]; exact fun z hz => mem_union.2 (.inr hz), fun B hB => ?_⟩
    have h8 : B ∩ sUnion a ∈ a := (h7.trans hba).2 B hB
    rw [h2, mem_liftTo, inter_inter_of haX]
    exact ⟨inter_mem_subs (mem_liftTo.1 hB).1 ((mem_tow.1 (gen_mem_tow ha)).2.2 _ h8)
      (fun z hz => (mem_inter.1 hz).1) fun z hz => haX z (mem_inter.1 hz).2, h8⟩
  exact gen_up hb h1 h4

/-- Below an element of `G` there is one whose union contains a given set. -/
theorem gen_exists_ge (ha : a ∈ G) {S : V} (hS : S ∈ Vs α) :
    ∃ b, b ∈ G ∧ Pr b a ∧ sUnion b = sUnion a ∪ S := by
  obtain ⟨h1, h2, h3⟩ := gen_lift ha (union_mem_Vs h.lim (gen_sUnion_mem_Vs ha) hS)
    fun z hz => mem_union.2 (.inl hz)
  exact ⟨_, h1, h3, h2⟩

/-- **Downward projection.** The projection of an element of `G` to `X` belongs to `G` if its
elements have the right size. -/
theorem gen_proj (ha : a ∈ G) (h0 : X ≠ ∅) (hX : X ⊆ sUnion a)
    (hs : ∀ A, A ∈ a → A ∩ X ∈ subs o X) :
    repl a (fun A => A ∩ X) ∈ G ∧ sUnion (repl a fun A => A ∩ X) = X :=
  gen_of_inter ha h0 hX (fun B hB => by
    obtain ⟨A, hA, rfl⟩ := (mem_repl (by prove_def)).1 hB
    exact hs A hA) fun A hA => (mem_repl (by prove_def)).2 ⟨A, hA, rfl⟩

/-- If a property holds for the projections to `⋃ a` of the elements of some `c ∈ G`, then the set
of the elements of `a` with this property belongs to `G`. -/
theorem gen_sep (ha : a ∈ G) (hc : c ∈ G) (hca : Pr c a) {P : V → Prop}
    (hP : ∀ A, A ∈ c → P (A ∩ sUnion a)) (hd : DP fun c : Fin 1 → V => P (c 0) := by prove_def) :
    sep a P ∈ G ∧ sUnion (sep a P) = sUnion a :=
  gen_of_inter hc (gen_fits ha).1 hca.1
    (fun A hA => gen_subset ha A ((mem_sep hd).1 hA).1)
    fun A hA => (mem_sep hd).2 ⟨hca.2 A hA, hP A hA⟩

/-- The part of `a` with a given property belongs to `G`, or the part without it does. -/
theorem gen_sep_or (ha : a ∈ G) {P : V → Prop}
    (hd : DP fun c : Fin 1 → V => P (c 0) := by prove_def) :
    (sep a P ∈ G ∧ sUnion (sep a P) = sUnion a) ∨
      (sep a (fun A => ¬ P A) ∈ G ∧ sUnion (sep a fun A => ¬ P A) = sUnion a) := by
  obtain ⟨c, hc, h1, h2⟩ := (uf G).ultra a ha (sep a P)
  have h3 : ∀ A, A ∈ c → (A ∩ sUnion a ∈ sep a P ↔ P (A ∩ sUnion a)) := fun A hA => by
    rw [mem_sep hd, and_iff_right (h1.2 A hA)]
  rcases h2 with h2 | h2
  · exact .inl (gen_sep ha hc h1 (fun A hA => (h3 A hA).1 (h2 A hA)) hd)
  · exact .inr (gen_sep ha hc h1 (fun A hA h' => h2 A hA ((h3 A hA).2 h')) hd.not)

/-- A property holds almost everywhere on `a ∈ G` if the part of `a` where it fails is not a
stationary set with the same union. -/
theorem gen_sep_of_not (ha : a ∈ G) {P : V → Prop}
    (hn : ¬ (Stat (sep a fun A => ¬ P A) ∧ sUnion (sep a fun A => ¬ P A) = sUnion a))
    (hd : DP fun c : Fin 1 → V => P (c 0) := by prove_def) :
    sep a P ∈ G ∧ sUnion (sep a P) = sUnion a :=
  (gen_sep_or ha hd).resolve_right fun h' => hn ⟨gen_stat h'.1, h'.2⟩

/-- **Relative clubs.** Almost all elements of `a ∈ G` have a trace on `X ⊆ ⋃ a` that is closed
under a given function on the finite sequences of elements of `X`. -/
theorem gen_club (ha : a ∈ G) (hX : X ⊆ sUnion a) (hf : IsFunc f (FinSeq X) X) :
    sep a (fun A => ClosedSeq f (A ∩ X)) ∈ G ∧
      sUnion (sep a fun A => ClosedSeq f (A ∩ X)) = sUnion a := by
  refine gen_sep_of_not ha fun ⟨h1, h2⟩ => ?_
  obtain ⟨g, hg, h3⟩ := exists_extend_seq hf hX
  obtain ⟨-, h4⟩ := stat_iff.1 h1
  rw [h2] at h4
  obtain ⟨A, hA, hcl⟩ := h4 g hg
  rw [mem_sep] at hA
  exact hA.2 (h3 A hcl (subset_sUnion hA.1))

/-- **Fineness.** Almost all elements of `a ∈ G` contain a given element of `⋃ a`. -/
theorem gen_fine (ha : a ∈ G) {x : V} (hx : x ∈ sUnion a) :
    sep a (fun A => x ∈ A) ∈ G ∧ sUnion (sep a fun A => x ∈ A) = sUnion a := by
  refine gen_sep_of_not ha fun ⟨_, h2⟩ => ?_
  rw [← h2] at hx
  obtain ⟨A, hA, hxA⟩ := mem_sUnion.1 hx
  rw [mem_sep] at hA
  exact hA.2 hxA

/-- Almost all elements of `a ∈ G` are closed under a given function of one variable. -/
theorem gen_app (ha : a ∈ G) (hg : ∀ x, x ∈ Z → x ∈ sUnion a → app g x ∈ sUnion a) :
    sep a (fun A => ∀ x, x ∈ A → x ∈ Z → app g x ∈ A) ∈ G ∧
      sUnion (sep a fun A => ∀ x, x ∈ A → x ∈ Z → app g x ∈ A) = sUnion a := by
  obtain ⟨f, hf, h1⟩ := exists_seq_of_app (gen_fits ha).1 hg
  obtain ⟨h2, h3⟩ := gen_club ha (Subset.refl _) hf
  refine gen_sep ha h2 (.of_subset (fun A hA => ?_) h3) fun A hA => ?_
  · rw [mem_sep] at hA; exact hA.1
  · rw [mem_sep] at hA
    have h4 := inter_eq_left_of (subset_sUnion hA.1)
    rw [h4] at hA ⊢
    exact h1 A (subset_sUnion hA.1) hA.2

/-- Almost all elements of `a ∈ G` that contain `T` contain a given subset `S` of `⋃ a` that injects
into `T`. -/
theorem gen_subset_of_leC (ha : a ∈ G) {S T : V} (hS : S ⊆ sUnion a) (hST : S ≼ᶜ T) :
    sep a (fun A => T ⊆ A → S ⊆ A) ∈ G ∧ sUnion (sep a fun A => T ⊆ A → S ⊆ A) = sUnion a := by
  obtain ⟨i, hi, hinj⟩ := hST
  obtain ⟨x₀, hx₀⟩ := nonempty_iff.1 (gen_fits ha).1
  obtain ⟨g, hg, h1⟩ := exists_fn (R := fun t y => y ∈ sUnion a ∧
    ∀ s, s ∈ S → app i s = t → y = s) T fun t _ => by
      by_cases ht : ∃ s, s ∈ S ∧ app i s = t
      · obtain ⟨s, hs, rfl⟩ := ht
        exact ⟨s, hS s hs, fun s' hs' h' => hinj _ _ hs hs' h'.symm⟩
      · exact ⟨x₀, hx₀, fun s hs h' => (ht ⟨s, hs, h'⟩).elim⟩
  obtain ⟨h2, h3⟩ := gen_app ha (g := g) (Z := T) fun t ht _ => (h1 t ht).1
  refine gen_sep ha h2 (.of_subset (fun A hA => ?_) h3) fun A hA hT s hs => ?_
  · rw [mem_sep] at hA; exact hA.1
  · rw [mem_sep] at hA
    rw [inter_eq_left_of (subset_sUnion hA.1)] at hT ⊢
    have h4 := hi.app_mem hs
    rw [← (h1 _ h4).2 s hs rfl]
    exact hA.2 _ (hT _ h4) h4

/-- Almost all elements of `a ∈ G` contain a given countable subset of `⋃ a`. -/
theorem gen_subset_of_countable (ha : a ∈ G) {S : V} (hS : S ⊆ sUnion a) (hc : S ≼ᶜ omega) :
    sep a (fun A => S ⊆ A) ∈ G ∧ sUnion (sep a fun A => S ⊆ A) = sUnion a := by
  sorry

/-- **Finite intersections** at a fixed level. -/
theorem gen_inter (ha : a ∈ G) (hb : b ∈ G) (hab : sUnion a = sUnion b) :
    a ∩ b ∈ G ∧ sUnion (a ∩ b) = sUnion a := by
  obtain ⟨c, hc, h1, h2⟩ := gen_dir ha hb
  exact gen_of_inter hc (gen_fits ha).1 h1.1 (fun A hA => gen_subset ha A (mem_inter.1 hA).1)
    fun A hA => mem_inter.2 ⟨h1.2 A hA, by rw [hab]; exact h2.2 A hA⟩

/-- A larger set of elements of `subs o (⋃ a)` belongs to `G`. -/
theorem gen_mono (ha : a ∈ G) (hab : a ⊆ b) (hb : b ⊆ subs o (sUnion a)) :
    b ∈ G ∧ sUnion b = sUnion a :=
  gen_of_inter ha (gen_fits ha).1 (Subset.refl _) hb fun A hA => by
    rw [inter_eq_left_of (subset_sUnion hA)]; exact hab A hA

theorem gen_subs (ha : a ∈ G) : subs o (sUnion a) ∈ G :=
  (gen_mono ha (gen_subset ha) (Subset.refl _)).1

theorem gen_sUnion_subs (hX : subs o X ∈ G) : sUnion (subs o X) = X := by
  have h1 : sUnion (subs o X) ⊆ X := fun z hz => by
    obtain ⟨A, hA, hz⟩ := mem_sUnion.1 hz
    exact mem_power.1 (subs_subset o X A hA) z hz
  exact h.sUnion_subs ((gen_fits hX).mono h1)

/-! ### The classes of functions -/

/-- A function with domain in `G`, as an element of the family of functions of the ultrapower. -/
def fncOf (G : Generic (towF o α h)) (ha : a ∈ G) (hf : IsFn f a) : (uf G).Fnc := ⟨f, a, ha, hf⟩

theorem fncOf_dm (ha : a ∈ G) (hf : IsFn f a) : (fncOf G ha hf).dm = a := hf.dom_eq

theorem fncOf_ev (ha : a ∈ G) (hf : IsFn f a) (A : V) :
    (fncOf G ha hf).ev A = app f (A ∩ sUnion a) := by
  rw [TowerUF.Fnc.ev, fncOf_dm]; rfl

theorem cl_eq_cls (ha : a ∈ G) (hf : IsFn f a) : cl G f = (uf G).cls (fncOf G ha hf) :=
  dite_eq_left ⟨a, ha, hf⟩

theorem exists_cl (u : (uf G).Ult) : ∃ a f, a ∈ G ∧ IsFn f a ∧ u = cl G f := by
  obtain ⟨⟨f, a, ha, hf⟩, rfl⟩ := (uf G).cls_surjective u
  exact ⟨a, f, ha, hf, (cl_eq_cls ha hf).symm⟩

/-- **Łoś's theorem** for formulas. -/
theorem los_cl_iff {k : ℕ} (φ : L.BoundedFormula Empty k) {f a : Fin k → V} (ha : ∀ i, a i ∈ G)
    (hf : ∀ i, IsFn (f i) (a i)) : φ.Realize Empty.elim (fun i => cl G (f i)) ↔
      ∃ c, c ∈ G ∧ (∀ i, Pr c (a i)) ∧
        ∀ A, A ∈ c → φ.Realize Empty.elim fun i => app (f i) (A ∩ sUnion (a i)) := by
  simp only [fun i => cl_eq_cls (ha i) (hf i)]
  refine ((uf G).los φ _).trans ?_
  simp only [TowerUF.AE, fncOf_dm, fncOf_ev]
  rfl

/-- **Łoś's theorem** for uniformly definable predicates. -/
theorem up_cl_iff {k : ℕ} {P : ∀ A : ZModel.{u}, (Fin k → A) → Prop} (hP : UP.{u} P)
    {f a : Fin k → V} (ha : ∀ i, a i ∈ G) (hf : ∀ i, IsFn (f i) (a i)) :
    P ⟨(uf G).Ult⟩ (fun i => cl G (f i)) ↔ ∃ c, c ∈ G ∧ (∀ i, Pr c (a i)) ∧
      ∀ A, A ∈ c → P ⟨V⟩ fun i => app (f i) (A ∩ sUnion (a i)) := by
  obtain ⟨φ, h1⟩ := hP
  refine (h1 ⟨(uf G).Ult⟩ _).trans ((los_cl_iff φ ha hf).trans ?_)
  simp only [h1]

/-- **Łoś's theorem** for functions with the same domain `a ∈ G`. -/
theorem up_cl_iff_sep {k : ℕ} {P : ∀ A : ZModel.{u}, (Fin k → A) → Prop} (hP : UP.{u} P)
    {f : Fin k → V} (ha : a ∈ G) (hf : ∀ i, IsFn (f i) a) :
    P ⟨(uf G).Ult⟩ (fun i => cl G (f i)) ↔ sep a (fun A => P ⟨V⟩ fun i => app (f i) A) ∈ G ∧
      sUnion (sep a fun A => P ⟨V⟩ fun i => app (f i) A) = sUnion a := by
  have hd : DP fun c : Fin 1 → V => P ⟨V⟩ fun i => app (f i) (c 0) :=
    (hP.dp ⟨V⟩).subst (t := fun i c => app (f i) (c 0)) fun i => by prove_def
  refine (up_cl_iff hP (fun _ => ha) hf).trans ⟨?_, fun h1 => ?_⟩
  · by_cases hk : Nonempty (Fin k)
    · rintro ⟨c, hc, h1, h2⟩
      exact gen_sep ha hc (h1 hk.some) h2 hd
    · rintro ⟨c, hc, -, h2⟩
      obtain ⟨d, hd', h3, h4⟩ := gen_dir ha hc
      refine gen_sep ha hd' h3 (fun A hA => ?_) hd
      have h5 := h2 _ (h4.2 A hA)
      rwa [show (fun i => app (f i) (A ∩ sUnion c ∩ sUnion a)) = fun i => app (f i) (A ∩ sUnion a)
        from funext fun i => (hk ⟨i⟩).elim] at h5
  · refine ⟨_, h1.1, fun _ => .of_subset (fun A hA => ((mem_sep hd).1 hA).1) h1.2, fun A hA => ?_⟩
    obtain ⟨h2, h3⟩ := (mem_sep hd).1 hA
    rwa [inter_eq_left_of (subset_sUnion h2)]

theorem cl_mem_iff (ha : a ∈ G) (hb : b ∈ G) (hf : IsFn f a) (hg : IsFn g b) :
    cl G f ∈ cl G g ↔ ∃ c, c ∈ G ∧ Pr c a ∧ Pr c b ∧
      ∀ A, A ∈ c → app f (A ∩ sUnion a) ∈ app g (A ∩ sUnion b) := by
  rw [cl_eq_cls ha hf, cl_eq_cls hb hg, TowerUF.cls_mem]
  simp only [fncOf_dm, fncOf_ev]
  rfl

theorem cl_eq_iff (ha : a ∈ G) (hb : b ∈ G) (hf : IsFn f a) (hg : IsFn g b) :
    cl G f = cl G g ↔ ∃ c, c ∈ G ∧ Pr c a ∧ Pr c b ∧
      ∀ A, A ∈ c → app f (A ∩ sUnion a) = app g (A ∩ sUnion b) := by
  rw [cl_eq_cls ha hf, cl_eq_cls hb hg, TowerUF.cls_eq]
  simp only [fncOf_dm, fncOf_ev]
  rfl

theorem cl_mem_iff_sep (ha : a ∈ G) (hf : IsFn f a) (hg : IsFn g a) :
    cl G f ∈ cl G g ↔ sep a (fun A => app f A ∈ app g A) ∈ G ∧
      sUnion (sep a fun A => app f A ∈ app g A) = sUnion a :=
  up_cl_iff_sep (P := fun _ c => c 0 ∈ c 1) (by prove_up) (f := ![f, g]) ha
    (by intro i; fin_cases i <;> assumption)

theorem cl_eq_iff_sep (ha : a ∈ G) (hf : IsFn f a) (hg : IsFn g a) :
    cl G f = cl G g ↔ sep a (fun A => app f A = app g A) ∈ G ∧
      sUnion (sep a fun A => app f A = app g A) = sUnion a :=
  up_cl_iff_sep (P := fun _ c => c 0 = c 1) (by prove_up) (f := ![f, g]) ha
    (by intro i; fin_cases i <;> assumption)

/-- The constant functions represent the values of the generic embedding. -/
theorem cl_const (ha : a ∈ G) (x : V) : cl G (lam a fun _ => x) = (uf G).j x := by
  have h1 : IsFn (lam a fun _ => x) a := isFn_lam a
  rw [cl_eq_cls ha h1]
  refine TowerUF.cls_eq.2 ?_
  obtain ⟨c, hc, h2, h3⟩ := gen_dir ha ((uf G).cst x).dm_mem
  refine ⟨c, hc, by rwa [fncOf_dm], h3, fun A hA => ?_⟩
  rw [fncOf_ev, app_lam (h2.2 A hA), (uf G).cst_ev x h3 hA]

/-- A function on `a ∈ G` and its composition with the projection of some `b ∈ G` below `a`
represent the same element. -/
theorem cl_lift (ha : a ∈ G) (hf : IsFn f a) (hb : b ∈ G) (hba : Pr b a) :
    cl G (lam b fun A => app f (A ∩ sUnion a)) = cl G f :=
  (cl_eq_iff hb ha (isFn_lam b) hf).2 ⟨b, hb, .refl b, hba, fun A hA => by
    rw [inter_eq_left_of (subset_sUnion hA), app_lam hA]⟩

/-- Functions that agree on some `b ∈ G` below their domains represent the same element. -/
theorem cl_lam_congr (ha : a ∈ G) {F F' : V → V} (hF : DT fun c : Fin 1 → V => F (c 0))
    (hF' : DT fun c : Fin 1 → V => F' (c 0)) (hb : b ∈ G) (hba : Pr b a)
    (he : ∀ A, A ∈ b → F (A ∩ sUnion a) = F' (A ∩ sUnion a)) :
    cl G (lam a F) = cl G (lam a F') :=
  (cl_eq_iff ha ha (isFn_lam a hF) (isFn_lam a hF')).2 ⟨b, hb, hba, hba, fun A hA => by
    rw [app_lam (hba.2 A hA) hF, app_lam (hba.2 A hA) hF', he A hA]⟩

/-- Every element of the ultrapower is represented by a function whose domain is below a given
element of `G`. -/
theorem exists_cl_below (ha : a ∈ G) (u : (uf G).Ult) :
    ∃ b f, b ∈ G ∧ Pr b a ∧ IsFn f b ∧ u = cl G f := by
  obtain ⟨b, f, hb, hf, rfl⟩ := exists_cl u
  obtain ⟨c, hc, h1, h2⟩ := gen_dir ha hb
  exact ⟨c, _, hc, h1, isFn_lam c, (cl_lift hb hf hc h2).symm⟩

/-- A function on `a ∈ G` represents the same element as a function on `subs o (⋃ a)`. -/
theorem exists_cl_subs (ha : a ∈ G) (hf : IsFn f a) :
    ∃ g, IsFn g (subs o (sUnion a)) ∧ (∀ A, A ∈ a → app g A = app f A) ∧ cl G g = cl G f := by
  obtain ⟨g, hg, h1⟩ := exists_fn (R := fun A y => A ∈ a → y = app f A) (subs o (sUnion a))
    fun A _ => ⟨app f A, fun _ => rfl⟩
  have h2 := gen_subs ha
  have h3 : sUnion (subs o (sUnion a)) = sUnion a := gen_sUnion_subs h2
  refine ⟨g, hg, fun A hA => h1 A (gen_subset ha A hA) hA, (cl_eq_iff h2 ha hg hf).2
    ⟨a, ha, .of_subset (gen_subset ha) h3.symm, .refl a, fun A hA => ?_⟩⟩
  rw [h3, inter_eq_left_of (subset_sUnion hA)]
  exact h1 A (gen_subset ha A hA) hA

/-- Every element of the ultrapower is represented by a function on `subs o X` for a set `X ∈ V_α`
that contains a given set. -/
theorem exists_cl_ge {S : V} (hS : S ∈ Vs α) (u : (uf G).Ult) :
    ∃ X f, X ∈ Vs α ∧ S ⊆ X ∧ subs o X ∈ G ∧ IsFn f (subs o X) ∧ u = cl G f := by
  obtain ⟨a, f, ha, hf, rfl⟩ := exists_cl u
  obtain ⟨b, hb, h1, h2⟩ := gen_exists_ge ha hS
  obtain ⟨g, hg, -, h3⟩ := exists_cl_subs hb (isFn_lam b (F := fun A => app f (A ∩ sUnion a)))
  exact ⟨sUnion b, g, gen_sUnion_mem_Vs hb, by rw [h2]; exact fun z hz => mem_union.2 (.inr hz),
    gen_subs hb, hg, by rw [h3, cl_lift ha hf hb h1]⟩

end Generic

end ZFC

end Larson2012
