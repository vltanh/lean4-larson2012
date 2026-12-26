module

public import Larson2012.Tower
public import Larson2012.ForcingApplications.DenseEmbeddings
public import SetModel.UniversallyBaire.CountableSystem

/-!
# Two forms of the countable tower

The conditions of the countable tower `ℚ_{<δ}` of the notes are the stationary sets `a ∈ V_δ` of
countably infinite sets, for functions on finite sequences. The conditions of the tower
`condQ δ` of SetModel are the stationary sets of sets of size at most `ω`, for functions on finite
sets. A set of countable sets that is stationary for one kind of functions is stationary for the
other one, and the first tower is a dense subset of the second one
(`isDenseEmb_towF_towerQ`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

section ZF

variable {V : Type u} [L.Structure V] [IsZF V] {A s : V}

/-- Every finite subset of `A` is the range of a finite sequence of elements of `A`. -/
theorem exists_ran_eq_of_mem_fins (hs : s ∈ fins A) : ∃ t, t ∈ FinSeq A ∧ ran t = s := by
  obtain ⟨k, hk, f, hf, h⟩ := exists_fin_enum hs
  exact ⟨f, mem_FinSeq.2 ⟨k, hk, hf⟩, h⟩

end ZF

section ZFC

variable {V : Type u} [L.Structure V] [IsZFC V] {a δ : V}

/-- A set that is stationary for functions on finite sequences is stationary for functions on finite
sets. -/
theorem Stat.isStat (ha : Stat a) : IsStat a := fun F hF => by
  obtain ⟨h, hh⟩ := exists_fins_enum hF
  obtain ⟨h0, h1⟩ := stat_iff.1 ha
  obtain ⟨z, hz⟩ := nonempty_iff.1 h0
  -- the enumerations of the values of `F`
  obtain ⟨g, -, hg⟩ := exists_fn (R := fun w y => y ∈ sUnion a ∧
      (app (app h (ran (psnd w))) (pfst w) ∈ sUnion a → y = app (app h (ran (psnd w))) (pfst w)))
    (prod omega (FinSeq (sUnion a))) fun w _ => by
      by_cases h2 : app (app h (ran (psnd w))) (pfst w) ∈ sUnion a
      · exact ⟨_, h2, fun _ => rfl⟩
      · exact ⟨z, hz, fun h3 => (h2 h3).elim⟩
  obtain ⟨f, hf, h2⟩ := exists_closedSeq_all (X := sUnion a)
    (F := fun i => lam (FinSeq (sUnion a)) fun s => app g (opair i s)) (by prove_def) fun i hi =>
      (isFn_lam _).isFunc fun s hs => by
        rw [app_lam hs]; exact (hg _ (opair_mem_prod.2 ⟨hi, hs⟩)).1
  obtain ⟨x, hx, h3⟩ := h1 f hf
  have hxa := subset_sUnion hx
  refine ⟨x, hx, fun s hs y hy => ?_⟩
  obtain ⟨t, ht, rfl⟩ := exists_ran_eq_of_mem_fins hs
  obtain ⟨i, hi, h4⟩ := (hh _ (fins_mono hxa _ hs)).2 y hy
  have h5 := h2 x hxa h3 i hi t ht
  have ht' := FinSeq_subset hxa t ht
  have h6 := (hg _ (opair_mem_prod.2 ⟨hi, ht'⟩)).2
  rw [pfst_opair, psnd_opair, h4] at h6
  rwa [app_lam ht', h6 (fins_subset (hF.app_mem (fins_mono hxa _ hs)) y hy)] at h5

/-- A stationary set of countable sets, for functions on finite sets, has below it a condition of
the countable tower of the notes. -/
theorem exists_mem_tow_of_mem_condQ (h : Suits (some omega) δ) (ha : a ∈ condQ δ) :
    ∃ b, b ∈ tow (some omega) δ ∧ Pr b a := by
  have hl := h.lim
  obtain ⟨haV, hs, hω⟩ := mem_condQ.1 ha
  have hωV : (omega : V) ∈ Vs δ := ord_mem_Vs hl h.omega_mem
  let X : V := sUnion a ∪ omega
  have hX : X ∈ Vs δ := union_mem_Vs hl (sUnion_mem_Vs hl haV) hωV
  have hm : ∀ A, A ∈ sep (pkEq X omega) (fun A => A ∩ sUnion a ∈ a) ↔
      (A ⊆ X ∧ A ≼ᶜ omega ∧ omega ≼ᶜ A) ∧ A ∩ sUnion a ∈ a := fun A => by
    rw [mem_sep, mem_pkEq]
  -- a set in the lift that is closed under a function and contains a given point
  have key : ∀ f, IsFunc f (FinSeq X) X → ∀ x, x ∈ X → ∃ A,
      A ∈ sep (pkEq X omega) (fun A => A ∩ sUnion a ∈ a) ∧ x ∈ A ∧ ClosedSeq f A := by
    intro f hf x hx
    obtain ⟨Y, hYω, hYa, hωY, hPY, happ, hpair, hcomp, hfin⟩ := hs.exists_closed hω δ (opair f x)
    have hfY : f ∈ Y := by simpa using (hcomp _ hPY).1
    have hxY : x ∈ Y := by simpa using (hcomp _ hPY).2
    have h1 : (Y ∩ X) ∩ sUnion a = Y ∩ sUnion a := SetModel.ext fun z => by
      simp only [mem_inter, X, mem_union]; tauto
    refine ⟨Y ∩ X, (hm _).2 ⟨⟨fun z hz => (mem_inter.1 hz).2,
      (leC_of_subset fun z hz => (mem_inter.1 hz).1).trans hYω, leC_of_subset fun z hz =>
        mem_inter.2 ⟨hωY z hz, mem_union.2 (.inr hz)⟩⟩, h1 ▸ hYa⟩, mem_inter.2 ⟨hxY, hx⟩,
      fun s hs => ?_⟩
    have hsX := FinSeq_subset (fun z hz => (mem_inter.1 hz).2) s hs
    obtain ⟨n, hn, hs'⟩ := mem_FinSeq.1 hs
    refine mem_inter.2 ⟨happ _ _ hfY (hfin s (fins_mono (fun z hz => ?_) s (hs'.mem_fins hn))
      fun z hz => ?_), hf.app_mem hsX⟩
    · obtain ⟨i, y, hi, hy, rfl⟩ := mem_prod.1 hz
      exact hpair _ _ (hωY i (mem_omega_subset hn i hi)) (mem_inter.1 hy).1
    · obtain ⟨i, y, hi, hy, rfl⟩ := mem_prod.1 (hs'.1 z hz)
      exact Vs_mono hl.1 hl.1.succ (hl.1.succ.1 _ (by simp)) _ (opair_mem_Vs hl
        (ord_mem_Vs hl (hl.1.trans (mem_omega_subset hn i hi) h.omega_mem))
        (isTrans_Vs hl.1 _ hX y (mem_inter.1 hy).2))
  have hU : sUnion (sep (pkEq X omega) fun A => A ∩ sUnion a ∈ a) = X := by
    refine Subset.antisymm (fun z hz => ?_) fun z hz => ?_
    · obtain ⟨A, hA, hz⟩ := mem_sUnion.1 hz
      exact ((hm A).1 hA).1.1 z hz
    · obtain ⟨A, hA, hzA, -⟩ := key (lam (FinSeq X) fun _ => z)
        ((isFn_lam _).isFunc fun s hs => by rw [app_lam hs]; exact hz) z hz
      exact mem_sUnion.2 ⟨A, hA, hzA⟩
  have h0 : (∅ : V) ∈ X := mem_union.2 (.inr empty_mem_omega)
  refine ⟨_, mem_tow_some.2 ⟨isTrans_mem_Vs hl (fun A hA => mem_power.2 ((hm A).1 hA).1.1)
    (power_mem_Vs hl hX), stat_iff.2 ⟨by rw [hU]; exact nonempty_iff.2 ⟨_, h0⟩, fun f hf => ?_⟩,
    fun A hA => ((hm A).1 hA).1.2⟩, ?_, fun A hA => ((hm A).1 hA).2⟩
  · rw [hU] at hf
    obtain ⟨A, hA, -, h1⟩ := key f hf _ h0
    exact ⟨A, hA, h1⟩
  · rw [hU]; exact fun z hz => mem_union.2 (.inl hz)

/-- The countable tower of the notes is a dense subset of the countable tower of SetModel. -/
theorem isDenseEmb_towF_towerQ (h : Suits (some omega) δ) :
    IsDenseEmb (towF (some omega) δ h) (towerQ δ h.lim) (lam (tow (some omega) δ) fun a => a) := by
  have hm : ∀ a, a ∈ tow (some omega) δ → a ∈ condQ δ := fun a ha => by
    obtain ⟨h1, h2, h3⟩ := mem_tow_some.1 ha
    exact mem_condQ.2 ⟨h1, h2.isStat, fun x hx => (h3 x hx).1⟩
  have he : ∀ {a : V}, a ∈ tow (some omega) δ → app (lam (tow (some omega) δ) fun a => a) a = a :=
    fun ha => app_lam ha
  refine ⟨(isFn_lam _).isFunc fun a ha => by rw [app_lam ha]; exact hm a ha, fun p q hpq => ?_,
    fun p q hp hq hc => ?_, fun q hq => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := le_towF.1 hpq
    rw [he h1, he h2]
    exact le_towerRel.2 ⟨hm _ h1, hm _ h2, h3⟩
  · obtain ⟨r, h1, h2⟩ := hc
    rw [he hp] at h1
    rw [he hq] at h2
    obtain ⟨h1, -, h3⟩ := le_towerRel.1 h1
    obtain ⟨b, hb, h4⟩ := exists_mem_tow_of_mem_condQ h h1
    exact ⟨b, le_towF.2 ⟨hb, hp, h4.trans h3⟩, le_towF.2 ⟨hb, hq, h4.trans (le_towerRel.1 h2).2.2⟩⟩
  · obtain ⟨b, hb, h1⟩ := exists_mem_tow_of_mem_condQ h hq
    exact ⟨b, hb, by rw [he hb]; exact le_towerRel.2 ⟨hm _ hb, hq, h1⟩⟩

end ZFC

end Larson2012
