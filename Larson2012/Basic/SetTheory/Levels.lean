module

public import SetModel.Determinacy.MartinSteelInV

/-!
# Levels of the cumulative hierarchy

* `fins_subset_Vs`, `FinSeq_subset_Vs`: for a limit ordinal `l`, the finite subsets of `V_l` and the
  finite sequences of elements of `V_l` belong to `V_l`.
* `mem_Vs_succ_of_subset`, `Vs_subset_succ`, `not_Vs_succ_leC`: the level `V_{β+1}`.
* `exists_infinite_card`: an infinite set has the size of an infinite cardinal.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] {β D : V}

/-- A limit ordinal contains the natural numbers. -/
theorem omega_subset_of_isLim {l : V} (hl : IsLim l) : omega ⊆ l := fun _ hn =>
  omega_induction (P := fun n => n ∈ l) (by prove_def) (empty_mem_lim hl)
    (fun n _ ih => hl.2.2 n ih) hn

/-- Finite subsets of `V_l` belong to `V_l`, for limit ordinals `l`. -/
theorem fins_subset_Vs {l : V} (hl : IsLim l) : fins (Vs l) ⊆ Vs l := fun s h => by
  refine fins_induction (P := fun s => s ∈ Vs l) (ord_mem_Vs hl (empty_mem_lim hl))
    (fun s x _ hx ih => ?_) h
  exact union_mem_Vs hl ih (upair_mem_Vs hl hx hx)

/-- Finite sequences of elements of `V_l` belong to `V_l`, for limit ordinals `l`. -/
theorem FinSeq_subset_Vs {l : V} (hl : IsLim l) : FinSeq (Vs l) ⊆ Vs l := fun s h => by
  refine fins_subset_Vs hl _ (fins_mono (fun z hz => ?_) _ ((mem_sep).1 h).1)
  obtain ⟨a, b, ha, hb, rfl⟩ := mem_prod.1 hz
  exact opair_mem_Vs hl (ord_mem_Vs hl (omega_subset_of_isLim hl a ha)) hb

/-- A finite sequence that belongs to `V_l` is a sequence of elements of `V_l`. -/
theorem mem_FinSeq_Vs {l s T : V} (hl : IsLim l) (hs : s ∈ FinSeq T) (h : s ∈ Vs l) :
    s ∈ FinSeq (Vs l) := by
  obtain ⟨n, hn, hs⟩ := mem_FinSeq.1 hs
  refine mem_FinSeq.2 ⟨n, hn, hs.isFn.isFunc fun i hi => ?_⟩
  exact (mem_of_opair_mem_Vs hl (isTrans_Vs hl.1 _ h _ ((hs.opair_mem_iff hi).2 rfl))).2

theorem mem_Vs_succ_of_subset (hβ : IsOrd β) (h : D ⊆ Vs β) : D ∈ Vs (succ β) := by
  rw [Vs_succ hβ]; exact mem_power.2 h

theorem Vs_subset_succ (hβ : IsOrd β) : Vs β ⊆ Vs (succ β) :=
  Vs_mono hβ hβ.succ fun _ h => mem_succ.2 (.inl h)

theorem omega_leC_Vs (hβ : IsOrd β) (hω : omega ⊆ β) : omega ≼ᶜ Vs β :=
  leC_of_subset fun z hz => (mem_Vs hβ).2 (by
    rw [rk_ord (isOrd_of_mem_omega hz)]; exact hω z hz)

/-- A set that injects into `V_β` has size less than `|V_{β+1}|`. -/
theorem not_Vs_succ_leC (hβ : IsOrd β) {X : V} (h : X ≼ᶜ Vs β) : ¬ Vs (succ β) ≼ᶜ X := fun h' => by
  rw [Vs_succ hβ] at h'
  exact not_power_leC _ (h'.trans h)

/-- An infinite set has the size of an infinite cardinal. -/
theorem exists_infinite_card {c : V} (hc : omega ≼ᶜ c) :
    ∃ μ, IsCard μ ∧ omega ⊆ μ ∧ c ≼ᶜ μ ∧ μ ≼ᶜ c := by
  obtain ⟨μ, hμ, h1, h2⟩ := exists_card c
  exact ⟨μ, hμ, (hμ.1.mem_or_subset isOrd_omega).resolve_left fun h =>
    isCard_omega.2 μ h (hc.trans h1), h1, h2⟩

theorem singleton_leC {x κ : V} (hω : omega ⊆ κ) : upair x x ≼ᶜ κ :=
  leC_of (F := fun _ => ∅) (fun _ _ => hω _ empty_mem_omega) fun a b ha hb _ => by
    rw [mem_upair, or_self] at ha hb; rw [ha, hb]

theorem upair_mem_fins {X x y : V} (hx : x ∈ X) (hy : y ∈ X) : upair x y ∈ fins X := by
  rw [show upair x y = upair x x ∪ upair y y from ext fun z => by simp]
  exact union_mem_fins (singleton_mem_fins hx) (singleton_mem_fins hy)

end Larson2012
