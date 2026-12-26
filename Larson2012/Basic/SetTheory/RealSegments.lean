module

public import SetModel.Suslin.PointedTrees

/-!
# Finite initial segments of a real

Two finite sequences that are contained in the same real are comparable
(`subset_or_subset_of_subset`), and they have the values of the real (`app_eq_of_subset`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] [IsZF V]

/-- Two finite initial segments of the same real are comparable. -/
theorem subset_or_subset_of_subset {s t x : V} (hx : x ∈ Rl V) (hs : s ∈ FinSeq (omega : V))
    (ht : t ∈ FinSeq (omega : V)) (hsx : s ⊆ x) (htx : t ⊆ x) : s ⊆ t ∨ t ⊆ s := by
  obtain ⟨h1, -⟩ := mem_FinSeq_dom hs
  obtain ⟨h2, -⟩ := mem_FinSeq_dom ht
  rcases (isOrd_of_mem_omega h1).mem_or_subset (isOrd_of_mem_omega h2) with h | h
  · exact .inl (subset_of_dom_subset hs ht (mem_Rl.1 hx) hsx htx ((isOrd_of_mem_omega h2).1 _ h))
  · exact .inr (subset_of_dom_subset ht hs (mem_Rl.1 hx) htx hsx h)

/-- A finite sequence that is contained in a real has the same values. -/
theorem app_eq_of_subset {s x m : V} (hx : x ∈ Rl V) (hs : s ∈ FinSeq (omega : V)) (hsx : s ⊆ x)
    (hm : m ∈ dom s) : app s m = app x m := by
  rw [← rst_dom_eq_of_subset hs (mem_Rl.1 hx) hsx]
  exact (mem_Rl.1 hx).app_rst (mem_omega_subset (mem_FinSeq_dom hs).1) hm

end SetModel
