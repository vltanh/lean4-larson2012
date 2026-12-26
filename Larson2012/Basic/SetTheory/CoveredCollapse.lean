module

public import SetModel.SetTheory.Collapse
public import SetModel.SetTheory.EndEmbedding

/-!
# The collapse of a class of sets that is covered by sets

Let `i` be an isomorphism of a model `N` with a class of elements of a model `U` of ZF. A set `T` of
`U` is a cover of this class if its elements are values of `i` and it contains `i z` whenever
`z ∈ y` and `i y ∈ T` (`IsCov`). If every value of `i` belongs to a cover, then the collapses of the
covers are the restrictions of one isomorphism of `N` with a transitive class of `U`
(`exists_covered_collapse`). In particular `N` is wellfounded in the sense of `U`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u v

variable {N : Type u} {U : Type v} [L.Structure N] [L.Structure U] [IsZF N] [IsZF U] {i : N → U}
  {T T' : U}

/-- The elements of the set `T` are values of `i`, and `T` contains the values of `i` at the
elements of `y` if it contains `i y`. -/
structure IsCov (i : N → U) (T : U) : Prop where
  exists_eq : ∀ u, u ∈ T → ∃ y, u = i y
  down : ∀ y z, i y ∈ T → z ∈ y → i z ∈ T

omit [IsZF N] in
theorem IsCov.union (h : IsCov i T) (h' : IsCov i T') : IsCov i (T ∪ T') :=
  ⟨fun u hu => (mem_union.1 hu).elim (h.exists_eq u) (h'.exists_eq u), fun y z hy hz =>
    mem_union.2 ((mem_union.1 hy).imp (fun h1 => h.down y z h1 hz) fun h1 => h'.down y z h1 hz)⟩

variable (hi : ∀ x y, i x ∈ i y ↔ x ∈ y)

include hi

omit [IsZF N] in
/-- Two covers give the same collapse. -/
theorem IsCov.col_eq (h : IsCov i T) (h' : IsCov i T') {x : U} (hx : x ∈ T) (hx' : x ∈ T') :
    col T x = col T' x := by
  refine col_congr (T := T ∩ T') (fun y hy _ z hz hzT => ?_) (fun z hz => ?_)
    (fun y hy _ z hz hzT => ?_) (mem_inter.2 ⟨hx, hx'⟩) hx
  · obtain ⟨y, rfl⟩ := h.exists_eq y (mem_inter.1 hy).1
    obtain ⟨z, rfl⟩ := h.exists_eq z hzT
    exact mem_inter.2 ⟨hzT, h'.down y z (mem_inter.1 hy).2 ((hi _ _).1 hz)⟩
  · exact iff_of_true (mem_inter.1 hz).1 (mem_inter.1 hz).2
  · obtain ⟨y, rfl⟩ := h.exists_eq y (mem_inter.1 hy).1
    obtain ⟨z, rfl⟩ := h'.exists_eq z hzT
    exact mem_inter.2 ⟨h.down y z (mem_inter.1 hy).1 ((hi _ _).1 hz), hzT⟩

omit [IsZF U] in
/-- A cover is extensional. -/
theorem IsCov.isExt (h : IsCov i T) : IsExt T := fun x y hx hy h1 => by
  obtain ⟨x, rfl⟩ := h.exists_eq x hx
  obtain ⟨y, rfl⟩ := h.exists_eq y hy
  refine congrArg i (ext fun z => ⟨fun hz => ?_, fun hz => ?_⟩)
  · exact (hi _ _).1 ((h1 _ (h.down x z hx hz)).1 ((hi _ _).2 hz))
  · exact (hi _ _).1 ((h1 _ (h.down y z hy hz)).2 ((hi _ _).2 hz))

/-- **The collapse of a covered class.** If every value of the isomorphism `i` of `N` with a class
of `U` belongs to a cover, then `N` is isomorphic to a transitive class of `U`, by the map that is
given on each cover by its Mostowski collapse. -/
theorem exists_covered_collapse (hinj : Function.Injective i) (h : ∀ x, ∃ T, IsCov i T ∧ i x ∈ T) :
    ∃ E : EndEmb N U, ∀ x T, IsCov i T → i x ∈ T → E x = col T (i x) := by
  choose T hT hx using h
  have key : ∀ x T', IsCov i T' → i x ∈ T' → col (T x) (i x) = col T' (i x) := fun x T' h1 h2 =>
    (hT x).col_eq hi h1 (hx x) h2
  have h2 : ∀ x y, ∃ T', IsCov i T' ∧ i x ∈ T' ∧ i y ∈ T' := fun x y =>
    ⟨_, (hT x).union (hT y), mem_union.2 (.inl (hx x)), mem_union.2 (.inr (hx y))⟩
  refine ⟨⟨fun x => col (T x) (i x), fun x y => ?_, fun x y hxy => ?_, fun x u hu => ?_⟩, key⟩
  · obtain ⟨T', h3, h4, h5⟩ := h2 x y
    rw [key x T' h3 h4, key y T' h3 h5, (h3.isExt hi).col_mem_iff h4, hi]
  · obtain ⟨T', h3, h4, h5⟩ := h2 x y
    change col (T x) (i x) = col (T y) (i y) at hxy
    rw [key x T' h3 h4, key y T' h3 h5] at hxy
    exact hinj ((h3.isExt hi).col_inj h4 h5 hxy)
  · obtain ⟨w, -, h4, rfl⟩ := mem_col.1 hu
    obtain ⟨y, rfl⟩ := (hT x).exists_eq w h4
    exact ⟨y, (key y _ (hT x) h4).symm⟩

end SetModel
