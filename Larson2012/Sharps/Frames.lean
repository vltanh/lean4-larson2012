module

public import Larson2012.Sharps.Indiscernibles

/-!
# Models of a theory of indiscernibles along a set of ordinals (Section 7)

A frame for a set `D` of ordinals is a model `Γ(B, α)`, where `α` is the order type of `D`, with the
increasing enumeration `φ` of its indiscernibles by the elements of `D` (`IsFrame`).

* `IsFrame.cor`: for two frames, the identity on `A` and the pairs `(φ(ξ), φ'(ξ))` form an
  elementary correspondence. If `D ⊆ D'`, then its definable closure is an elementary embedding of
  the first model in the second (`IsFrame.total`).
* `IsFrame.unique`: there is at most one frame for `D`.
* `IsBase A`: the conditions on a set `A` under which the elements of `A`, and `A` itself, are fixed
  by these embeddings and by the transitive collapse of their direct limits.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}
  {A B β β' I I' D D' E φ φ' ξ η ι x x' y : V}

@[defn] protected theorem DP.isEM {f g h k : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h)
    (hk : DT k) : DP fun c => IsEM (f c) (g c) (h c) (k c) := by
  simp only [isEM_iff]; prove_def

/-! ### The set of the constants -/

/-- The conditions on the set `A` of the constants under which it can be recovered from the models:

* no natural number is an element of `A`, because the numbers stand for the indiscernibles;
* the elements of the elements of `A` are elements of `A` or hereditarily finite, so that the
  transitive collapse of a hull that contains `A` fixes the elements of `A`;
* `A` is definable from finitely many of its elements, by the same formula in all models `L_β(A)`.

A set of reals `A` with `L(A) ∩ ℝ = A` satisfies them (`IsRealsOf.isBase`), and so do the sets
`tc({s}) ∖ ω`, for every set `s` that is not a natural number (`isBase_tc`), and `V_{γ+1} ∖ ω`, for
every ordinal `γ ≥ ω` (`isBase_Vs_succ`). -/
structure IsBase (A : V) : Prop where
  notMem : ∀ a, a ∈ A → a ∉ (omega : V)
  elem : ∀ a, a ∈ A → ∀ x, x ∈ a → x ∈ A ∨ x ∈ Vs (omega : V)
  defn : ∃ c p, c ∈ Vs (omega : V) ∧ p ∈ FinSeq A ∧
    ∀ β, IsOrd β → IsZFs (Lv A β) → DefBy (Lv A β) c p A

/-- An element of a model of ZF that is uniquely determined by a uniformly definable property with
parameters is defined by a formula. -/
theorem exists_defBy_of_up {P : ∀ M : ZModel.{u}, (Fin (n + 1) → M) → Prop} (hP : UP P) :
    ∃ c : V, c ∈ Vs (omega : V) ∧ ∀ (M : V) (_ : IsZFs M) [IsZF (setSub M)] (v : Fin n → setSub M)
      (x : setSub M), (∀ z : setSub M, P ⟨setSub M⟩ (Fin.snoc v z) ↔ z = x) →
        DefBy M c (sq fun i => (v i : V)) x := by
  obtain ⟨φ, hφ⟩ := hP
  refine ⟨code φ, code_mem_Vs φ, fun M _ _ v x h => ⟨x.2, fun z hz => ?_⟩⟩
  obtain ⟨z, rfl⟩ : ∃ z' : setSub M, (z' : V) = z := ⟨⟨z, hz⟩, rfl⟩
  have h1 : snoc (SetModel.sq fun i => (v i : V)) z =
      SetModel.sq fun i => ((Fin.snoc v z : Fin (n + 1) → setSub M) i : V) := by
    rw [SetModel.sq]
    simp
  rw [h1]
  refine (sq_mem_Sat φ fun i =>
    ((Fin.snoc v z : Fin (n + 1) → setSub M) i).property).trans ?_
  rw [SetModel.rIn_iff, ← hφ ⟨setSub M⟩, h, Subtype.ext_iff]

/-- A set of reals belongs to `V_κ` for every limit ordinal `κ > ω`. -/
theorem IsRealsOf.mem_Vs {κ : V} (hA : IsRealsOf A) (hκ : IsLim κ) (hω : omega ∈ κ) :
    A ∈ Vs κ := by
  have h1 := ord_mem_Vs hκ hω
  refine isTrans_mem_Vs hκ (fun x hx => ?_) (power_mem_Vs hκ (prod_mem_Vs hκ h1 h1))
  exact mem_power.2 (mem_Rl.1 (hA.1 x hx)).1

/-- The reals of `L_β(A)` are exactly the elements of `A`. -/
theorem IsRealsOf.mem_Rl_iff (hA : IsRealsOf A) (hβ : IsOrd β) (hZ : IsZFs (Lv A β))
    [IsZF (setSub (Lv A β))] (z : setSub (Lv A β)) : z ∈ Rl (setSub (Lv A β)) ↔ (z : V) ∈ A :=
  (setEmb hZ.1).mem_Rl_iff.symm.trans ⟨fun h => hA.2 _ h ⟨β, hβ, z.2⟩, fun h => hA.1 _ h⟩

theorem IsRealsOf.coe_Rl (hA : IsRealsOf A) (hβ : IsOrd β) (hZ : IsZFs (Lv A β))
    [IsZF (setSub (Lv A β))] : (Rl (setSub (Lv A β)) : V) = A := ext fun z =>
  ⟨fun hz => (hA.mem_Rl_iff hβ hZ ⟨z, hZ.1 _ (Rl (setSub (Lv A β))).2 _ hz⟩).1
    (SetModel.coe_mem_coe.1 hz), fun hz => SetModel.coe_mem_coe.2 ((hA.mem_Rl_iff hβ hZ
      ⟨z, hZ.1 _ (self_mem_Lv A β) _ hz⟩).2 hz)⟩

theorem IsRealsOf.isBase (hA : IsRealsOf A) : IsBase A := by
  refine ⟨hA.notMem_omega, fun a ha x hx => .inr ?_, ?_⟩
  · obtain ⟨m, k, hm, hk, rfl⟩ := mem_prod.1 ((mem_Rl.1 (hA.1 _ ha)).1 _ hx)
    exact opair_mem_Vs_omega (mem_Vs_omega_of_mem_omega hm) (mem_Vs_omega_of_mem_omega hk)
  · obtain ⟨c, hc, h⟩ := exists_defBy_of_up.{u} (V := V) (n := 0) (P := fun M v => v 0 = Rl M)
      (by prove_up)
    refine ⟨c, ∅, hc, empty_mem_FinSeq _, fun β hβ hZ => ?_⟩
    have := hZ.isZF
    have h1 := h (Lv A β) hZ ![] (Rl (setSub (Lv A β))) fun z => Iff.rfl
    rwa [hA.coe_Rl hβ hZ] at h1

/-- The set `tc({s}) ∖ ω` is a set of constants, for every set `s` that is not a natural number. It
is definable from its element `s`. -/
theorem isBase_tc {s : V} (hs : s ∉ (omega : V)) : IsBase (tc (upair s s) \ omega) := by
  have hsA : s ∈ tc (upair s s) \ omega :=
    mem_sdiff.2 ⟨subset_tc _ _ (mem_upair.2 (.inl rfl)), hs⟩
  refine ⟨fun a ha => (mem_sdiff.1 ha).2, fun a ha x hx => ?_, ?_⟩
  · by_cases h : x ∈ (omega : V)
    · exact .inr (mem_Vs_omega_of_mem_omega h)
    · exact .inl (mem_sdiff.2 ⟨isTrans_tc _ _ (mem_sdiff.1 ha).1 _ hx, h⟩)
  · obtain ⟨c, hc, h⟩ := exists_defBy_of_up.{u} (V := V) (n := 1)
      (P := fun _ v => v 1 = tc (upair (v 0) (v 0)) \ omega) (by prove_up)
    refine ⟨c, SetModel.sq ![s], hc, sq_mem_FinSeq fun i => by fin_cases i; exact hsA,
      fun β _ hZ => ?_⟩
    have := hZ.isZF
    let e := setEmb hZ.1
    let s' : setSub (Lv _ β) := ⟨s, hZ.1 _ (self_mem_Lv _ β) _ hsA⟩
    have h1 := h _ hZ ![s'] (tc (upair s' s') \ omega) fun z => Iff.rfl
    rw [show ((tc (upair s' s') \ omega : setSub (Lv (tc (upair s s) \ omega) β)) : V) =
      tc (upair s s) \ omega from by
        refine (e.map_sdiff _ _).trans ?_
        rw [e.map_tc, e.map_upair, e.map_omega]; rfl] at h1
    convert h1 using 2
    exact funext fun i => by fin_cases i; rfl

/-- The set `V_{γ+1} ∖ ω` is a set of constants, for every ordinal `γ ≥ ω`. It is definable from its
element `V_γ`. -/
theorem isBase_Vs_succ {γ : V} (hγ : IsOrd γ) (hω : omega ⊆ γ) :
    IsBase (Vs (succ γ) \ omega) := by
  have hω' : (omega : V) ⊆ Vs γ := fun n hn => ord_subset_Vs_self hγ n (hω n hn)
  have hA : Vs γ ∈ Vs (succ γ) \ omega := mem_sdiff.2
    ⟨by rw [Vs_succ hγ]; exact mem_power.2 (Subset.refl _), fun h => mem_irrefl _ (hω' _ h)⟩
  refine ⟨fun a ha => (mem_sdiff.1 ha).2, fun a ha x hx => ?_, ?_⟩
  · by_cases h : x ∈ (omega : V)
    · exact .inr (mem_Vs_omega_of_mem_omega h)
    · exact .inl (mem_sdiff.2 ⟨isTrans_Vs hγ.succ _ (mem_sdiff.1 ha).1 _ hx, h⟩)
  · obtain ⟨c, hc, h⟩ := exists_defBy_of_up.{u} (V := V) (n := 1)
      (P := fun _ v => v 1 = power (v 0) \ omega) (by prove_up)
    refine ⟨c, SetModel.sq ![Vs γ], hc, sq_mem_FinSeq fun i => by fin_cases i; exact hA,
      fun β _ hZ => ?_⟩
    have := hZ.isZF
    let e := setEmb hZ.1
    have hAM := hZ.1 _ (self_mem_Lv (Vs (succ γ) \ omega) β)
    let s' : setSub (Lv _ β) := ⟨Vs γ, hAM _ hA⟩
    have h1 := h _ hZ ![s'] (power s' \ omega) fun z => Iff.rfl
    rw [show ((power s' \ omega : setSub (Lv (Vs (succ γ) \ omega) β)) : V) =
      Vs (succ γ) \ omega from by
        refine (e.map_sdiff _ _).trans ?_
        rw [e.map_omega]
        refine ext fun z => ?_
        have hV : z ∈ Vs (succ γ) ↔ z ⊆ Vs γ := by rw [Vs_succ hγ, mem_power]
        rw [mem_sdiff, mem_sdiff, e.mem_map]
        refine and_congr_left fun hz => ⟨?_, fun h2 => ?_⟩
        · rintro ⟨w, hw, rfl⟩
          exact hV.2 (e.subset_iff.2 (mem_power.1 hw))
        · exact ⟨⟨z, hAM z (mem_sdiff.2 ⟨h2, hz⟩)⟩, mem_power.2 (e.subset_iff.1 (hV.1 h2)),
            rfl⟩] at h1
    convert h1 using 2
    exact funext fun i => by fin_cases i; rfl

/-- The model `Γ(B, α)` for the order type `α` of the set `D` of ordinals, with the increasing
enumeration `φ` of its indiscernibles by the elements of `D`. -/
def IsFrame (A B D β I φ : V) : Prop := IsEM A B β I ∧ IsFunc φ D I ∧
  (∀ ξ η, ξ ∈ D → η ∈ D → (ξ ∈ η ↔ app φ ξ ∈ app φ η)) ∧ ∀ ι, ι ∈ I → ∃ ξ, ξ ∈ D ∧ app φ ξ = ι

@[defn] protected theorem DP.isFrame {f g h k l m : (Fin n → V) → V} (hf : DT f) (hg : DT g)
    (hh : DT h) (hk : DT k) (hl : DT l) (hm : DT m) :
    DP fun c => IsFrame (f c) (g c) (h c) (k c) (l c) (m c) := by
  unfold Larson2012.IsFrame; prove_def

/-- The order type of the image of a set of ordinals under an increasing function. -/
theorem ot_eq_ot {S T : V} (hS : ∀ a, a ∈ S → IsOrd a) (hT : ∀ a, a ∈ T → IsOrd a)
    (h : IsFunc φ S T) (h1 : ∀ ξ η, ξ ∈ S → η ∈ S → (ξ ∈ η ↔ app φ ξ ∈ app φ η))
    (h2 : ∀ ι, ι ∈ T → ∃ ξ, ξ ∈ S ∧ app φ ξ = ι) : ot S = ot T := by
  refine ot_eq_of_iso hS (isOrd_ot hT) (F := fun ξ => col T (app φ ξ))
    (fun a ha => col_mem_ot (h.app_mem ha)) (fun ξ hξ => ?_) fun a b ha hb hab => ?_
  · obtain ⟨ι, hι, rfl⟩ := mem_ot.1 hξ
    obtain ⟨a, ha, rfl⟩ := h2 ι hι
    exact ⟨a, ha, rfl⟩
  · exact (col_mem_col_iff_ot hT (h.app_mem ha)).2 ((h1 a b ha hb).1 hab)

/-- An increasing function maps initial segments to initial segments of the same order type. -/
theorem ot_inter_eq_ot {S T : V} (hS : ∀ a, a ∈ S → IsOrd a) (hT : ∀ a, a ∈ T → IsOrd a)
    (h : IsFunc φ S T) (h1 : ∀ ξ η, ξ ∈ S → η ∈ S → (ξ ∈ η ↔ app φ ξ ∈ app φ η))
    (h2 : ∀ ι, ι ∈ T → ∃ ξ, ξ ∈ S ∧ app φ ξ = ι) (hξ : ξ ∈ S) :
    ot (S ∩ ξ) = ot (T ∩ app φ ξ) := by
  have hm : ∀ {η}, η ∈ S ∩ ξ → η ∈ S ∧ η ∈ ξ := fun h => mem_inter.1 h
  have hr : ∀ η, η ∈ S ∩ ξ → app (rst φ (S ∩ ξ)) η = app φ η := fun η hη =>
    h.app_rst (fun z hz => (hm hz).1) hη
  refine ot_eq_ot (φ := rst φ (S ∩ ξ)) (fun a ha => hS a (hm ha).1)
    (fun a ha => hT a (mem_inter.1 ha).1) ((h.rst fun z hz => (hm hz).1).isFn.isFunc
      fun η hη => ?_) (fun η ζ hη hζ => ?_) fun ι hι => ?_
  · rw [hr η hη]
    exact mem_inter.2 ⟨h.app_mem (hm hη).1, (h1 η ξ (hm hη).1 hξ).1 (hm hη).2⟩
  · rw [hr η hη, hr ζ hζ]; exact h1 η ζ (hm hη).1 (hm hζ).1
  · obtain ⟨h3, h4⟩ := mem_inter.1 hι
    obtain ⟨η, hη, rfl⟩ := h2 ι h3
    have hη' : η ∈ S ∩ ξ := mem_inter.2 ⟨hη, (h1 η ξ hη hξ).2 h4⟩
    exact ⟨η, hη', hr η hη'⟩

theorem IsEM.exists_isFrame (h : IsEM A B β I) (hD : ∀ a, a ∈ D → IsOrd a) (h1 : ot I = ot D) :
    ∃ φ, IsFrame A B D β I φ := by
  obtain ⟨φ, hφ, h2⟩ := exists_fn_of_unique (R := fun ξ ι => ι ∈ I ∧ col I ι = col D ξ) D
    (fun ξ hξ => by
      obtain ⟨ι, hι, h2⟩ := mem_ot.1 (h1 ▸ col_mem_ot hξ)
      exact ⟨ι, hι, h2.symm⟩)
    fun _ _ a b h1 h2 => col_inj_ot h.isOrd_mem h1.1 h2.1 (h1.2.trans h2.2.symm)
  refine ⟨φ, h, hφ.isFunc fun a ha => (h2 a ha).1, fun ξ η hξ hη => ?_, fun ι hι => ?_⟩
  · rw [← col_mem_col_iff_ot h.isOrd_mem (h2 ξ hξ).1, (h2 ξ hξ).2, (h2 η hη).2,
      col_mem_col_iff_ot hD hξ]
  · obtain ⟨ξ, hξ, h3⟩ := mem_ot.1 (h1 ▸ col_mem_ot hι)
    exact ⟨ξ, hξ, col_inj_ot h.isOrd_mem (h2 ξ hξ).1 hι ((h2 ξ hξ).2.trans h3.symm)⟩

/-- The identity on `A` and the pairs of the indiscernibles with the same index in `D`. -/
noncomputable def baseR (A D φ φ' : V) : V := idR A ∪ repl D fun ξ => opair (app φ ξ) (app φ' ξ)

@[defn] protected theorem DT.baseR {f g h k : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h)
    (hk : DT k) : DT fun c => baseR (f c) (g c) (h c) (k c) := by
  unfold Larson2012.baseR; prove_def

theorem mem_baseR {w : V} : w ∈ baseR A D φ φ' ↔
    (∃ a, a ∈ A ∧ w = opair a a) ∨ ∃ ξ, ξ ∈ D ∧ w = opair (app φ ξ) (app φ' ξ) := by
  rw [baseR, mem_union, idR, mem_repl, mem_repl (by prove_def)]

theorem idR_mem_baseR {a : V} (ha : a ∈ A) : opair a a ∈ baseR A D φ φ' :=
  mem_baseR.2 (.inl ⟨a, ha, rfl⟩)

theorem opair_mem_baseR (hξ : ξ ∈ D) : opair (app φ ξ) (app φ' ξ) ∈ baseR A D φ φ' :=
  mem_baseR.2 (.inr ⟨ξ, hξ, rfl⟩)

namespace IsFrame

theorem app_mem (h : IsFrame A B D β I φ) (hξ : ξ ∈ D) : app φ ξ ∈ I := h.2.1.app_mem hξ

theorem ot_eq (h : IsFrame A B D β I φ) (hD : ∀ a, a ∈ D → IsOrd a) : ot I = ot D :=
  (ot_eq_ot hD h.1.isOrd_mem h.2.1 h.2.2.1 h.2.2.2).symm

/-- The indiscernibles below the indiscernible with the index `ξ` have the indices below `ξ`. -/
theorem ot_inter_eq (h : IsFrame A B D β I φ) (hD : ∀ a, a ∈ D → IsOrd a) (hξ : ξ ∈ D) :
    ot (I ∩ app φ ξ) = ot (D ∩ ξ) :=
  (ot_inter_eq_ot hD h.1.isOrd_mem h.2.1 h.2.2.1 h.2.2.2 hξ).symm

/-- **The elementary correspondence of two frames.** -/
theorem cor (h : IsFrame A B D β I φ) (h' : IsFrame A B D' β' I' φ')
    (hA : ∀ a, a ∈ A → a ∉ (omega : V)) (hE : E ⊆ D) (hE' : E ⊆ D') :
    Cor (Lv A β) (Lv A β') (baseR A E φ φ') := by
  refine h.1.cor h'.1 hA (fun w hw => ?_) fun x x' y y' hx hy => ?_
  · obtain ⟨ξ, hξ, rfl⟩ := (mem_repl (by prove_def)).1 hw
    exact opair_mem_prod.2 ⟨h.app_mem (hE _ hξ), h'.app_mem (hE' _ hξ)⟩
  · obtain ⟨ξ, hξ, h1⟩ := (mem_repl (by prove_def)).1 hx
    obtain ⟨η, hη, h2⟩ := (mem_repl (by prove_def)).1 hy
    obtain ⟨rfl, rfl⟩ := opair_inj.1 h1
    obtain ⟨rfl, rfl⟩ := opair_inj.1 h2
    rw [← h.2.2.1 ξ η (hE _ hξ) (hE _ hη), h'.2.2.1 ξ η (hE' _ hξ) (hE' _ hη)]

/-- If `D ⊆ D'`, then the correspondence of the frames extends to an elementary embedding. -/
theorem total (h : IsFrame A B D β I φ) (h' : IsFrame A B D' β' I' φ')
    (hA : ∀ a, a ∈ A → a ∉ (omega : V)) (hD : D ⊆ D') (hx : x ∈ Lv A β) :
    ∃ x', opair x x' ∈ corCl (Lv A β) (Lv A β') (baseR A D φ φ') := by
  obtain ⟨d, s, hd, hs, h1⟩ := h.1.exists_defBy hA hx
  obtain ⟨q, hq, rfl⟩ := exists_fsq_eq (ρ := baseR A D φ φ') (fun a ha => by
    rcases mem_union.1 ha with ha | ha
    · exact ⟨a, idR_mem_baseR ha⟩
    · obtain ⟨ξ, hξ, rfl⟩ := h.2.2.2 a ha
      exact ⟨_, opair_mem_baseR hξ⟩) hs
  obtain ⟨x', -, h2⟩ := (h.cor h' hA (Subset.refl _) hD).exists_image hd hq h1
  exact ⟨x', h2⟩

theorem baseR_comm {w w' : V} : opair w w' ∈ baseR A D φ φ' ↔ opair w' w ∈ baseR A D φ' φ := by
  have key : ∀ {φ φ' w w' : V}, opair w w' ∈ baseR A D φ φ' → opair w' w ∈ baseR A D φ' φ := by
    intro φ φ' w w' h
    rcases mem_baseR.1 h with ⟨a, ha, h1⟩ | ⟨ξ, hξ, h1⟩
    · obtain ⟨rfl, rfl⟩ := opair_inj.1 h1; exact idR_mem_baseR ha
    · obtain ⟨rfl, rfl⟩ := opair_inj.1 h1; exact opair_mem_baseR hξ
  exact ⟨key, key⟩

/-- **There is at most one frame for `D`**: the correspondence of two frames is total on both sides,
so it is the identity. -/
theorem unique (h : IsFrame A B D β I φ) (h' : IsFrame A B D β' I' φ')
    (hA : ∀ a, a ∈ A → a ∉ (omega : V)) : β = β' ∧ I = I' ∧ φ = φ' := by
  have hc := (h.cor h' hA (Subset.refl _) (Subset.refl _)).corCl
  have hs := (h.cor h' hA (Subset.refl _) (Subset.refl _)).subset_corCl
  have hb : ∀ x', x' ∈ Lv A β' →
      ∃ x, opair x x' ∈ corCl (Lv A β) (Lv A β') (baseR A D φ φ') := fun x' hx' => by
    obtain ⟨x, hx⟩ := h'.total h hA (Subset.refl _) hx'
    exact ⟨x, corCl_swap (h'.cor h hA (Subset.refl _) (Subset.refl _)).1
      (fun _ _ => baseR_comm.1) hx⟩
  have ha : ∀ x, x ∈ Lv A β → ∃ x', opair x x' ∈ corCl (Lv A β) (Lv A β') (baseR A D φ φ') :=
    fun x => h.total h' hA (Subset.refl _)
  have hid := hc.eq_of_total (isTrans_Lv _ _) (isTrans_Lv _ _) ha hb
  have hM := hc.eq_sets_of_total (isTrans_Lv _ _) (isTrans_Lv _ _) ha hb
  have hφ : φ = φ' := h.2.1.ext h'.2.1 fun ξ hξ => hid _ _ (hs _ (opair_mem_baseR hξ))
  subst hφ
  have hlt : ∀ {γ γ' : V}, IsOrd γ' → γ ∈ γ' → Lv A γ ∈ Lv A γ' := fun h1 h2 =>
    Lv_mono (fun z hz => (mem_succ.1 hz).elim (h1.1 _ h2 z) (· ▸ h2)) _
      (Lv_mem_Lv_succ (h1.mem h2))
  refine ⟨?_, ext fun ι => ⟨fun hι => ?_, fun hι => ?_⟩, rfl⟩
  · rcases h.1.isOrd.trichotomy h'.1.isOrd with h1 | h1 | h1
    · exact (mem_irrefl _ (by simpa only [hM] using hlt h'.1.isOrd h1)).elim
    · exact h1
    · exact (mem_irrefl _ (by simpa only [hM] using hlt h.1.isOrd h1)).elim
  · obtain ⟨ξ, hξ, rfl⟩ := h.2.2.2 ι hι
    exact h'.app_mem hξ
  · obtain ⟨ξ, hξ, rfl⟩ := h'.2.2.2 ι hι
    exact h.app_mem hξ

end IsFrame

end Larson2012
