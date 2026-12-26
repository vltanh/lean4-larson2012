module

public import Larson2012.Wellfoundedness.CapturingEmbeddings
public import Larson2012.Basic.SetTheory.ElementarySubmodels
public import Larson2012.CompletelyJonsson.StationaryLifts

/-!
# Chains of elementary submodels that capture elements of many sets

The proof of Lemma 3.8 extends an elementary submodel `X` of `V_θ` successively, such that for each
`ζ ∈ X ∩ γ` an element of `D_ζ ⊆ V_λ` is captured, and such that all sets of the chain end-extend
`X` below `V_λ`.

* `IsElemSub.bigU_chain`: the union of a chain of elementary submodels is an elementary submodel.
* `captureChain`: the chain, for a given choice of the extensions.
* `exists_captures_all`: the union of the chain captures an element of `D_ζ` for each `ζ ∈ X ∩ γ`,
  if the sizes of the sets are bounded by a regular cardinal `ρ > γ`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

variable {V : Type u} [L.Structure V] {n : ℕ}

section ZF

variable [IsZF V] {X Y Z M l : V}

theorem EndExtends.trans (h : EndExtends Z Y) (h' : EndExtends Y X) : EndExtends Z X :=
  ⟨Subset.trans h'.1 h.1, ext fun z => ⟨fun hz => mem_inter.2 ⟨h.1 z (h'.1 z hz),
    (mem_Vs (isOrd_rk _)).2 (rk_mem hz)⟩, fun hz => by
      obtain ⟨h1, h2⟩ := mem_inter.1 hz
      rw [h'.2]
      refine mem_inter.2 ⟨?_, h2⟩
      rw [h.2]
      exact mem_inter.2 ⟨h1, Vs_mono (isOrd_rk _) (isOrd_rk _) (rk_mono h'.1) z h2⟩⟩⟩

theorem EndExtends.refl (X : V) : EndExtends X X :=
  ⟨Subset.refl _, ext fun _ => ⟨fun hz => mem_inter.2 ⟨hz, (mem_Vs (isOrd_rk _)).2 (rk_mem hz)⟩,
    fun hz => (mem_inter.1 hz).1⟩⟩

theorem endExtends_iff : EndExtends Y X ↔ X ⊆ Y ∧ ∀ z, z ∈ Y → rk z ∈ rk X → z ∈ X := by
  refine and_congr_right fun h => ⟨fun h1 z hz hr => ?_, fun h1 => ext fun z => ⟨fun hz =>
    mem_inter.2 ⟨h z hz, (mem_Vs (isOrd_rk _)).2 (rk_mem hz)⟩, fun hz =>
      h1 z (mem_inter.1 hz).1 ((mem_Vs (isOrd_rk _)).1 (mem_inter.1 hz).2)⟩⟩
  rw [h1]
  exact mem_inter.2 ⟨hz, (mem_Vs (isOrd_rk _)).2 hr⟩

/-- If `Y` end-extends `X` below `V_l` and `d ∈ X ∩ V_l`, then `X` and `Y` have the same trace on
`⋃ d`. -/
theorem inter_sUnion_eq_of_endExtends {d : V} (hl : IsOrd l)
    (h : EndExtends (Y ∩ Vs l) (X ∩ Vs l)) (hXY : X ⊆ Y) (hd : d ∈ X) (hdl : d ∈ Vs l) :
    Y ∩ sUnion d = X ∩ sUnion d := by
  refine ext fun z => ⟨fun hz => ?_, fun hz =>
    mem_inter.2 ⟨hXY z (mem_inter.1 hz).1, (mem_inter.1 hz).2⟩⟩
  obtain ⟨h1, h2⟩ := mem_inter.1 hz
  obtain ⟨v, hv, hzv⟩ := mem_sUnion.1 h2
  have hzl := isTrans_Vs hl _ (isTrans_Vs hl _ hdl v hv) z hzv
  refine mem_inter.2 ⟨(mem_inter.1 ((endExtends_iff.1 h).2 z (mem_inter.2 ⟨h1, hzl⟩) ?_)).1, h2⟩
  exact (isOrd_rk _).trans ((isOrd_rk _).trans (rk_mem hzv) (rk_mem hv))
    (rk_mem (mem_inter.2 ⟨hd, hdl⟩))

/-- The same for the elements of an element of `X ∩ V_l`. -/
theorem inter_eq_of_endExtends {d : V} (hl : IsOrd l)
    (h : EndExtends (Y ∩ Vs l) (X ∩ Vs l)) (hXY : X ⊆ Y) (hd : d ∈ X) (hdl : d ∈ Vs l) :
    Y ∩ d = X ∩ d := by
  refine ext fun z => ⟨fun hz => ?_, fun hz =>
    mem_inter.2 ⟨hXY z (mem_inter.1 hz).1, (mem_inter.1 hz).2⟩⟩
  obtain ⟨h1, h2⟩ := mem_inter.1 hz
  exact mem_inter.2 ⟨(mem_inter.1 ((endExtends_iff.1 h).2 z
    (mem_inter.2 ⟨h1, isTrans_Vs hl _ hdl z h2⟩)
    ((isOrd_rk _).trans (rk_mem h2) (rk_mem (mem_inter.2 ⟨hd, hdl⟩))))).1, h2⟩

/-- A finite sequence of elements of the union of a family that is directed by inclusion is a finite
sequence of elements of a member of the family. -/
theorem exists_mem_FinSeq_of_directed {I s : V} {F : V → V} (hF : DT fun c : Fin 1 → V => F (c 0))
    (h0 : I ≠ ∅) (hd : ∀ i, i ∈ I → ∀ j, j ∈ I → F i ⊆ F j ∨ F j ⊆ F i)
    (hs : s ∈ FinSeq (bigU I F)) : ∃ i, i ∈ I ∧ s ∈ FinSeq (F i) := by
  have hF' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => F (f c) := fun hf =>
    hF.subst (t := fun _ => _) fun _ => hf
  obtain ⟨k, hk, hs⟩ := mem_FinSeq.1 hs
  have key : ∀ m, m ∈ (omega : V) → m ⊆ k → ∃ i, i ∈ I ∧ ∀ a, a ∈ m → app s a ∈ F i :=
      fun m hm => by
    refine omega_induction (P := fun m => m ⊆ k → ∃ i, i ∈ I ∧ ∀ a, a ∈ m → app s a ∈ F i)
      (by prove_def) (fun _ => ?_) (fun m _ ih h => ?_) hm
    · obtain ⟨i, hi⟩ := nonempty_iff.1 h0
      exact ⟨i, hi, fun a ha => (notMem_empty a ha).elim⟩
    · obtain ⟨i, hi, h1⟩ := ih fun a ha => h a (mem_succ.2 (.inl ha))
      obtain ⟨j, hj, h2⟩ := (mem_bigU hF).1 (hs.app_mem (h m (mem_succ.2 (.inr rfl))))
      rcases hd i hi j hj with h3 | h3
      · refine ⟨j, hj, fun a ha => ?_⟩
        rcases mem_succ.1 ha with ha | rfl
        · exact h3 _ (h1 a ha)
        · exact h2
      · refine ⟨i, hi, fun a ha => ?_⟩
        rcases mem_succ.1 ha with ha | rfl
        · exact h1 a ha
        · exact h3 _ h2
  obtain ⟨i, hi, h1⟩ := key k hk (Subset.refl k)
  exact ⟨i, hi, mem_FinSeq.2 ⟨k, hk, hs.isFn.isFunc h1⟩⟩

/-- **The union of a chain of elementary submodels** of `M` is an elementary submodel of `M`. -/
theorem IsElemSub.bigU_chain {I : V} {F : V → V} (hF : DT fun c : Fin 1 → V => F (c 0))
    (h0 : I ≠ ∅) (hd : ∀ i, i ∈ I → ∀ j, j ∈ I → F i ⊆ F j ∨ F j ⊆ F i)
    (h : ∀ i, i ∈ I → IsElemSub (F i) M) : IsElemSub (bigU I F) M := by
  obtain ⟨i₀, hi₀⟩ := nonempty_iff.1 h0
  refine isElemSub_of_exists (fun z hz => ?_) ?_ fun c hc s hs x hx hsx => ?_
  · obtain ⟨i, hi, hz⟩ := (mem_bigU hF).1 hz
    exact (h i hi).1 z hz
  · obtain ⟨z, hz⟩ := nonempty_iff.1 (h i₀ hi₀).2.1
    exact nonempty_iff.2 ⟨z, (mem_bigU hF).2 ⟨i₀, hi₀, hz⟩⟩
  · obtain ⟨i, hi, hs⟩ := exists_mem_FinSeq_of_directed hF h0 hd hs
    obtain ⟨y, hy, h1⟩ := (h i hi).exists_snoc hc hs hx hsx
    exact ⟨y, (mem_bigU hF).2 ⟨i, hi, hy⟩, h1⟩

/-- The set of the `Z` in `P(V_l)` or `[V_l]^χ` with `Z ∩ ⋃ a ∈ a` that capture an element of `D_ζ`
for each `ζ ∈ Z ∩ γ`. In the proof of Lemma 3.8 it is the set `c`. -/
noncomputable def captureSet (o : Option V) (l γ a D : V) : V :=
  sep (subs o (Vs l)) fun Z => Z ∩ sUnion a ∈ a ∧
    ∀ ζ, ζ ∈ Z → ζ ∈ γ → ∃ d, d ∈ app D ζ ∧ d ∈ Z ∧ Z ∩ sUnion d ∈ d

theorem mem_captureSet {o : Option V} {l γ a D Z : V} : Z ∈ captureSet o l γ a D ↔
    Z ∈ subs o (Vs l) ∧ Z ∩ sUnion a ∈ a ∧
      ∀ ζ, ζ ∈ Z → ζ ∈ γ → ∃ d, d ∈ app D ζ ∧ d ∈ Z ∧ Z ∩ sUnion d ∈ d := by
  rw [captureSet, mem_sep (by prove_def)]

/-- The chain of the sets `X_ξ`, where `X_0 = X`, the set `X_{ζ+1}` is `g(ζ, X_ζ)`, and `X_ξ` is the
union of the earlier sets for a limit ordinal `ξ`. It is defined at once as the union of `X` and the
sets `g(ζ, X_ζ)` for `ζ < ξ`. -/
noncomputable def captureChain (g X ξ : V) : V :=
  recV (fun ξ G => X ∪ bigU ξ fun ζ => app g (opair ζ (app G ζ))) ξ

@[defn] protected theorem DT.captureChain {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g)
    (hh : DT h) : DT fun c => captureChain (f c) (g c) (h c) := by
  unfold Larson2012.captureChain; prove_def

theorem mem_captureChain {g X ξ z : V} : z ∈ captureChain g X ξ ↔
    z ∈ X ∨ ∃ ζ, ζ ∈ ξ ∧ z ∈ app g (opair ζ (captureChain g X ζ)) := by
  have h : captureChain g X ξ = X ∪ bigU ξ fun ζ => app g (opair ζ (captureChain g X ζ)) := by
    refine (recV_eq (H := fun ξ G => X ∪ bigU ξ fun ζ => app g (opair ζ (app G ζ))) ξ).trans
      (congrArg _ (bigU_congr fun ζ hζ => ?_))
    rw [app_lam hζ (by prove_def)]; rfl
  rw [h, mem_union, mem_bigU (by prove_def)]

/-- The sets that occur in the chain: the elementary submodels of `V_θ` of size less than `ρ` that
contain `X₀` and end-extend it below `V_l`. -/
def IsStage (θ l ρ X₀ X : V) : Prop :=
  IsElemSub X (Vs θ) ∧ X₀ ⊆ X ∧ SizeLt X ρ ∧ EndExtends (X ∩ Vs l) (X₀ ∩ Vs l)

@[defn] protected theorem DP.isStage {f g h k m : (Fin n → V) → V} (hf : DT f) (hg : DT g)
    (hh : DT h) (hk : DT k) (hm : DT m) :
    DP fun c => IsStage (f c) (g c) (h c) (k c) (m c) := by unfold IsStage; prove_def

end ZF

section ZFC

variable [IsZFC V]

/-- **The downward Löwenheim-Skolem theorem.** A subset `S` of an elementary submodel `X` of `M`
that injects into an infinite ordinal `τ` is contained in an elementary submodel `Y ⊆ X` of `M` that
injects into `τ`. -/
theorem IsElemSub.exists_leC {X M S τ : V} (hX : IsElemSub X M) (hS : S ⊆ X) (hτ : IsOrd τ)
    (hω : omega ⊆ τ) (h : S ≼ᶜ τ) : ∃ Y, IsElemSub Y M ∧ S ⊆ Y ∧ Y ⊆ X ∧ Y ≼ᶜ τ := by
  obtain ⟨f, hf, h1⟩ := remark1_2_mem hX.2.1
  obtain ⟨Y, h2, h3, h4, h5⟩ := exists_closedSeq hf hS hτ hω h
  exact ⟨Y, (h1 Y h3 h4).trans hX, h2, h3, h5⟩

/-- **The chain in the proof of Lemma 3.8.** Let `X₀` be an elementary submodel of `V_θ` of size
less than the regular cardinal `ρ`, and let `γ < ρ`. Suppose that for each `ζ ∈ X₀ ∩ γ`, each stage
`X` can be extended to capture an element of `D_ζ ⊆ V_l`, by a set of size less than `ρ`. Then some
stage captures an element of `D_ζ` for all `ζ ∈ X₀ ∩ γ`. -/
theorem exists_captures_all {θ l ρ γ X₀ D : V} (hl : IsOrd l) (hρ : SmallCard ρ) (hγ : γ ∈ ρ)
    (hX₀ : IsElemSub X₀ (Vs θ)) (hs : SizeLt X₀ ρ) (hD : ∀ ζ, ζ ∈ γ → app D ζ ⊆ Vs l)
    (hstep : ∀ ζ, ζ ∈ X₀ → ζ ∈ γ → ∀ X, IsStage θ l ρ X₀ X →
      ∃ Y, CapturesBy l (Vs θ) (app D ζ) X Y ∧ SizeLt Y ρ) :
    ∃ Y, IsStage θ l ρ X₀ Y ∧
      ∀ ζ, ζ ∈ X₀ → ζ ∈ γ → ∃ d, d ∈ app D ζ ∧ d ∈ Y ∧ Y ∩ sUnion d ∈ d := by
  have hγO := hρ.isOrd.mem hγ
  -- the choice of the extensions
  obtain ⟨g, -, hg⟩ := exists_fn (R := fun p Y => IsStage θ l ρ X₀ (psnd p) →
    IsStage θ l ρ X₀ Y ∧ psnd p ⊆ Y ∧ EndExtends (Y ∩ Vs l) (psnd p ∩ Vs l) ∧
      (pfst p ∈ X₀ → ∃ d, d ∈ app D (pfst p) ∧ d ∈ Y ∧ Y ∩ sUnion d ∈ d))
    (prod γ (power (Vs θ))) fun p hp => by
      obtain ⟨ζ, X, hζ, -, rfl⟩ := mem_prod.1 hp
      simp only [pfst_opair, psnd_opair]
      by_cases h1 : IsStage θ l ρ X₀ X
      · by_cases h2 : ζ ∈ X₀
        · obtain ⟨Y, ⟨h3, h4, h5, h6⟩, h7⟩ := hstep ζ h2 hζ X h1
          exact ⟨Y, fun _ => ⟨⟨h3, Subset.trans h1.2.1 h4, h7, h5.trans h1.2.2.2⟩, h4, h5,
            fun _ => h6⟩⟩
        · exact ⟨X, fun _ => ⟨h1, Subset.refl X, .refl _, fun h => (h2 h).elim⟩⟩
      · exact ⟨X, fun h => (h1 h).elim⟩
  let C := captureChain g X₀
  let S : V → V := fun ζ => app g (opair ζ (C ζ))
  have hSd : DT fun c : Fin 1 → V => S (c 0) := by prove_def
  have hC : ∀ {ξ z}, z ∈ C ξ ↔ z ∈ X₀ ∨ ∃ ζ, ζ ∈ ξ ∧ z ∈ S ζ := mem_captureChain
  have hS : ∀ ζ, ζ ∈ γ → IsStage θ l ρ X₀ (C ζ) →
      IsStage θ l ρ X₀ (S ζ) ∧ C ζ ⊆ S ζ ∧ EndExtends (S ζ ∩ Vs l) (C ζ ∩ Vs l) ∧
      (ζ ∈ X₀ → ∃ d, d ∈ app D ζ ∧ d ∈ S ζ ∧ S ζ ∩ sUnion d ∈ d) := fun ζ hζ h => by
    have h1 := hg (opair ζ (C ζ)) (opair_mem_prod.2 ⟨hζ, mem_power.2 h.1.1⟩)
    simp only [pfst_opair, psnd_opair] at h1
    exact h1 h
  have hSC : ∀ {ζ ξ}, ζ ∈ ξ → S ζ ⊆ C ξ := fun h _ hz => hC.2 (.inr ⟨_, h, hz⟩)
  -- the stages of the chain
  have key : ∀ ξ, IsOrd ξ → ξ ⊆ γ → IsStage θ l ρ X₀ (C ξ) ∧
      ∀ η, η ∈ ξ → EndExtends (C ξ ∩ Vs l) (S η ∩ Vs l) := fun ξ hξ => by
    refine IsOrd.induction (P := fun ξ => ξ ⊆ γ → IsStage θ l ρ X₀ (C ξ) ∧
      ∀ η, η ∈ ξ → EndExtends (C ξ ∩ Vs l) (S η ∩ Vs l)) (fun ξ hξ ih hξγ => ?_) hξ
      (by prove_def)
    have h1 : ∀ ζ, ζ ∈ ξ → IsStage θ l ρ X₀ (C ζ) ∧
        ∀ η, η ∈ ζ → EndExtends (C ζ ∩ Vs l) (S η ∩ Vs l) :=
      fun ζ hζ => ih ζ hζ (Subset.trans (hξ.1 ζ hζ) hξγ)
    have h2 := fun ζ hζ => hS ζ (hξγ ζ hζ) (h1 ζ hζ).1
    -- the sets `S ζ` form a chain of end-extensions
    have h3 : ∀ η ζ, η ∈ ζ → ζ ∈ ξ → S η ⊆ S ζ ∧ EndExtends (S ζ ∩ Vs l) (S η ∩ Vs l) :=
      fun η ζ hη hζ => ⟨Subset.trans (hSC hη) (h2 ζ hζ).2.1,
        (h2 ζ hζ).2.2.1.trans ((h1 ζ hζ).2 η hη)⟩
    have h4 : ∀ η, η ∈ ξ → EndExtends (C ξ ∩ Vs l) (S η ∩ Vs l) := fun η hη => by
      refine endExtends_iff.2 ⟨fun z hz => mem_inter.2 ⟨hSC hη z (mem_inter.1 hz).1,
        (mem_inter.1 hz).2⟩, fun z hz hr => ?_⟩
      obtain ⟨hz, hzl⟩ := mem_inter.1 hz
      rcases hC.1 hz with hz | ⟨ζ, hζ, hz⟩
      · exact mem_inter.2 ⟨(h2 η hη).1.2.1 z hz, hzl⟩
      · rcases (hξ.mem hζ).trichotomy (hξ.mem hη) with h5 | rfl | h5
        · exact mem_inter.2 ⟨(h3 ζ η h5 hη).1 z hz, hzl⟩
        · exact mem_inter.2 ⟨hz, hzl⟩
        · exact (endExtends_iff.1 (h3 η ζ h5 hζ).2).2 z (mem_inter.2 ⟨hz, hzl⟩) hr
    have h5 : X₀ ⊆ C ξ := fun z hz => hC.2 (.inl hz)
    by_cases h0 : ξ = ∅
    · have h6 : C ξ = X₀ := ext fun z => hC.trans ⟨fun h => h.resolve_right fun ⟨ζ, hζ, _⟩ =>
        notMem_empty ζ (h0 ▸ hζ), .inl⟩
      exact ⟨⟨h6 ▸ hX₀, h5, h6 ▸ hs, h6 ▸ .refl _⟩, h4⟩
    · obtain ⟨η₀, hη₀⟩ := nonempty_iff.1 h0
      have h6 : C ξ = bigU ξ S := ext fun z => by
        rw [hC, mem_bigU hSd]
        exact ⟨fun h => h.elim (fun h => ⟨η₀, hη₀, (h2 η₀ hη₀).1.2.1 z h⟩) id, .inr⟩
      refine ⟨⟨?_, h5, ?_, (h4 η₀ hη₀).trans (h2 η₀ hη₀).1.2.2.2⟩, h4⟩
      · rw [h6]
        refine IsElemSub.bigU_chain hSd h0 (fun i hi j hj => ?_) fun i hi => (h2 i hi).1.1
        rcases (hξ.mem hi).trichotomy (hξ.mem hj) with h7 | rfl | h7
        · exact .inl (h3 i j h7 hj).1
        · exact .inl (Subset.refl _)
        · exact .inr (h3 j i h7 hi).1
      · rw [h6]
        exact hρ.bigU ⟨ξ, ((hξ.subset_iff hγO).1 hξγ).elim (hρ.isOrd.trans · hγ) (· ▸ hγ), .refl _⟩
          hSd fun i hi => (h2 i hi).1.2.2.1
  obtain ⟨h1, h2⟩ := key γ hγO (Subset.refl γ)
  refine ⟨C γ, h1, fun ζ hζ hζγ => ?_⟩
  have h3 := (key ζ (hγO.mem hζγ) (hγO.1 ζ hζγ)).1
  obtain ⟨d, hd, hdS, hSd'⟩ := (hS ζ hζγ h3).2.2.2 hζ
  refine ⟨d, hd, hSC hζγ d hdS, ?_⟩
  rwa [inter_sUnion_eq_of_endExtends hl (h2 ζ hζγ) (hSC hζγ) hdS (hD ζ hζγ d hd)]

theorem IsBethFixed.isLim {l : V} (hl : IsBethFixed l) : IsLim l :=
  hl.1.isLim (hl.1.1.1 _ hl.2.1)

/-- For a `ℶ`-fixed point `l`, the elements of `V_l` have size less than `l`. -/
theorem IsBethFixed.sizeLt_of_mem_Vs {l x : V} (hl : IsBethFixed l) (hx : x ∈ Vs l) :
    SizeLt x l := by
  refine hl.1.sizeLt_iff.2 fun h => not_power_leC l ((power_leC h).trans
    ((leC_of_subset (isTrans_Vs hl.isLim.1 _ (power_mem_Vs hl.isLim hx))).trans hl.2.2))

section Submodel

variable {θ X : V} (hθ : IsLim θ) (hω : omega ∈ θ) (hX : IsElemSub X (Vs θ))
include hθ hω hX

/-- The trace on `T` of an elementary submodel `X` of `V_θ` is closed under the functions in `X` on
the finite sequences of elements of `T`. -/
theorem IsElemSub.closedSeq_inter {f T : V} (hf : IsFunc f (FinSeq T) T) (hfX : f ∈ X) :
    ClosedSeq f (X ∩ T) := fun s hs => by
  have h1 := hX.finSeq_mem hθ hω (FinSeq_subset (fun z hz => (mem_inter.1 hz).1) s hs)
  exact mem_inter.2 ⟨hX.app_mem_of_defF hθ (F := fun s => app f s) (by prove_in) h1,
    hf.app_mem (FinSeq_subset (fun z hz => (mem_inter.1 hz).2) s hs)⟩

omit hω in
/-- **The singular case of Lemma 3.8.** Let `l` be a singular `ℶ`-fixed point, and let `X` be an
elementary submodel of `V_θ` that contains a cofinal function `π : η → l` with `η < l`. Then the
sets `Y ∩ V_l`, for the elementary submodels `Y ⊇ X` of `V_θ` that end-extend `X` below `V_l`, have
a common bound of their sizes, if `X` has size less than `l`: if `π` is cofinal on `X ∩ η`, then
`Y ∩ V_l = X ∩ V_l`, and otherwise the values of `π` on `Y ∩ η = X ∩ η` have a bound `β`, and
`Y ∩ V_l ⊆ V_β`. -/
theorem IsElemSub.exists_bound_of_singular {l η π : V} (hl : IsBethFixed l) (hs : SizeLt X l)
    (hπ : IsFunc π η l) (hc : ∀ β, β ∈ l → ∃ ξ, ξ ∈ η ∧ β ⊆ app π ξ) (hηl : η ∈ l) (hπX : π ∈ X)
    (hηX : η ∈ X) : ∃ τ, τ ∈ l ∧ ∀ Y, IsElemSub Y (Vs θ) → X ⊆ Y →
      EndExtends (Y ∩ Vs l) (X ∩ Vs l) → Y ∩ Vs l ≼ᶜ τ := by
  have hlO := hl.isLim.1
  by_cases h : ∀ β, β ∈ l → ∃ ξ, ξ ∈ X ∧ ξ ∈ η ∧ β ⊆ app π ξ
  · obtain ⟨τ, hτ, h1⟩ := hs
    refine ⟨τ, hτ, fun Y _ hXY hY => (leC_of_subset fun z hz => ?_).trans h1⟩
    refine (mem_inter.1 ((endExtends_iff.1 hY).2 z hz ?_)).1
    have hrz := (mem_Vs hlO).1 (mem_inter.1 hz).2
    obtain ⟨ξ, hξX, hξη, h2⟩ := h _ (hl.isLim.2.2 _ hrz)
    have h3 : app π ξ ∈ X := hX.app_mem_of_defF hθ (F := fun ξ => app π ξ) (by prove_in) hξX
    have h4 := rk_mem (mem_inter.2 ⟨h3, ord_mem_Vs hl.isLim (hπ.app_mem hξη)⟩)
    rw [rk_ord (hlO.mem (hπ.app_mem hξη))] at h4
    exact (isOrd_rk _).trans (h2 _ (mem_succ.2 (.inr rfl))) h4
  · push Not at h
    obtain ⟨β, hβ, h1⟩ := h
    have hβO := hlO.mem hβ
    obtain ⟨τ, hτ, h2⟩ := hl.sizeLt_of_mem_Vs (Vs_mem_Vs hl.isLim hβ)
    refine ⟨τ, hτ, fun Y hYe hXY hY => (leC_of_subset fun z hz => ?_).trans h2⟩
    obtain ⟨hzY, hzl⟩ := mem_inter.1 hz
    have hrY : rk z ∈ Y := hYe.app_mem_of_defF hθ (F := fun z => rk z) (by prove_in) hzY
    have hrl := (mem_Vs hlO).1 hzl
    have hπY := hXY _ hπX
    have hηY := hXY _ hηX
    obtain ⟨ξ, hξ, h3⟩ := hc _ (hl.isLim.2.2 _ hrl)
    obtain ⟨ξ', hξ', h4, h5⟩ := hYe.exists_mem (P := fun ξ => ξ ∈ η ∧ succ (rk z) ⊆ app π ξ)
      (by prove_in) ⟨ξ, isTrans_Vs hθ.1 _ (hX.1 _ hηX) ξ hξ, hξ, h3⟩
    have h6 : ξ' ∈ X ∩ η := by
      rw [← inter_eq_of_endExtends hlO hY hXY hηX (ord_mem_Vs hl.isLim hηl)]
      exact mem_inter.2 ⟨hξ', h4⟩
    have h7 := h1 ξ' (mem_inter.1 h6).1 h4
    refine (mem_Vs hβO).2 ?_
    have h8 := hlO.mem (hπ.app_mem h4)
    exact ((h8.mem_or_subset hβO).resolve_right h7 |> fun h9 =>
      hβO.trans (h5 _ (mem_succ.2 (.inr rfl))) h9)

end Submodel

theorem SmallCard.exists_leC {ρ S : V} (hρ : SmallCard ρ) (h : SizeLt S ρ) :
    ∃ τ, τ ∈ ρ ∧ IsOrd τ ∧ omega ⊆ τ ∧ S ≼ᶜ τ := by
  obtain ⟨τ, hτ, h1⟩ := h
  refine ⟨τ ∪ omega, hρ.isOrd.union_mem hτ hρ.2.1, (hρ.isOrd.mem hτ).union isOrd_omega,
    fun z hz => mem_union.2 (.inr hz), h1.trans (leC_of_subset fun z hz => mem_union.2 (.inl hz))⟩

theorem FullTrace.mono {o : Option V} {X Y : V} (h : FullTrace o X) (hXY : X ⊆ Y) :
    FullTrace o Y := by
  cases o with
  | none => trivial
  | some γ => exact h.trans (leC_of_subset fun z hz =>
      mem_inter.2 ⟨hXY z (mem_inter.1 hz).1, (mem_inter.1 hz).2⟩)

/-- A semi-proper set `E` has a function whose closed sets belong to `sp(E)`, if they have the size
and the trace that Definition 3.1 asks for. -/
theorem IsSemiProperFor.exists_fun {o : Option V} {l E : V} (h : IsSemiProperFor o l E) :
    ∃ f, IsFunc f (FinSeq (Vs (succ l))) (Vs (succ l)) ∧ ∀ Z, Z ∈ subs o (Vs (succ l)) →
      SizeLt Z l → FullTrace o Z → ClosedSeq f Z → Z ∈ sp l E := by
  cases o with
  | none =>
    obtain ⟨c, ⟨f, hf, h1⟩, h2⟩ := h
    exact ⟨f, hf, fun Z hZ hs _ hcl => h2 Z ((h1 Z).2 ⟨mem_Pk.2 ⟨mem_power.1 hZ, hs⟩, hcl⟩)⟩
  | some γ =>
    obtain ⟨c, ⟨f, hf, h1⟩, h2⟩ := h
    exact ⟨f, hf, fun Z hZ _ hZγ hcl => h2 Z ((h1 Z).2 ⟨hZ, hcl⟩) hZγ⟩

/-- **The step in the proof of Lemma 3.8**, by Lemma 3.5: a stage `X` that contains a function for
the semi-proper set `E` can be extended to capture an element `d` of `E`. The Löwenheim-Skolem
theorem gives an extension whose size is bounded by those of `X` and of the trace on `⋃ d`. -/
theorem exists_capturesBy_sizeLt {o : Option V} {l θ E f X ρ : V} (hl : IsBethFixed l)
    (hθ : IsReg θ) (hlθ : l ∈ θ) (hE : E ⊆ tow none l) (hX : IsElemSub X (Vs θ)) (hlX : l ∈ X)
    (hEX : E ∈ X) (hf : IsFunc f (FinSeq (Vs (succ l))) (Vs (succ l))) (hfX : f ∈ X)
    (hsp : ∀ Z, Z ∈ subs o (Vs (succ l)) → SizeLt Z l → FullTrace o Z → ClosedSeq f Z →
      Z ∈ sp l E) (hXo : X ∩ Vs (succ l) ∈ subs o (Vs (succ l)))
    (hXl : SizeLt X l) (hXt : FullTrace o (X ∩ Vs (succ l))) (hρ : SmallCard ρ) (hXρ : SizeLt X ρ)
    (h : ∀ Y d, CapturesBy l (Vs θ) E X Y → d ∈ E → Y ∩ sUnion d ∈ d → SizeLt (Y ∩ sUnion d) ρ) :
    ∃ Y, CapturesBy l (Vs θ) E X Y ∧ SizeLt Y ρ := by
  have hωθ : omega ∈ θ := hθ.1.1.trans hl.2.1 hlθ
  have h1 := hsp _ hXo (SizeLt.mono (leC_of_subset fun z hz => (mem_inter.1 hz).1) hXl) hXt
    (hX.closedSeq_inter hθ.1 hωθ hf hfX)
  obtain ⟨-, -, -, W, hW⟩ := mem_sp.1 h1
  have h2 := lemma3_5_values hl hE hθ.1 hlθ hX hlX hEX hW
  have h3 := h2
  obtain ⟨h4, h5, h6, d, hd, hdY, h7⟩ := h3
  let Y := valuesAt l X W
  obtain ⟨τ, hτ, hτO, hωτ, h8⟩ := SmallCard.exists_leC hρ (hρ.union hXρ
    (hρ.union (hρ.singleton d) (h Y d h2 hd h7)))
  have h9 : X ∪ (upair d d ∪ Y ∩ sUnion d) ⊆ Y := fun z hz => by
    rcases mem_union.1 hz with hz | hz
    · exact h5 z hz
    · rcases mem_union.1 hz with hz | hz
      · rw [mem_upair, or_self] at hz; exact hz ▸ hdY
      · exact (mem_inter.1 hz).1
  obtain ⟨Y', h10, h11, h12, h13⟩ := h4.exists_leC h9 hτO hωτ h8
  have h14 : X ⊆ Y' := fun z hz => h11 z (mem_union.2 (.inl hz))
  refine ⟨Y', ⟨h10, h14, endExtends_iff.2 ⟨fun z hz => mem_inter.2 ⟨h14 z (mem_inter.1 hz).1,
    (mem_inter.1 hz).2⟩, fun z hz hr => (endExtends_iff.1 h6).2 z (mem_inter.2
      ⟨h12 z (mem_inter.1 hz).1, (mem_inter.1 hz).2⟩) hr⟩, d, hd,
    h11 d (mem_union.2 (.inr (mem_union.2 (.inl (by simp))))), ?_⟩, ⟨τ, hτ, h13⟩⟩
  rwa [show Y' ∩ sUnion d = Y ∩ sUnion d from ext fun z => ⟨fun hz => mem_inter.2
    ⟨h12 z (mem_inter.1 hz).1, (mem_inter.1 hz).2⟩, fun hz => mem_inter.2
      ⟨h11 z (mem_union.2 (.inr (mem_union.2 (.inr hz)))), (mem_inter.1 hz).2⟩⟩]

/-- Every parameter `p ∈ V_θ` belongs to an elementary submodel `X` of `V_θ` with `X ∩ ⋃ a ∈ a`, for
a stationary set `a`. The set `X` injects into every infinite ordinal into which the elements of `a`
inject. -/
theorem Stat.exists_isElemSub {a θ p τ : V} (ha : Stat a) (haθ : sUnion a ⊆ Vs θ) (hp : p ∈ Vs θ)
    (hτ : IsOrd τ) (hω : omega ⊆ τ) (h : ∀ A, A ∈ a → A ≼ᶜ τ) :
    ∃ X, IsElemSub X (Vs θ) ∧ p ∈ X ∧ X ∩ sUnion a ∈ a ∧ X ≼ᶜ τ := by
  obtain ⟨g, hg, h1⟩ := remark1_2_mem (nonempty_iff.2 ⟨p, hp⟩)
  obtain ⟨f, hf, h2⟩ := exists_closedSeq_and hg
    (show IsFunc (lam (FinSeq (Vs θ)) fun _ => p) (FinSeq (Vs θ)) (Vs θ) from
      (isFn_lam _).isFunc fun s hs => by rw [app_lam hs]; exact hp)
  obtain ⟨B, hB, hBa, hBcl⟩ := exists_closed_trace ha haθ hf
  obtain ⟨h3, h4⟩ := h2 B hB hBcl
  have hpB := app_empty_mem h4
  rw [app_lam (empty_mem_FinSeq _)] at hpB
  obtain ⟨X, h5, h6, h7, h8⟩ := (h1 B hB h3).exists_leC (S := upair p p ∪ B ∩ sUnion a)
    (fun z hz => by
      rcases mem_union.1 hz with hz | hz
      · rw [mem_upair, or_self] at hz; exact hz ▸ hpB
      · exact (mem_inter.1 hz).1) hτ hω (union_leC_ord hτ hω (leC_of (F := fun _ => ∅) (y := τ)
        (fun _ _ => hω _ empty_mem_omega) fun a b ha hb _ => by
          rw [mem_upair, or_self] at ha hb; rw [ha, hb]) (h _ hBa))
  refine ⟨X, h5, h6 p (mem_union.2 (.inl (by simp))), ?_, h8⟩
  rwa [show X ∩ sUnion a = B ∩ sUnion a from ext fun z => ⟨fun hz => mem_inter.2
    ⟨h7 z (mem_inter.1 hz).1, (mem_inter.1 hz).2⟩, fun hz => mem_inter.2
      ⟨h6 z (mem_union.2 (.inr hz)), (mem_inter.1 hz).2⟩⟩]

theorem IsElemSub.of_opair_mem {θ X x y : V} (hθ : IsLim θ) (hX : IsElemSub X (Vs θ))
    (h : opair x y ∈ X) : x ∈ X ∧ y ∈ X := by
  have h1 := hX.app_mem_of_defF hθ (F := fun z => pfst z) (by prove_in) h
  have h2 := hX.app_mem_of_defF hθ (F := fun z => psnd z) (by prove_in) h
  rw [pfst_opair] at h1
  rw [psnd_opair] at h2
  exact ⟨h1, h2⟩

/-- The sizes of the stages in the proof of Lemma 3.8 are bounded by a regular cardinal `ρ`. For the
size-`χ` tower it is `χ⁺`. For the full tower it is `λ`, if `λ` is regular; if `λ` is singular, then
the sizes of the traces on `V_λ` of the end-extensions of `X` have a common bound. -/
theorem exists_stage_bound {o : Option V} {l θ γ D X η π : V} (hl : IsBethFixed l)
    (hθ : IsLim θ) (ho : ∀ χ, o = some χ → IsCard χ ∧ omega ⊆ χ ∧ χ ∈ l ∧ γ ≼ᶜ χ ∧ X ≼ᶜ χ)
    (hγ : γ ∈ l) (hD : ∀ ζ, ζ ∈ γ → app D ζ ⊆ tow o l) (hX : IsElemSub X (Vs θ))
    (hs : SizeLt X l) (hπ : IsFunc π η l) (hc : ∀ β, β ∈ l → ∃ ξ, ξ ∈ η ∧ β ⊆ app π ξ)
    (hη : IsReg l ∨ η ∈ l) (hπX : π ∈ X) (hηX : η ∈ X) :
    ∃ ρ, SmallCard ρ ∧ γ ∈ ρ ∧ SizeLt X ρ ∧ (∀ Z, SizeLt Z ρ → SizeLt Z l) ∧
      (∀ χ, o = some χ → ∀ Z, SizeLt Z ρ → Z ≼ᶜ χ) ∧
      ∀ ζ, ζ ∈ γ → ∀ Y, IsElemSub Y (Vs θ) → X ⊆ Y → EndExtends (Y ∩ Vs l) (X ∩ Vs l) →
        ∀ d, d ∈ app D ζ → Y ∩ sUnion d ∈ d → SizeLt (Y ∩ sUnion d) ρ := by
  have hlO := hl.isLim.1
  have hγO := hlO.mem hγ
  cases o with
  | some χ =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := ho χ rfl
    refine ⟨csucc χ, smallCard_csucc (leC_of_subset h2), mem_csucc.2 ⟨hγO, h4⟩,
      sizeLt_csucc_iff.2 h5, fun Z hZ => ⟨χ, h3, sizeLt_csucc_iff.1 hZ⟩, fun χ' h Z hZ => ?_,
      fun ζ hζ Y _ _ _ d hd hY => sizeLt_csucc_iff.2 ?_⟩
    · exact Option.some.inj h ▸ sizeLt_csucc_iff.1 hZ
    · exact ((mem_tow_some.1 (hD ζ hζ d hd)).2.2 _ hY).1
  | none =>
    have hdl : ∀ ζ, ζ ∈ γ → ∀ d, d ∈ app D ζ → sUnion d ⊆ Vs l ∧ SizeLt (sUnion d) l :=
      fun ζ hζ d hd => by
        have h1 := sUnion_mem_Vs hl.isLim (mem_tow_none.1 (hD ζ hζ d hd)).1
        exact ⟨isTrans_Vs hlO _ h1, hl.sizeLt_of_mem_Vs h1⟩
    by_cases hr : IsReg l
    · exact ⟨l, hr.smallCard hl.2.1, hγ, hs, fun _ h => h, (fun _ h => by cases h),
        fun ζ hζ Y _ _ _ d hd _ => .mono (leC_of_subset fun z hz => (mem_inter.1 hz).2)
          (hdl ζ hζ d hd).2⟩
    · obtain ⟨τ, hτ, h1⟩ := hX.exists_bound_of_singular hθ hl hs hπ hc (hη.resolve_left hr) hπX hηX
      obtain ⟨σ, hσ, h2⟩ := hs
      let κ := (τ ∪ σ) ∪ (γ ∪ omega)
      have hκ : κ ∈ l := hlO.union_mem (hlO.union_mem hτ hσ) (hlO.union_mem hγ hl.2.1)
      have hωκ : omega ⊆ κ := fun z hz => mem_union.2 (.inr (mem_union.2 (.inr hz)))
      refine ⟨csucc κ, smallCard_csucc (leC_of_subset hωκ), mem_csucc.2 ⟨hγO, leC_of_subset
        fun z hz => mem_union.2 (.inr (mem_union.2 (.inl hz)))⟩, sizeLt_csucc_iff.2 (h2.trans
          (leC_of_subset fun z hz => mem_union.2 (.inl (mem_union.2 (.inr hz))))),
        fun Z hZ => ⟨κ, hκ, sizeLt_csucc_iff.1 hZ⟩, (fun _ h => by cases h),
        fun ζ hζ Y hY hXY hYl d hd _ => sizeLt_csucc_iff.2 ?_⟩
      exact (leC_of_subset fun z hz => mem_inter.2 ⟨(mem_inter.1 hz).1,
        (hdl ζ hζ d hd).1 z (mem_inter.1 hz).2⟩).trans ((h1 Y hY hXY hYl).trans
          (leC_of_subset fun z hz => mem_union.2 (.inl (mem_union.2 (.inl hz)))))

/-- A size for the first elementary submodel in the proof of Lemma 3.8. -/
theorem exists_bound_of_mem_tow {o : Option V} {l a : V} (hl : IsBethFixed l)
    (ho : ∀ χ, o = some χ → omega ⊆ χ ∧ χ ∈ l) (ha : a ∈ tow o l) :
    ∃ τ, τ ∈ l ∧ omega ⊆ τ ∧ (∀ A, A ∈ a → A ≼ᶜ τ) ∧ ∀ χ, o = some χ → τ = χ := by
  cases o with
  | some χ => exact ⟨χ, (ho χ rfl).2, (ho χ rfl).1, fun A hA => ((mem_tow_some.1 ha).2.2 A hA).1,
      fun _ h => Option.some.inj h⟩
  | none =>
    obtain ⟨σ, hσ, h1⟩ := hl.sizeLt_of_mem_Vs (sUnion_mem_Vs hl.isLim (mem_tow_none.1 ha).1)
    refine ⟨σ ∪ omega, hl.isLim.1.union_mem hσ hl.2.1, fun z hz => mem_union.2 (.inr hz),
      fun A hA => ?_, fun _ h => by cases h⟩
    exact (leC_of_subset fun z hz => mem_sUnion.2 ⟨A, hA, hz⟩).trans (h1.trans
      (leC_of_subset fun z hz => mem_union.2 (.inl hz)))

/-- A set with the trace on `⋃ a` of an element of `a ≤ [χ]^χ` has `χ` elements in `χ`. -/
theorem fullTrace_of_pr {o : Option V} {a X : V} (ho : ∀ χ, o = some χ → Pr a (pkEq χ χ))
    (hX : X ∩ sUnion a ∈ a) : FullTrace o X := by
  cases o with
  | none => trivial
  | some χ =>
    have h1 := ((ho χ rfl).2 _ hX)
    rw [sUnion_pkEq_self] at h1
    exact (mem_pkEq.1 h1).2.2.trans (leC_of_subset fun z hz => mem_inter.2
      ⟨(mem_inter.1 (mem_inter.1 hz).1).1, (mem_inter.1 hz).2⟩)

theorem FullTrace.inter {o : Option V} {X T : V} (h : FullTrace o X)
    (hT : ∀ χ, o = some χ → χ ⊆ T) : FullTrace o (X ∩ T) := by
  cases o with
  | none => trivial
  | some χ => exact LeC.trans h (leC_of_subset fun z hz => mem_inter.2 ⟨mem_inter.2
      ⟨(mem_inter.1 hz).1, hT χ rfl z (mem_inter.1 hz).2⟩, (mem_inter.1 hz).2⟩)

/-- A set `X` of the right size belongs to `subs o T` with its trace on `T`. -/
theorem FullTrace.inter_mem_subs {o : Option V} {X T : V} (h : FullTrace o X)
    (hT : ∀ χ, o = some χ → X ≼ᶜ χ ∧ χ ⊆ T) : X ∩ T ∈ subs o T := by
  cases o with
  | none => exact mem_power.2 fun z hz => (mem_inter.1 hz).2
  | some χ =>
    obtain ⟨h1, h2⟩ := hT χ rfl
    exact mem_pkEq.2 ⟨fun z hz => (mem_inter.1 hz).2, (leC_of_subset fun z hz =>
      (mem_inter.1 hz).1).trans h1, LeC.trans h (leC_of_subset fun z hz => mem_inter.2
        ⟨(mem_inter.1 hz).1, h2 z (mem_inter.1 hz).2⟩)⟩

/-- **The stationary set in the proof of Lemma 3.8.** Let `l` be a `ℶ`-fixed point and `γ < l`, let
`D_ζ` (`ζ < γ`) be semi-proper sets of conditions in `V_l`, and let `a ∈ V_l` be a condition. The
set of the `Z ⊆ V_l` with `Z ∩ ⋃ a ∈ a` that capture an element of `D_ζ` for each `ζ ∈ Z ∩ γ` is
stationary. For the size-`χ` tower, `γ` has size at most `χ`, and `a` is a condition below `[χ]^χ`.
-/
theorem stat_captureSet {o : Option V} {l γ a D : V} (hl : IsBethFixed l) (hγ : γ ∈ l)
    (ho : ∀ χ, o = some χ → IsCard χ ∧ omega ⊆ χ ∧ χ ∈ l ∧ γ ≼ᶜ χ ∧ Pr a (pkEq χ χ))
    (ha : a ∈ tow o l) (hD : ∀ ζ, ζ ∈ γ → app D ζ ⊆ tow o l)
    (hs : ∀ ζ, ζ ∈ γ → IsSemiProperFor o l (app D ζ)) :
    Stat (captureSet o l γ a D) ∧ sUnion (captureSet o l γ a D) = Vs l := by
  have hlO := hl.isLim.1
  obtain ⟨hal, hast, has⟩ := mem_tow.1 ha
  have hsub : captureSet o l γ a D ⊆ power (Vs l) := fun Z hZ =>
    subs_subset o _ Z (mem_captureSet.1 hZ).1
  suffices h : ∀ F, IsFunc F (FinSeq (Vs l)) (Vs l) →
      ∃ Z, Z ∈ captureSet o l γ a D ∧ ClosedSeq F Z by
    refine IsStatIn.stat (isStatIn_iff.2 ⟨nonempty_iff.2 ⟨a, hal⟩, hsub, fun F hF => ?_⟩)
    obtain ⟨Z, hZ, h1⟩ := h F hF
    exact ⟨Z, hZ, hsub Z hZ, h1⟩
  intro F hF
  obtain ⟨f, -, hf⟩ := exists_fn (R := fun ζ f => IsFunc f (FinSeq (Vs (succ l))) (Vs (succ l)) ∧
    ∀ Z, Z ∈ subs o (Vs (succ l)) → SizeLt Z l → FullTrace o Z → ClosedSeq f Z →
      Z ∈ sp l (app D ζ)) γ (fun ζ hζ => (hs ζ hζ).exists_fun)
  obtain ⟨η, π, hη, hπ, hc⟩ : ∃ η π, (IsReg l ∨ η ∈ l) ∧ IsFunc π η l ∧
      ∀ β, β ∈ l → ∃ ξ, ξ ∈ η ∧ β ⊆ app π ξ := by
    obtain ⟨π, h1, h2⟩ := exists_cofinal hlO
    refine ⟨cof l, π, ?_, h1, h2⟩
    by_cases h : IsReg l
    · exact .inl h
    · rcases ((isOrd_cof l).subset_iff hlO).1 (cof_subset hlO) with h' | h'
      · exact .inr h'
      · exact (h ((isReg_iff_cof hl.isLim).2 h')).elim
  let p := opair (opair (opair F f) (opair D γ)) (opair (opair l a) (opair η π))
  obtain ⟨θ, hθ, hpθ⟩ := exists_smallCard_mem (hlO.union (isOrd_rk p))
  have hθL : IsLim θ := hθ.1.1
  have hlθ : l ∈ θ := (hlO.mem_of_subset_of_mem hθL.1 (fun z hz => mem_union.2 (.inl hz)) hpθ)
  have hpθ : p ∈ Vs θ := (mem_Vs hθL.1).2
    ((isOrd_rk p).mem_of_subset_of_mem hθL.1 (fun z hz => mem_union.2 (.inr hz)) hpθ)
  have hVl : Vs l ⊆ Vs θ := Vs_mono hlO hθL.1 (hθL.1.1 _ hlθ)
  obtain ⟨τ, hτ, hωτ, hτa, hτχ⟩ := exists_bound_of_mem_tow hl
    (fun χ h => ⟨(ho χ h).2.1, (ho χ h).2.2.1⟩) ha
  have haU : sUnion a ⊆ Vs l := isTrans_Vs hlO _ (sUnion_mem_Vs hl.isLim hal)
  obtain ⟨X, hX, hpX, hXa, hXτ⟩ :=
    hast.exists_isElemSub (Subset.trans haU hVl) hpθ (hlO.mem hτ) hωτ hτa
  obtain ⟨h1, h2⟩ := hX.of_opair_mem hθL hpX
  obtain ⟨h3, h4⟩ := hX.of_opair_mem hθL h1
  obtain ⟨h5, h6⟩ := hX.of_opair_mem hθL h2
  obtain ⟨hFX, hfX⟩ := hX.of_opair_mem hθL h3
  obtain ⟨hDX, hγX⟩ := hX.of_opair_mem hθL h4
  obtain ⟨hlX, haX⟩ := hX.of_opair_mem hθL h5
  obtain ⟨hηX, hπX⟩ := hX.of_opair_mem hθL h6
  obtain ⟨ρ, hρ, hγρ, hXρ, hρl, hρχ, hρd⟩ := exists_stage_bound hl hθL
    (fun χ h => ⟨(ho χ h).1, (ho χ h).2.1, (ho χ h).2.2.1, (ho χ h).2.2.2.1, hτχ χ h ▸ hXτ⟩)
    hγ hD hX ⟨τ, hτ, hXτ⟩ hπ hc hη hπX hηX
  have hXt : FullTrace o X := fullTrace_of_pr (fun χ h => (ho χ h).2.2.2.2) hXa
  have htl : tow o l ⊆ tow none l := fun d hd => mem_tow_none.2
    ⟨(mem_tow.1 hd).1, (mem_tow.1 hd).2.1⟩
  have hχT : ∀ χ, o = some χ → χ ⊆ Vs (succ l) := fun χ h z hz => mem_Vs_succ_of_subset hlO
    (isTrans_Vs hlO _ (ord_mem_Vs hl.isLim (hlO.trans hz (ho χ h).2.2.1)))
  obtain ⟨Y, ⟨hYE, hXY, hYρ, hYX⟩, hYD⟩ := exists_captures_all hlO hρ hγρ hX hXρ
    (fun ζ hζ d hd => (mem_tow.1 (hD ζ hζ d hd)).1) fun ζ hζX hζ W ⟨hWE, hXW, hWρ, hWX⟩ => by
      have hWt := hXt.mono hXW
      have hDW := hXW _ hDX
      have hfW := hXW _ hfX
      have hWs := hWt.inter_mem_subs fun χ h => ⟨hρχ χ h W hWρ, hχT χ h⟩
      refine exists_capturesBy_sizeLt hl hθ.1 hlθ (Subset.trans (hD ζ hζ) htl) hWE (hXW _ hlX)
        (hWE.app_mem_of_defF hθL (F := fun z => app D z) (by prove_in) (hXW _ hζX)) (hf ζ hζ).1
        (hWE.app_mem_of_defF hθL (F := fun z => app f z) (by prove_in) (hXW _ hζX)) (hf ζ hζ).2
        hWs (hρl _ hWρ) ?_ hρ hWρ fun Y d hY hd hYd => ?_
      · exact hWt.inter fun χ h => hχT χ h
      · exact hρd ζ hζ Y hY.1 (Subset.trans hXW hY.2.1) (hY.2.2.1.trans hWX) d hd hYd
  have hdl : ∀ ζ, ζ ∈ γ → ∀ d, d ∈ app D ζ → d ∈ Vs l ∧ (Y ∩ Vs l) ∩ sUnion d = Y ∩ sUnion d :=
    fun ζ hζ d hd => by
      have h1 := (mem_tow.1 (hD ζ hζ d hd)).1
      have h2 := isTrans_Vs hlO _ (sUnion_mem_Vs hl.isLim h1)
      exact ⟨h1, ext fun z => ⟨fun hz => mem_inter.2 ⟨(mem_inter.1 (mem_inter.1 hz).1).1,
        (mem_inter.1 hz).2⟩, fun hz => mem_inter.2 ⟨mem_inter.2 ⟨(mem_inter.1 hz).1,
          h2 z (mem_inter.1 hz).2⟩, (mem_inter.1 hz).2⟩⟩⟩
  refine ⟨Y ∩ Vs l, mem_captureSet.2 ⟨(hXt.mono hXY).inter_mem_subs fun χ h =>
    ⟨hρχ χ h Y hYρ, isTrans_Vs hlO _ (ord_mem_Vs hl.isLim (ho χ h).2.2.1)⟩, ?_,
      fun ζ hζY hζ => ?_⟩, ?_⟩
  · have h1 := inter_sUnion_eq_of_endExtends hlO hYX hXY haX hal
    rw [show (Y ∩ Vs l) ∩ sUnion a = X ∩ sUnion a from h1 ▸ ext fun z => ⟨fun hz => mem_inter.2
      ⟨(mem_inter.1 (mem_inter.1 hz).1).1, (mem_inter.1 hz).2⟩, fun hz => mem_inter.2
        ⟨mem_inter.2 ⟨(mem_inter.1 hz).1, haU z (mem_inter.1 hz).2⟩, (mem_inter.1 hz).2⟩⟩]
    exact hXa
  · have h1 := inter_eq_of_endExtends hlO hYX hXY hγX (ord_mem_Vs hl.isLim hγ)
    have h2 : ζ ∈ X ∩ γ := h1 ▸ mem_inter.2 ⟨(mem_inter.1 hζY).1, hζ⟩
    obtain ⟨d, hd, hdY, hdd⟩ := hYD ζ (mem_inter.1 h2).1 hζ
    obtain ⟨h3, h4⟩ := hdl ζ hζ d hd
    exact ⟨d, hd, mem_inter.2 ⟨hdY, h3⟩, h4 ▸ hdd⟩
  · exact hYE.closedSeq_inter hθL hθ.2.1 hF (hXY _ hFX)

end ZFC

end Larson2012
