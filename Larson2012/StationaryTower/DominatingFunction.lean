module

public import Larson2012.Basic.SetTheory.ConstructibleFragment
public import Larson2012.StationaryTower.CriticalPointLemmas

/-!
# A function that dominates the order types of countable sets, under `V = L`

For a countable ordinal `γ`, `enumLevel γ` is the least `β` such that `L_β` has a set that
enumerates `γ` by natural numbers. If `V = L`, then it is countable (`enumLevel_spec`). For every
ordinal `S` and every `β ⊆ S`, almost all countable subsets `A` of `S` satisfy
`ot(A ∩ β) < enumLevel (A ∩ ω₁)` (`exists_ot_mem_enumLevel`): `A = B ∩ S` for a countable
elementary submodel `B` of a level `V_Θ`, the collapse of `B` is a transitive set `a` that satisfies the fragment `lSent` of `V = L`, and
`A ∩ ω₁` is the ordinal `ω₁` of `a`, so that no element of `a` enumerates it.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012.Crit

universe u

section ZF

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

/-- The relation `i` enumerates `γ` by elements of `w`: each `ξ ∈ γ` is related to some `n ∈ w`, and
each `n ∈ w` to at most one `ξ ∈ γ`. -/
def Enum (i γ w : V) : Prop :=
  (∀ ξ, ξ ∈ γ → ∃ n, n ∈ w ∧ opair ξ n ∈ i) ∧
    ∀ n, n ∈ w → ∀ ξ, ξ ∈ γ → ∀ ξ', ξ' ∈ γ → opair ξ n ∈ i → opair ξ' n ∈ i → ξ = ξ'

theorem D0.enum : D0.{u} fun _ (c : Fin 3 → _) => Enum (c 0) (c 1) (c 2) := by
  unfold Enum; prove_d0

/-- The least ordinal `β` such that some element of `L_β` enumerates `γ` by natural numbers. -/
noncomputable def enumLevel (γ : V) : V := lst fun β => ∃ i, i ∈ Lv ∅ β ∧ Enum i γ omega

@[defn] protected theorem DT.enumLevel {f : (Fin n → V) → V} (hf : DT f) :
    DT fun c => enumLevel (f c) := by
  unfold Crit.enumLevel Enum; prove_def

end ZF

variable {V : Type u} [L.Structure V] [IsZFC V] {ω₁ γ : V}

theorem Enum.leC {i w : V} (h : Enum i γ w) : γ ≼ᶜ w := by
  obtain ⟨g, -, hg⟩ := exists_fn (R := fun ξ n => n ∈ w ∧ opair ξ n ∈ i) γ h.1
  exact leC_of (F := app g) (fun ξ hξ => (hg ξ hξ).1) fun ξ ξ' hξ hξ' he =>
    h.2 _ (hg ξ hξ).1 ξ hξ ξ' hξ' (hg ξ hξ).2 (he ▸ (hg ξ' hξ').2)

theorem enum_of_isInj {i w : V} (h : IsInj i γ w) : Enum i γ w :=
  ⟨fun _ hξ => ⟨_, h.1.app_mem hξ, h.1.opair_app_mem hξ⟩, fun _ _ ξ hξ ξ' hξ' h1 h2 =>
    h.2 ξ ξ' hξ hξ' (((h.1.opair_mem_iff hξ).1 h1).symm.trans ((h.1.opair_mem_iff hξ').1 h2))⟩

/-- If `V = L`, then each countable ordinal is enumerated in some `L_β` with `β < ω₁`. -/
theorem exists_enum_mem_Lv (hL : ∀ x : V, InL ∅ x) (h1 : IsOmega1 ω₁) (hγ : γ ∈ ω₁) :
    ∃ β, β ∈ ω₁ ∧ ∃ i, i ∈ Lv ∅ β ∧ Enum i γ omega := by
  obtain ⟨hγO, i₀, hi₀⟩ := (h1.2 γ).1 hγ
  obtain ⟨T, hT, hxT, f, hf, h2⟩ := exists_closedSeq_isLModel hL (upair i₀ (upair γ omega))
  have hi₀T : i₀ ∈ T := hT _ hxT _ (by simp)
  have hpT : upair γ omega ∈ T := hT _ hxT _ (by simp)
  have hγT : γ ∈ T := hT _ hpT _ (by simp)
  have hωT : (omega : V) ∈ T := hT _ hpT _ (by simp)
  have hω := empty_mem_omega (V := V)
  obtain ⟨B, hSB, hBT, hcl, hB⟩ := exists_closedSeq hf
    (A := (γ ∪ omega) ∪ (upair i₀ i₀ ∪ (upair γ γ ∪ upair omega omega))) (fun z hz => by
      simp only [mem_union, mem_upair, or_self] at hz
      rcases hz with (hz | hz) | rfl | rfl | rfl
      · exact hT _ hγT z hz
      · exact hT _ hωT z hz
      · exact hi₀T
      · exact hγT
      · exact hωT) isOrd_omega (Subset.refl _)
    (union_leC_ord isOrd_omega (Subset.refl _)
      (union_leC_ord isOrd_omega (Subset.refl _) ⟨i₀, hi₀⟩ (.refl _))
      (union_leC_ord isOrd_omega (Subset.refl _) (upair_self_leC i₀ hω)
        (union_leC_ord isOrd_omega (Subset.refl _) (upair_self_leC γ hω)
          (upair_self_leC omega hω))))
  obtain ⟨hTV, hM⟩ := h2 B hBT hcl
  have hi₀B : i₀ ∈ B := hSB _ (by simp)
  have hγB : γ ∈ B := hSB _ (by simp)
  have hωB : (omega : V) ∈ B := hSB _ (by simp)
  have h3 := (hTV.d0 hT D0.enum (c := ![i₀, γ, omega]) (fun i => by
    fin_cases i
    · exact hi₀B
    · exact hγB
    · exact hωB)).2 (enum_of_isInj hi₀)
  change Enum (col B i₀) (col B γ) (col B omega) at h3
  rw [col_eq_self hγO.1 (fun z hz => hSB z (by simp [hz])) (Subset.refl γ),
    col_eq_self isOrd_omega.1 (fun z hz => hSB z (by simp [hz])) (Subset.refl _)] at h3
  obtain ⟨ξ, hξ, hξO, h4⟩ := hM.exists_level (mem_clp.2 ⟨i₀, hi₀B, rfl⟩)
  exact ⟨ξ, (h1.2 ξ).2 ⟨hξO, (leC_of_subset (hM.1 ξ hξ)).trans
    ((repl_leC B (F := col B)).trans hB)⟩, _, h4, h3⟩

theorem enumLevel_spec (hL : ∀ x : V, InL ∅ x) (h1 : IsOmega1 ω₁) (hγ : γ ∈ ω₁) :
    enumLevel γ ∈ ω₁ ∧ ∃ i, i ∈ Lv ∅ (enumLevel γ) ∧ Enum i γ omega := by
  obtain ⟨β, hβ, h2⟩ := exists_enum_mem_Lv hL h1 hγ
  have hd : DP fun c : Fin 1 → V => ∃ i, i ∈ Lv ∅ (c 0) ∧ Enum i γ omega := by
    unfold Enum; prove_def
  have hβO := h1.1.mem hβ
  obtain ⟨h3, h4, -⟩ := lst_spec (P := fun β => ∃ i, i ∈ Lv ∅ β ∧ Enum i γ omega) hβO h2 hd
  exact ⟨h3.mem_of_subset_of_mem h1.1 (lst_subset hβO h2 hd) hβ, h4⟩

/-- If `V = L` and `β ⊆ S` are ordinals with `ω₁ ⊆ S`, then `ot(A ∩ β) < enumLevel (A ∩ ω₁)` for all
countable sets `A ⊆ S` that are closed under a suitable function, if `A ∩ ω₁` is an infinite
countable ordinal. -/
theorem exists_ot_mem_enumLevel (hL : ∀ x : V, InL ∅ x) (h1 : IsOmega1 ω₁) {β S : V}
    (hβ : IsOrd β) (hβS : β ⊆ S) (hS : ω₁ ⊆ S) :
    ∃ g, IsFunc g (FinSeq S) S ∧ ∀ A, A ⊆ S → ClosedSeq g A → A ∩ ω₁ ∈ ω₁ → omega ⊆ A →
      ot (β ∩ A) ∈ enumLevel (A ∩ ω₁) := by
  have hωω₁ : (omega : V) ∈ ω₁ := (h1.2 _).2 ⟨isOrd_omega, .refl _⟩
  obtain ⟨T, hT, hxT, f, hf, h2⟩ := exists_closedSeq_isLModel hL (upair S (upair β ω₁))
  have hST : S ∈ T := hT _ hxT _ (by simp)
  have hpT : upair β ω₁ ∈ T := hT _ hxT _ (by simp)
  have hβT : β ∈ T := hT _ hpT _ (by simp)
  have hω₁T : ω₁ ∈ T := hT _ hpT _ (by simp)
  have hωT : (omega : V) ∈ T := hT _ hω₁T _ hωω₁
  obtain ⟨g₁, hg₁, h3⟩ := exists_closedSeq_const hβT
  obtain ⟨g₂, hg₂, h4⟩ := exists_closedSeq_const hω₁T
  obtain ⟨g₃, hg₃, h5⟩ := exists_closedSeq_const hωT
  obtain ⟨k₁, hk₁, h6⟩ := exists_closedSeq_and hf hg₁
  obtain ⟨k₂, hk₂, h7⟩ := exists_closedSeq_and hk₁ hg₂
  obtain ⟨k₃, hk₃, h8⟩ := exists_closedSeq_and hk₂ hg₃
  obtain ⟨g, hg, h9⟩ := exists_closedSeq_lift (nonempty_iff.2 ⟨_, hS _ hωω₁⟩) (hT S hST) hk₃
  refine ⟨g, hg, fun A hA hcl hγ hωA => ?_⟩
  obtain ⟨B, hBT, hBk, hAB, hBS, -⟩ := h9 A hA hcl
  obtain ⟨hBk₂, hBg₃⟩ := h8 B hBT hBk
  obtain ⟨hBk₁, hBg₂⟩ := h7 B hBT hBk₂
  obtain ⟨hBf, hBg₁⟩ := h6 B hBT hBk₁
  obtain ⟨hTV, hM⟩ := h2 B hBT hBf
  -- the collapses of `ω₁`, `β` and `ω`
  have hS' : ∀ {x : V}, x ⊆ S → B ∩ x = A ∩ x := fun {x} hx => ext fun z => by
    rw [mem_inter, mem_inter, ← hBS, mem_inter]
    exact ⟨fun h => ⟨⟨h.1, hx z h.2⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
  have hc1 : col B ω₁ = A ∩ ω₁ := by
    rw [col_eq_ot h1.1, hS' hS, ot_of_isOrd (h1.1.mem hγ)]
  have hc2 : col B β = ot (β ∩ A) := by
    rw [col_eq_ot hβ, hS' hβS]
    exact congrArg _ (ext fun z => by rw [mem_inter, mem_inter, and_comm])
  have hc3 : col B omega = omega :=
    col_eq_self isOrd_omega.1 (Subset.trans hωA hAB) (Subset.refl _)
  obtain ⟨h10, i, hi, h11⟩ := enumLevel_spec hL h1 hγ
  by_contra hcon
  have hoO : IsOrd (ot (β ∩ A)) := isOrd_ot fun a ha => hβ.mem (mem_inter.1 ha).1
  have h12 := (hoO.mem_or_subset (h1.1.mem h10)).resolve_left hcon
  -- the enumeration of `A ∩ ω₁` is in the collapse of `B`
  have h13 : ot (β ∩ A) ∈ clp B := mem_clp.2 ⟨β, h3 B hBg₁, hc2.symm⟩
  obtain ⟨i', hi', rfl⟩ := mem_clp.1 (hM.1 _ (hM.level_mem h13 hoO) i (Lv_mono h12 i hi))
  rw [← hc1, ← hc3] at h11
  have h14 := (hTV.d0 hT D0.enum (c := ![i', ω₁, omega]) (fun i => by
    fin_cases i
    · exact hi'
    · exact h4 B hBg₂
    · exact h5 B hBg₃)).1 (by
      change Enum (col B i') (col B ω₁) (col B omega); rw [hc3]; rw [hc3] at h11; exact h11)
  exact mem_irrefl ω₁ ((h1.2 ω₁).2 ⟨h1.1, h14.leC⟩)

end Larson2012.Crit
