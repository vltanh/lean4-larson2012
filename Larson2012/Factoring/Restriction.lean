module

public import Larson2012.StationaryTower.GenericEmbedding

/-!
# The restriction of a generic filter to a smaller tower

* `Captures X D`: some `d ∈ X ∩ D` satisfies `X ∩ ⋃ d ∈ d`.
* `mem_gen_iff_meets`: the second part of Lemma 5.1. A condition whose elements are the sets that
  capture each predense set in them belongs to `G` if and only if `G` meets each predense set.
* `isGen_restrict_iff`: the trace of `G` on a smaller tower is generic for it if and only if it
  meets each predense set.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

variable {V : Type u} [L.Structure V] {n : ℕ}

/-- The set `X` captures an element of `D`: some `d ∈ X ∩ D` satisfies `X ∩ ⋃ d ∈ d`. -/
def Captures [IsZF V] (X D : V) : Prop := ∃ d, d ∈ X ∧ d ∈ D ∧ X ∩ sUnion d ∈ d

@[defn] protected theorem DP.captures [IsZF V] {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DP fun c => Captures (f c) (g c) := by unfold Larson2012.Captures; prove_def

variable [IsZFC V] {o o' : Option V} {α β δ : V} {h : Suits o α}

/-- The set `im G Z ∩ ⋃ j(d)` is `j[⋃ d]`, for a condition `d ⊆ P(Z)`. -/
theorem im_inter_sUnion_j (G : Generic (towF o α h)) {Z d : V} (hZ : Z ∈ Vs α)
    (hd : sUnion d ⊆ Z) : im G Z ∩ sUnion ((uf G).j d) = im G (sUnion d) := by
  have h1 : sUnion ((uf G).j d) = (uf G).j (sUnion d) :=
    ((up_j_iff (P := fun _ c => c 0 = sUnion (c 1)) (by prove_up) (uf G) ![sUnion d, d]).2 rfl).symm
  refine ext fun z => ?_
  rw [h1, mem_inter, mem_im hZ, mem_im (isTrans_mem_Vs h.lim hd hZ)]
  constructor
  · rintro ⟨⟨x, -, rfl⟩, hx⟩; exact ⟨x, j_mem_j_iff.1 hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩; exact ⟨⟨x, hd x hx, rfl⟩, j_mem_j_iff.2 hx⟩

/-- Let the elements of the condition `a` be the elements `X` of `c ∈ G` that capture an element of
each predense set `D ∈ X` of the tower `Q`, where `⋃ a = ⋃ c = Z`. Then `a ∈ G` if and only if `G`
meets each predense set of `Q` in `Z`. Indeed `a ∈ G` if and only if `j[Z] ∈ j(a)`, and for `d ∈ Z`
the set `j[Z] ∩ ⋃ j(d) = j[⋃ d]` belongs to `j(d)` if and only if `d ∈ G`. -/
theorem mem_gen_iff_meets (G : Generic (towF o α h)) {Q Z a c : V} (ha : a ∈ tow o α)
    (hc : c ∈ G) (haZ : sUnion a = Z) (hcZ : sUnion c = Z)
    (hac : ∀ X, X ∈ a ↔ X ∈ c ∧ ∀ D, D ∈ X → Predense Q D → Captures X D)
    (hZ : ∀ D, D ∈ Z → Predense Q D → ∀ d, d ∈ D → d ∈ tow o α ∧ d ∈ Z ∧ sUnion d ⊆ Z) :
    a ∈ G ↔ ∀ D, D ∈ Z → Predense Q D → ∃ d, d ∈ D ∧ d ∈ G := by
  have hZα : Z ∈ Vs α := hcZ ▸ gen_sUnion_mem_Vs hc
  have h1 := (up_j_iff (P := fun _ c => ∀ X, X ∈ c 0 ↔ X ∈ c 1 ∧ ∀ D, D ∈ X →
    Predense (c 2) D → Captures X D) (by unfold Predense Pr Captures; prove_up)
    (uf G) ![a, c, Q]).2 hac (im G Z)
  have h2 : im G Z ∈ (uf G).j c := hcZ ▸ (lemma1_11_3 G (gen_mem_tow hc)).1 hc
  rw [lemma1_11_3 G ha, haZ]
  refine h1.trans ((and_iff_right h2).trans ⟨fun h3 D hD hQ => ?_, fun h3 D hD hQ => ?_⟩)
  · obtain ⟨d, hd, hdD, h4⟩ := h3 ((uf G).j D) ((mem_im hZα).2 ⟨D, hD, rfl⟩)
      ((up_j_iff (P := fun _ c => Predense (c 0) (c 1)) (by unfold Predense Pr; prove_up)
        (uf G) ![Q, D]).2 hQ)
    obtain ⟨d, -, rfl⟩ := (mem_im hZα).1 hd
    have h5 := j_mem_j_iff.1 hdD
    obtain ⟨h6, -, h7⟩ := hZ D hD hQ d h5
    rw [im_inter_sUnion_j G hZα h7] at h4
    exact ⟨d, h5, (lemma1_11_3 G h6).2 h4⟩
  · obtain ⟨D, hD', rfl⟩ := (mem_im hZα).1 hD
    have h4 := (up_j_iff (P := fun _ c => Predense (c 0) (c 1)) (by unfold Predense Pr; prove_up)
        (uf G) ![Q, D]).1 hQ
    obtain ⟨d, hd, hdG⟩ := h3 D hD' h4
    obtain ⟨h6, h7, h8⟩ := hZ D hD' h4 d hd
    refine ⟨(uf G).j d, (mem_im hZα).2 ⟨d, h7, rfl⟩, j_mem_j_iff.2 hd, ?_⟩
    rw [im_inter_sUnion_j G hZα h8]
    exact (lemma1_11_3 G h6).1 hdG

/-- The conditions `a` and `b` of a tower have the lower bound `meet a b` in this tower, if they are
compatible in the full tower. -/
theorem meet_mem_tow (h' : Suits o' δ) {a b : V} (ha : a ∈ tow o' δ) (hb : b ∈ tow o' δ)
    (hs : Stat (meet a b)) (hU : sUnion (meet a b) = sUnion a ∪ sUnion b) :
    meet a b ∈ tow o' δ := by
  have h1 : meet a b ⊆ subs o' (sUnion a ∪ sUnion b) := fun A hA => by
    rw [meet, mem_sep, mem_power] at hA
    obtain ⟨h1, h2, h3⟩ := hA
    have h4 := (mem_tow.1 ha).2.2 _ h2
    have h5 := (mem_tow.1 hb).2.2 _ h3
    cases o' with
    | none => exact mem_power.2 h1
    | some κ =>
      obtain ⟨h6, h7, -⟩ := h'.size κ rfl
      obtain ⟨-, h8, h9⟩ := mem_pkEq.1 h4
      refine mem_pkEq.2 ⟨h1, (leC_of_subset fun z hz => ?_).trans
        (union_leC_ord h6.1 h7 h8 (mem_pkEq.1 h5).2.1),
        h9.trans (leC_of_subset fun z hz => (mem_inter.1 hz).1)⟩
      rcases mem_union.1 (h1 z hz) with h10 | h10
      · exact mem_union.2 (.inl (mem_inter.2 ⟨hz, h10⟩))
      · exact mem_union.2 (.inr (mem_inter.2 ⟨hz, h10⟩))
  exact mem_tow.2 ⟨isTrans_mem_Vs h'.lim (Subset.trans h1 (subs_subset o' _)) (power_mem_Vs h'.lim
    (union_mem_Vs h'.lim (sUnion_mem_Vs_of_mem_tow h'.lim ha) (sUnion_mem_Vs_of_mem_tow h'.lim hb))),
    hs, hU ▸ h1⟩

/-- The trace of the generic filter `G` on a smaller tower `Q` is a generic filter on `Q` if and only
if `G` meets each predense set of `Q`. -/
theorem isGen_restrict_iff (G : Generic (towF o α h)) (h' : Suits o' δ)
    (hsub : tow o' δ ⊆ tow o α) :
    IsGen (tow o' δ) (towerRel (tow o' δ)) {d | d ∈ G ∧ d ∈ tow o' δ} ↔
      ∀ D, Predense (tow o' δ) D → ∃ d, d ∈ D ∧ d ∈ G := by
  constructor
  · intro hH D hD
    obtain ⟨p, hp, hpG, -⟩ := hH.meets (sep (tow o' δ) fun p => ∃ b, b ∈ D ∧ Pr p b) fun p hp => by
      obtain ⟨b, hb, d, hd, h1, h2⟩ := hD.2 p hp
      exact ⟨d, (mem_sep).2 ⟨hd, b, hb, h2⟩, le_towerRel.2 ⟨hd, hp, h1⟩⟩
    obtain ⟨-, b, hb, h1⟩ := (mem_sep (by prove_def)).1 hp
    exact ⟨b, hb, gen_up hpG (hsub b (hD.1 b hb)) h1⟩
  · intro hH
    refine ⟨fun p hp => hp.2, fun p q hp hpq => ?_, fun a b ha hb => ?_, fun D hD => ?_⟩
    · obtain ⟨-, h1, h2⟩ := le_towerRel.1 hpq
      exact ⟨gen_up hp.1 (hsub q h1) h2, h1⟩
    · obtain ⟨c, hc, hca, hcb⟩ := gen_dir ha.1 hb.1
      obtain ⟨h1, h2, h3, h4⟩ := definition1_5_glb (gen_stat ha.1) (gen_stat hb.1)
        ⟨c, gen_stat hc, hca, hcb⟩
      have h5 : sUnion (meet a b) = sUnion a ∪ sUnion b := Subset.antisymm (fun z hz => by
        obtain ⟨A, hA, hz⟩ := mem_sUnion.1 hz
        rw [meet, mem_sep, mem_power] at hA
        exact hA.1 z hz) fun z hz => (mem_union.1 hz).elim (h2.1 z) (h3.1 z)
      have h6 := meet_mem_tow h' ha.2 hb.2 h1 h5
      exact ⟨_, ⟨gen_up hc (hsub _ h6) (h4 c (gen_stat hc) hca hcb), h6⟩,
        le_towerRel.2 ⟨h6, ha.2, h2⟩, le_towerRel.2 ⟨h6, hb.2, h3⟩⟩
    · obtain ⟨d, hd, hdG⟩ := hH (sep D fun d => d ∈ tow o' δ)
        ⟨fun d hd => ((mem_sep).1 hd).2, fun a ha => by
          obtain ⟨d, hd, h1⟩ := hD a ha
          obtain ⟨h2, -, h3⟩ := le_towerRel.1 h1
          exact ⟨d, (mem_sep).2 ⟨hd, h2⟩, d, h2, h3, .refl d⟩⟩
      obtain ⟨h1, h2⟩ := (mem_sep).1 hd
      exact ⟨d, h1, hdG, h2⟩

/-- The elements of `subs o Z` that are elementary submodels of `(Z, ∈)` form a set of `G`. -/
theorem elemSet_mem (G : Generic (towF o α h)) (hG : MeetsSize G) {Z : V} (hZ : Z ∈ Vs α)
    (hF : Fits o Z) : OnLevel G Z (sep (subs o Z) fun X => IsElemSub X Z) := by
  obtain ⟨h1, h2⟩ := onLevel_subs hG hZ hF
  obtain ⟨f, hf, h3⟩ := remark1_2_mem hF.1
  obtain ⟨h4, h5⟩ := gen_club h1 (h2.symm ▸ Subset.refl _) hf
  have h6 := gen_mono h4 (b := sep (subs o Z) fun X => IsElemSub X Z) (fun X hX => by
    obtain ⟨h6, h7⟩ := (mem_sep).1 hX
    have h8 := mem_power.1 (subs_subset o Z X h6)
    rw [inter_eq_left_of h8] at h7
    exact (mem_sep).2 ⟨h6, h3 X h8 h7⟩) (by
      rw [h5, h2]; exact fun X hX => ((mem_sep).1 hX).1)
  rwa [h5, h2] at h6

/-- **Lemma 5.1**, second part, for a tower `Q` that is contained in the tower of `G`. Let `c ∈ G` be
a set of subsets of `V_{δ+1}`, and let `a` be the set of the elements of `c` that capture an element
of each predense set of `Q` in them. If `a` is a condition, then `a ∈ G` if and only if the trace of
`G` on `Q` is generic for `Q`. -/
theorem mem_gen_iff_isGen (G : Generic (towF o α h)) (h' : Suits o' δ)
    (hsub : tow o' δ ⊆ tow o α) {a c : V} (ha : a ∈ tow o α) (hc : c ∈ G)
    (haZ : sUnion a = Vs (succ δ)) (hcZ : sUnion c = Vs (succ δ))
    (hac : ∀ X, X ∈ a ↔ X ∈ c ∧ ∀ D, D ∈ X → Predense (tow o' δ) D → Captures X D) :
    a ∈ G ↔ IsGen (tow o' δ) (towerRel (tow o' δ)) {d | d ∈ G ∧ d ∈ tow o' δ} := by
  have h1 : IsOrd δ := h'.lim.1
  have h2 : Vs δ ⊆ Vs (succ δ) := Vs_mono h1 h1.succ fun z hz => mem_succ.2 (.inl hz)
  have h3 : ∀ D, Predense (tow o' δ) D → D ⊆ Vs δ := fun D hD d hd =>
    (mem_tow.1 (hD.1 d hd)).1
  rw [isGen_restrict_iff G h' hsub, mem_gen_iff_meets G ha hc haZ hcZ hac fun D _ hD d hd =>
    ⟨hsub d (hD.1 d hd), h2 d (h3 D hD d hd), Subset.trans
      ((isTrans_Vs h1) _ (sUnion_mem_Vs_of_mem_tow h'.lim (hD.1 d hd))) h2⟩]
  exact ⟨fun h4 D hD => h4 D (by rw [Vs_succ h1]; exact mem_power.2 (h3 D hD)) hD,
    fun h4 D _ hD => h4 D hD⟩

end Larson2012
