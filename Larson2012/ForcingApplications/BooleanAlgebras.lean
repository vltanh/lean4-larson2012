module

public import Larson2012.ForcingApplications.DenseEmbeddings

/-!
# Complete Boolean algebras and generic filters

The operations of a complete Boolean algebra `B` are computed with the `V`-generic filters `H` on
the nonzero elements of `B`: `a ≤ b` if and only if every `H` that contains `a` contains `b`
(`IsCBA.le_iff`), and `H` commutes with meets, complements and all least upper bounds of sets of `V`
(`IsCBA.gen_bmeet`, `IsCBA.gen_bcompl`, `IsCBA.gen_lub`).

`roF ℙ` is the complete Boolean algebra of the regular open subsets of the partial order `ℙ`, and
`ℙ` has a dense embedding in it (`isDenseEmb_ro`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] {n : ℕ}

section Definability

variable {f g h k : (Fin n → V) → V}

@[defn] protected theorem DP.comp_ {ℙ : ForcingNotion V} (hf : DT f) (hg : DT g) :
    DP fun c => Comp ℙ (f c) (g c) := by unfold Comp; prove_def

@[defn] protected theorem DP.isLubIn (hf : DT f) (hg : DT g) (hh : DT h) (hk : DT k) :
    DP fun c => IsLubIn (f c) (g c) (h c) (k c) := by unfold IsLubIn; prove_def

@[defn] protected theorem DT.lubOf (hf : DT f) (hg : DT g) (hh : DT h) :
    DT fun c => lubOf (f c) (g c) (h c) := by unfold Larson2012.lubOf; prove_def

@[defn] protected theorem DP.disjIn (hf : DT f) (hg : DT g) (hh : DT h) (hk : DT k) :
    DP fun c => DisjIn (f c) (g c) (h c) (k c) := by unfold DisjIn; prove_def

@[defn] protected theorem DT.bmeet (hf : DT f) (hg : DT g) (hh : DT h) (hk : DT k) :
    DT fun c => bmeet (f c) (g c) (h c) (k c) := by unfold Larson2012.bmeet; prove_def

@[defn] protected theorem DT.bcompl (hf : DT f) (hg : DT g) (hh : DT h) :
    DT fun c => bcompl (f c) (g c) (h c) := by unfold Larson2012.bcompl; prove_def

@[defn] protected theorem DT.cbaP (hf : DT f) (hg : DT g) : DT fun c => cbaP (f c) (g c) := by
  unfold Larson2012.cbaP; prove_def

@[defn] protected theorem DT.cbaR (hf : DT f) (hg : DT g) : DT fun c => cbaR (f c) (g c) := by
  unfold Larson2012.cbaR; prove_def

end Definability

namespace IsCBA

variable {B R S a b c x : V} (hB : IsCBA B R)

include hB

theorem lub_spec (hS : S ⊆ B) : IsLubIn B R S (lubOf B R S) := by
  obtain ⟨s, hs⟩ := hB.sup S hS
  have h : lubOf B R S = s := SetModel.ext fun z => by
    rw [lubOf, mem_sUnion]
    refine ⟨fun ⟨t, ht, hz⟩ => ?_, fun hz => ⟨s, (mem_sep).2 ⟨hs.1, hs⟩, hz⟩⟩
    obtain ⟨h1, h2⟩ := (mem_sep).1 ht
    rwa [hB.antisymm s t (hs.2.2 t h1 h2.2.1) (h2.2.2 s hs.1 hs.2.1)]
  rwa [h]

theorem lub_mem (hS : S ⊆ B) : lubOf B R S ∈ B := (hB.lub_spec hS).1

theorem bmeet_mem : bmeet B R a b ∈ B := hB.lub_mem fun _ hx => ((mem_sep).1 hx).1

theorem bcompl_mem : bcompl B R b ∈ B := hB.lub_mem fun _ hx => ((mem_sep).1 hx).1

theorem cbaP_up (ha : a ∈ cbaP B R) (hab : Le B R a b) : b ∈ cbaP B R := by
  obtain ⟨c, hc, h⟩ := (mem_cbaP.1 ha).2
  exact mem_cbaP.2 ⟨hab.2.1, c, hc, fun h1 => h (hB.poset.trans hab h1)⟩

omit hB in
theorem exists_of_not_disjIn (h : ¬ DisjIn B R a b) :
    ∃ x, x ∈ cbaP B R ∧ Le B R x a ∧ Le B R x b := by
  unfold DisjIn at h
  push Not at h
  obtain ⟨x, h1, h2, y, hy, h3⟩ := h
  exact ⟨x, mem_cbaP.2 ⟨h1.1, y, hy, h3⟩, h1, h2⟩

omit hB in
theorem not_disjIn (hx : x ∈ cbaP B R) (h1 : Le B R x a) (h2 : Le B R x b) : ¬ DisjIn B R a b :=
  fun h => let ⟨c, hc, h3⟩ := (mem_cbaP.1 hx).2; h3 (h x h1 h2 c hc)

variable {H : Generic (cbaF B R hB)}

theorem gen_mem (ha : a ∈ H) : a ∈ cbaP B R := H.mem_P ha

theorem gen_mem' (ha : a ∈ H) : a ∈ B := (mem_cbaP.1 (H.mem_P ha)).1

theorem gen_up (ha : a ∈ H) (hab : Le B R a b) : b ∈ H :=
  H.up ha (le_cbaR.2 ⟨H.mem_P ha, hB.cbaP_up (H.mem_P ha) hab, hab⟩)

theorem gen_dir (ha : a ∈ H) (hb : b ∈ H) : ∃ c, c ∈ H ∧ Le B R c a ∧ Le B R c b :=
  let ⟨c, hc, h1, h2⟩ := H.dir ha hb; ⟨c, hc, (le_cbaR.1 h1).2.2, (le_cbaR.1 h2).2.2⟩

theorem gen_not_disjIn (ha : a ∈ H) (hb : b ∈ H) : ¬ DisjIn B R a b :=
  let ⟨_, hc, h1, h2⟩ := hB.gen_dir ha hb; IsCBA.not_disjIn (H.mem_P hc) h1 h2

/-- Below a nonzero element that is not disjoint from the least upper bound of `S` there is a
nonzero element below some element of `S`. -/
theorem exists_le_of_lub (hS : S ⊆ B) (ha : a ∈ cbaP B R) (h : Le B R a (lubOf B R S)) :
    ∃ s x, s ∈ S ∧ x ∈ cbaP B R ∧ Le B R x a ∧ Le B R x s := by
  by_contra hcon
  push Not at hcon
  obtain ⟨a', ha', h1⟩ := hB.compl a (mem_cbaP.1 ha).1
  have h2 : Le B R (lubOf B R S) a' := (hB.lub_spec hS).2.2 a' ha' fun s hs =>
    ((h1 s (hS s hs)).1).2 fun x h2 h3 => by
      by_contra h4
      push Not at h4
      obtain ⟨y, hy, h4⟩ := h4
      exact hcon s x hs (mem_cbaP.2 ⟨h2.1, y, hy, h4⟩) h3 h2
  have h3 := hB.poset.refl (mem_cbaP.1 ha).1
  exact IsCBA.not_disjIn ha h3 h3 ((h1 a h3.1).1.1 (hB.poset.trans h h2))

/-- A generic filter contains the least upper bound of a set `S` of `V` if and only if it contains
an element of `S`. -/
theorem gen_lub (hS : S ⊆ B) : lubOf B R S ∈ H ↔ ∃ s, s ∈ S ∧ s ∈ H := by
  refine ⟨fun h => ?_, fun ⟨s, hs, h⟩ => hB.gen_up h ((hB.lub_spec hS).2.1 s hs)⟩
  obtain ⟨x, hx, -, s, hs, h1⟩ := H.meets_below (D := fun x => ∃ s, s ∈ S ∧ Le B R x s)
      (by prove_def) h fun q hq => by
    obtain ⟨h1, -, h2⟩ := le_cbaR.1 hq
    obtain ⟨s, x, hs, hx, h3, h4⟩ := hB.exists_le_of_lub hS h1 h2
    exact ⟨x, le_cbaR.2 ⟨hx, h1, h3⟩, s, hs, h4⟩
  exact ⟨s, hs, hB.gen_up hx h1⟩

theorem gen_bmeet : bmeet B R a b ∈ H ↔ a ∈ H ∧ b ∈ H := by
  rw [bmeet, hB.gen_lub fun x hx => ((mem_sep).1 hx).1]
  refine ⟨fun ⟨x, hx, h⟩ => ?_, fun ⟨h1, h2⟩ => ?_⟩
  · obtain ⟨-, h1, h2⟩ := (mem_sep).1 hx
    exact ⟨hB.gen_up h h1, hB.gen_up h h2⟩
  · obtain ⟨c, hc, h3, h4⟩ := hB.gen_dir h1 h2
    exact ⟨c, (mem_sep).2 ⟨h3.1, h3, h4⟩, hc⟩

theorem gen_bcompl : bcompl B R b ∈ H ↔ b ∉ H := by
  rw [bcompl, hB.gen_lub fun x hx => ((mem_sep).1 hx).1]
  refine ⟨fun ⟨x, hx, h⟩ h1 => hB.gen_not_disjIn h h1 ((mem_sep).1 hx).2, fun h => ?_⟩
  obtain ⟨r, hr, h1⟩ := (mem_or_incomp H b).resolve_left h
  refine ⟨r, (mem_sep).2 ⟨hB.gen_mem' hr, ?_⟩, hr⟩
  by_contra h2
  obtain ⟨x, hx, h3, h4⟩ := IsCBA.exists_of_not_disjIn h2
  exact h1 ⟨x, le_cbaR.2 ⟨hx, H.mem_P hr, h3⟩, le_cbaR.2 ⟨hx, hB.cbaP_up hx h4, h4⟩⟩

variable [Countable V]

/-- `a ≤ b` if and only if every generic filter that contains `a` contains `b`. -/
theorem le_iff (ha : a ∈ B) (hb : b ∈ B) :
    Le B R a b ↔ ∀ H : Generic (cbaF B R hB), a ∈ H → b ∈ H := by
  refine ⟨fun h H ha => hB.gen_up ha h, fun h => ?_⟩
  by_contra h1
  obtain ⟨b', hb', h2⟩ := hB.compl b hb
  obtain ⟨x, hx, h3, h4⟩ := IsCBA.exists_of_not_disjIn (mt (h2 a ha).2.2 h1)
  obtain ⟨H, hH⟩ := exists_generic (cbaF B R hB) hx
  exact hB.gen_not_disjIn (hB.gen_up hH h4) (h H (hB.gen_up hH h3))
    ((h2 b' hb').1.1 (hB.poset.refl hb'))

theorem eq_of_gen (ha : a ∈ B) (hb : b ∈ B)
    (h : ∀ H : Generic (cbaF B R hB), a ∈ H ↔ b ∈ H) : a = b :=
  hB.antisymm a b ((hB.le_iff ha hb).2 fun H => (h H).1) ((hB.le_iff hb ha).2 fun H => (h H).2)

theorem mem_cbaP_iff_gen : b ∈ cbaP B R ↔ ∃ H : Generic (cbaF B R hB), b ∈ H :=
  ⟨fun h => exists_generic (cbaF B R hB) h, fun ⟨H, h⟩ => H.mem_P h⟩

end IsCBA

/-! ### The algebra of the regular open sets -/

section RegularOpen

variable {ℙ : ForcingNotion V} {U W p q x : V}

/-- The set of the **regular open** subsets of `ℙ`: a condition `p` belongs to `U` if and only if
`U` is dense below `p`. -/
noncomputable def roB (ℙ : ForcingNotion V) : V := sep (power ℙ.P) fun U => ∀ p, p ∈ ℙ.P →
  ((∀ q, Le ℙ.P ℙ.R q p → ∃ r, Le ℙ.P ℙ.R r q ∧ r ∈ U) ↔ p ∈ U)

/-- The inclusion of regular open sets. -/
noncomputable def roR (ℙ : ForcingNotion V) : V :=
  sep (prod (roB ℙ) (roB ℙ)) fun w => pfst w ⊆ psnd w

theorem mem_roB : U ∈ roB ℙ ↔ U ⊆ ℙ.P ∧ ∀ p, p ∈ ℙ.P →
    ((∀ q, Le ℙ.P ℙ.R q p → ∃ r, Le ℙ.P ℙ.R r q ∧ r ∈ U) ↔ p ∈ U) := by
  rw [roB, mem_sep, mem_power]

theorem le_roR : Le (roB ℙ) (roR ℙ) U W ↔ U ∈ roB ℙ ∧ W ∈ roB ℙ ∧ U ⊆ W :=
  le_sep_iff (V := V) (Q := fun p q => p ⊆ q) (by prove_def)

theorem mem_of_le_ro (hU : U ∈ roB ℙ) (hp : p ∈ U) (h : Le ℙ.P ℙ.R q p) : q ∈ U := by
  obtain ⟨-, h1⟩ := mem_roB.1 hU
  exact (h1 q h.1).1 fun r hr => (h1 p h.2.1).2 hp r (ℙ.isPoset.trans hr h)

theorem empty_mem_roB : (∅ : V) ∈ roB ℙ :=
  mem_roB.2 ⟨fun x hx => (notMem_empty x hx).elim, fun p hp =>
    ⟨fun h => let ⟨_, _, h1⟩ := h p (ℙ.isPoset.refl hp); (notMem_empty _ h1).elim,
      fun h => (notMem_empty _ h).elim⟩⟩

/-- The regularization of a set of conditions that is closed downwards. -/
theorem reg_mem_roB {D : V → Prop} (hD : DP fun c : Fin 1 → V => D (c 0)) :
    sep ℙ.P (fun p => ∀ q, Le ℙ.P ℙ.R q p → ∃ r, Le ℙ.P ℙ.R r q ∧ D r) ∈ roB ℙ := by
  have hD' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DP fun c => D (f c) :=
    fun hf => DP.comp₁ hD hf
  have h : ∀ p, p ∈ sep ℙ.P (fun p => ∀ q, Le ℙ.P ℙ.R q p → ∃ r, Le ℙ.P ℙ.R r q ∧ D r) ↔
      p ∈ ℙ.P ∧ ∀ q, Le ℙ.P ℙ.R q p → ∃ r, Le ℙ.P ℙ.R r q ∧ D r := fun p => mem_sep (by prove_def)
  refine mem_roB.2 ⟨fun p hp => ((h p).1 hp).1, fun p hp => ⟨fun h1 => (h p).2 ⟨hp, fun q hq => ?_⟩,
    fun h1 q hq => ⟨q, ℙ.isPoset.refl hq.1, (h q).2 ⟨hq.1, fun r hr =>
      ((h p).1 h1).2 r (ℙ.isPoset.trans hr hq)⟩⟩⟩⟩
  obtain ⟨r, hr, h2⟩ := h1 q hq
  obtain ⟨t, ht, h3⟩ := ((h r).1 h2).2 r (ℙ.isPoset.refl hr.1)
  exact ⟨t, ℙ.isPoset.trans ht hr, h3⟩

theorem disjIn_roB (hU : U ∈ roB ℙ) (hW : W ∈ roB ℙ) :
    DisjIn (roB ℙ) (roR ℙ) U W ↔ ∀ p, p ∈ U → p ∉ W := by
  refine ⟨fun h p hp hp' => ?_, fun h X h1 h2 Y hY => le_roR.2 ⟨h1.1, hY, fun p hp =>
    (h p ((le_roR.1 h1).2.2 p hp) ((le_roR.1 h2).2.2 p hp)).elim⟩⟩
  have h1 : U ∩ W ∈ roB ℙ := mem_roB.2 ⟨fun x hx => (mem_roB.1 hU).1 x (mem_inter.1 hx).1,
    fun p hp => ⟨fun h1 => mem_inter.2 ⟨((mem_roB.1 hU).2 p hp).1 fun q hq =>
      let ⟨r, hr, h2⟩ := h1 q hq; ⟨r, hr, (mem_inter.1 h2).1⟩, ((mem_roB.1 hW).2 p hp).1 fun q hq =>
      let ⟨r, hr, h2⟩ := h1 q hq; ⟨r, hr, (mem_inter.1 h2).2⟩⟩, fun h1 q hq =>
      ⟨q, ℙ.isPoset.refl hq.1, mem_inter.2 ⟨mem_of_le_ro hU (mem_inter.1 h1).1 hq,
        mem_of_le_ro hW (mem_inter.1 h1).2 hq⟩⟩⟩⟩
  exact notMem_empty p ((le_roR.1 (h _ (le_roR.2 ⟨h1, hU, fun x hx => (mem_inter.1 hx).1⟩)
    (le_roR.2 ⟨h1, hW, fun x hx => (mem_inter.1 hx).2⟩) ∅ empty_mem_roB)).2.2 p
      (mem_inter.2 ⟨hp, hp'⟩))

/-- The regular open sets form a complete Boolean algebra. -/
theorem isCBA_ro (ℙ : ForcingNotion V) : IsCBA (roB ℙ) (roR ℙ) where
  poset := ⟨⟨∅, empty_mem_roB⟩, fun U hU => le_roR.2 ⟨hU, hU, Subset.refl U⟩, fun U W X h1 h2 =>
    le_roR.2 ⟨h1.1, h2.2.1, Subset.trans (le_roR.1 h1).2.2 (le_roR.1 h2).2.2⟩⟩
  antisymm U W h1 h2 := Subset.antisymm (le_roR.1 h1).2.2 (le_roR.1 h2).2.2
  sup S hS := by
    have h : DP fun c : Fin 1 → V => c 0 ∈ sUnion S := by prove_def
    refine ⟨_, reg_mem_roB h, fun U hU => le_roR.2 ⟨hS U hU, reg_mem_roB h, fun p hp =>
      (mem_sep).2 ⟨(mem_roB.1 (hS U hU)).1 p hp, fun q hq => ⟨q, ℙ.isPoset.refl hq.1,
        mem_sUnion.2 ⟨U, hU, mem_of_le_ro (hS U hU) hp hq⟩⟩⟩⟩, fun W hW h1 =>
      le_roR.2 ⟨reg_mem_roB h, hW, fun p hp => ?_⟩⟩
    obtain ⟨hp, h2⟩ := (mem_sep).1 hp
    refine ((mem_roB.1 hW).2 p hp).1 fun q hq => ?_
    obtain ⟨r, hr, h3⟩ := h2 q hq
    obtain ⟨U, hU, h4⟩ := mem_sUnion.1 h3
    exact ⟨r, hr, (le_roR.1 (h1 U hU)).2.2 r h4⟩
  compl U hU := by
    let U' : V := sep ℙ.P fun p => ∀ q, Le ℙ.P ℙ.R q p → q ∉ U
    have h : ∀ p, p ∈ U' ↔ p ∈ ℙ.P ∧ ∀ q, Le ℙ.P ℙ.R q p → q ∉ U := fun p => mem_sep
    have hU' : U' ∈ roB ℙ := mem_roB.2 ⟨fun p hp => ((h p).1 hp).1, fun p hp =>
      ⟨fun h1 => (h p).2 ⟨hp, fun q hq h2 => ?_⟩, fun h1 q hq => ⟨q, ℙ.isPoset.refl hq.1,
        (h q).2 ⟨hq.1, fun r hr => ((h p).1 h1).2 r (ℙ.isPoset.trans hr hq)⟩⟩⟩⟩
    · refine ⟨U', hU', fun W hW => ⟨?_, ?_⟩⟩
      · rw [disjIn_roB hW hU, le_roR]
        exact ⟨fun h1 p hp hp' => ((h p).1 (h1.2.2 p hp)).2 p
          (ℙ.isPoset.refl ((mem_roB.1 hU).1 p hp')) hp', fun h1 => ⟨hW, hU', fun p hp =>
            (h p).2 ⟨(mem_roB.1 hW).1 p hp, fun q hq => h1 q (mem_of_le_ro hW hp hq)⟩⟩⟩
      · rw [disjIn_roB hW hU', le_roR]
        refine ⟨fun h1 p hp hp' => ((h p).1 hp').2 p (ℙ.isPoset.refl ((h p).1 hp').1) (h1.2.2 p hp),
          fun h1 => ⟨hW, hU, fun p hp => ((mem_roB.1 hU).2 p ((mem_roB.1 hW).1 p hp)).1
            fun q hq => ?_⟩⟩
        by_contra h2
        push Not at h2
        exact h1 q (mem_of_le_ro hW hp hq) ((h q).2 ⟨hq.1, h2⟩)
    · obtain ⟨r, hr, h3⟩ := h1 q hq
      exact ((h r).1 h3).2 r (ℙ.isPoset.refl hr.1) (mem_of_le_ro hU h2 hr)
  nontrivial := by
    obtain ⟨p, hp⟩ := ℙ.isPoset.1
    refine ⟨∅, ℙ.P, empty_mem_roB, mem_roB.2 ⟨Subset.refl _, fun q hq => ⟨fun _ => hq, fun _ r hr =>
      ⟨r, ℙ.isPoset.refl hr.1, hr.1⟩⟩⟩, fun h => notMem_empty p (h ▸ hp)⟩

/-- The nonzero elements of the algebra of the regular open sets of `ℙ`. -/
noncomputable def roF (ℙ : ForcingNotion V) : ForcingNotion V := cbaF (roB ℙ) (roR ℙ) (isCBA_ro ℙ)

theorem mem_cbaP_ro : U ∈ cbaP (roB ℙ) (roR ℙ) ↔ U ∈ roB ℙ ∧ ∃ p, p ∈ U := by
  rw [mem_cbaP]
  refine and_congr_right fun hU => ⟨fun ⟨W, hW, h⟩ => ?_, fun ⟨p, hp⟩ => ⟨∅, empty_mem_roB,
    fun h => notMem_empty p ((le_roR.1 h).2.2 p hp)⟩⟩
  by_contra h1
  push Not at h1
  exact h (le_roR.2 ⟨hU, hW, fun p hp => (h1 p hp).elim⟩)

/-- The regular open set of the conditions `q` that force `p` to be in the generic filter. -/
noncomputable def roCone (ℙ : ForcingNotion V) (p : V) : V :=
  sep ℙ.P fun q => ∀ r, Le ℙ.P ℙ.R r q → ∃ t, Le ℙ.P ℙ.R t r ∧ Le ℙ.P ℙ.R t p

@[defn] protected theorem DT.roCone {f : (Fin n → V) → V} (hf : DT f) :
    DT fun c => roCone ℙ (f c) := by unfold Larson2012.roCone; prove_def

/-- **Every partial order has a dense embedding in a complete Boolean algebra.** -/
theorem isDenseEmb_ro (ℙ : ForcingNotion V) : IsDenseEmb ℙ (roF ℙ) (lam ℙ.P (roCone ℙ)) := by
  have h1 : ∀ p, roCone ℙ p ∈ roB ℙ := fun p =>
    reg_mem_roB (D := fun r => Le ℙ.P ℙ.R r p) (by prove_def)
  have h2 : ∀ {p}, p ∈ ℙ.P → p ∈ roCone ℙ p := fun hp =>
    (mem_sep).2 ⟨hp, fun r hr => ⟨r, ℙ.isPoset.refl hr.1, hr⟩⟩
  have h3 : ∀ {p}, p ∈ ℙ.P → app (lam ℙ.P (roCone ℙ)) p = roCone ℙ p := fun hp => app_lam hp
  have h4 : ∀ {p}, p ∈ ℙ.P → roCone ℙ p ∈ cbaP (roB ℙ) (roR ℙ) := fun hp =>
    mem_cbaP_ro.2 ⟨h1 _, _, h2 hp⟩
  refine ⟨(isFn_lam _).isFunc fun p hp => by rw [h3 hp]; exact h4 hp, fun p q hpq => ?_,
    fun p q hp hq hpq => ?_, fun U hU => ?_⟩
  · rw [h3 hpq.1, h3 hpq.2.1]
    refine le_cbaR.2 ⟨h4 hpq.1, h4 hpq.2.1, le_roR.2 ⟨h1 p, h1 q, fun x hx => ?_⟩⟩
    obtain ⟨hx, h5⟩ := (mem_sep).1 hx
    exact (mem_sep).2 ⟨hx, fun r hr => let ⟨t, h6, h7⟩ := h5 r hr; ⟨t, h6, ℙ.isPoset.trans h7 hpq⟩⟩
  · rw [h3 hp, h3 hq] at hpq
    obtain ⟨X, h5, h6⟩ := hpq
    obtain ⟨hX, -, h7⟩ := le_cbaR.1 h5
    obtain ⟨-, -, h8⟩ := le_cbaR.1 h6
    obtain ⟨x, hx⟩ := (mem_cbaP_ro.1 hX).2
    obtain ⟨hxP, h9⟩ := (mem_sep).1 ((le_roR.1 h7).2.2 x hx)
    obtain ⟨t, h10, h11⟩ := h9 x (ℙ.isPoset.refl hxP)
    obtain ⟨r, h12, h13⟩ := ((mem_sep).1 ((le_roR.1 h8).2.2 x hx)).2 t h10
    exact ⟨r, ℙ.isPoset.trans h12 h11, h13⟩
  · obtain ⟨h5, p, hp⟩ := mem_cbaP_ro.1 hU
    have hpP := (mem_roB.1 h5).1 p hp
    refine ⟨p, hpP, ?_⟩
    rw [h3 hpP]
    refine le_cbaR.2 ⟨h4 hpP, hU, le_roR.2 ⟨h1 p, h5, fun q hq => ?_⟩⟩
    obtain ⟨hq, h6⟩ := (mem_sep).1 hq
    exact ((mem_roB.1 h5).2 q hq).1 fun r hr => let ⟨t, h7, h8⟩ := h6 r hr
      ⟨t, h7, mem_of_le_ro h5 hp h8⟩

end RegularOpen

end Larson2012
