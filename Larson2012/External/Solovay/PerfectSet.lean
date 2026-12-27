module

public import Larson2012.External.Solovay.DenseSets
public import Larson2012.External.Solovay.PerfectTree
public import Larson2012.Basic.Forcing.UniformEvaluation
public import Larson2012.External.Solovay.Decision

/-!
# The perfect set property in the Chang model of a collapse extension

Let `U` look like an extension of `W` by `Col(ω, <κ)`, and let `A` be a set of reals of the Chang
model of `U`, defined there from a parameter of `W`. If all elements of `A` belong to `W`, then `A`
is countable. Otherwise some `x ∈ A` is the value of a name `a` of `W` at a generic filter on a
small forcing notion, and a condition `q` forces that `a` is a real outside `W` that belongs to `A`.
Below `q` every condition has two extensions that force incompatible initial segments of `a`
(`exists_forcesSub_split`). So there is a perfect tree whose branches are the values of `a` at
filters that contain `q` and are generic over `W` (`CollapseLike.hasPSP`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

section Split

variable {V : Type u} [L.Structure V] [IsZFC V] [Countable V] {ℚ : ForcingNotion V}

/-- The condition `p` forces that `u` is contained in the value of the name `a`. -/
def ForcesSub (ℚ : ForcingNotion V) (a p u : V) : Prop :=
  p ∈ ℚ.P ∧ ∀ H : Generic ℚ, p ∈ H → H.chkEmb u ⊆ H.val a

theorem DP.forcesSub (a : V) : DP fun c : Fin 2 → V => ForcesSub ℚ a (c 0) (c 1) := by
  have h : UP fun M : ZModel.{u} => fun d : Fin 2 → M => d 0 ⊆ d 1 := by prove_up
  exact ((UP.forced ℚ h).subst (t := ![fun c => c 0, fun c => chk (c 1), fun _ => a]) fun i => by
    fin_cases i <;> [exact .var 0; exact .chk (.var 1); exact .const a]).congr fun c => by
      refine and_congr_right fun _ => forall_congr' fun H => forall_congr' fun _ => Iff.rfl

omit [Countable V] in
theorem ForcesSub.of_le {a p r u : V} (h : ForcesSub ℚ a p u) (hr : Le ℚ.P ℚ.R r p) :
    ForcesSub ℚ a r u := ⟨hr.1, fun H hH => h.2 H (H.up hH hr)⟩

variable {a q : V}
  (hq : ∀ H : Generic ℚ, q ∈ H → H.val a ∈ Rl H.Ext ∧ ∀ y, y ∈ Rl V → H.val a ≠ H.chkEmb y)

include hq

/-- Below `q` every condition has an extension in a given dense set that decides `a ↾ n`. -/
theorem exists_forcesSub {p n D : V} (hp : Le ℚ.P ℚ.R p q) (hn : n ∈ (omega : V))
    (hD : DenseIn ℚ D) : ∃ r, r ∈ D ∧ Le ℚ.P ℚ.R r p ∧ ∃ v, v ∈ FinSeq (omega : V) ∧ dom v = n ∧
      ForcesSub ℚ a r v := by
  obtain ⟨H, hH⟩ := exists_generic ℚ hp.1
  obtain ⟨hx, -⟩ := hq H (H.up hH hp)
  have hn' : H.chkEmb n ∈ (omega : H.Ext) := by
    rw [← H.chkEmb.map_omega]; exact H.chkEmb.mem_iff.2 hn
  have h1 := (mem_Rl.1 hx).rst_mem_FinSeq hn'
  rw [← H.chkEmb.map_omega, ← H.chkEmb.map_FinSeq] at h1
  obtain ⟨v, hv, hv'⟩ := H.chkEmb.mem_map.1 h1
  have hdv : dom v = n := H.chkEmb.eq_iff.1 (by
    rw [H.chkEmb.map_dom, ← hv']; exact ((mem_Rl.1 hx).rst (mem_omega_subset hn')).dom_eq)
  obtain ⟨r, hr, h2⟩ := UP.exists_forced (Q := fun _ d => d 0 ⊆ d 1) (by prove_up) H ![chk v, a]
    (show H.chkEmb v ⊆ H.val a by rw [← hv']; exact rst_subset)
  obtain ⟨s, hs, h3, h4⟩ := H.dir hr hH
  obtain ⟨t, -, h5, h6⟩ := H.meets_below (D := fun t => t ∈ D) (.mem (.var 0) (.const D)) hs
    fun t ht => (hD.2 t ht.1).imp fun d hd => ⟨hd.2, hd.1⟩
  exact ⟨t, h6, ℚ.isPoset.trans h5 h4, v, hv, hdv, h5.1, fun H' hH' =>
    h2 H' (H'.up hH' (ℚ.isPoset.trans h5 h3))⟩

/-- The initial segments of `a` that one condition below `q` forces are comparable. -/
theorem ForcesSub.subset {r v w : V} (hr : Le ℚ.P ℚ.R r q) (h1 : ForcesSub ℚ a r v)
    (h2 : ForcesSub ℚ a r w) (hv : v ∈ FinSeq (omega : V)) (hw : w ∈ FinSeq (omega : V))
    (h : dom v ⊆ dom w) : v ⊆ w := by
  obtain ⟨H, hH⟩ := exists_generic ℚ hr.1
  obtain ⟨hx, -⟩ := hq H (H.up hH hr)
  have h3 : ∀ {v}, v ∈ FinSeq (omega : V) → H.chkEmb v ∈ FinSeq omega := fun hv => by
    rw [← H.chkEmb.map_omega, ← H.chkEmb.map_FinSeq]; exact H.chkEmb.mem_iff.2 hv
  refine H.chkEmb.subset_iff.1 (subset_of_dom_subset (h3 hv) (h3 hw) (mem_Rl.1 hx) (h1.2 H hH)
    (h2.2 H hH) ?_)
  rw [← H.chkEmb.map_dom, ← H.chkEmb.map_dom]; exact H.chkEmb.subset_iff.2 h

/-- Below `q` every condition has two extensions that force different initial segments of `a` of the
same length: otherwise the condition would decide all values of `a`. -/
theorem exists_forcesSub_ne {p : V} (hp : Le ℚ.P ℚ.R p q) :
    ∃ r r' v v', Le ℚ.P ℚ.R r p ∧ Le ℚ.P ℚ.R r' p ∧ v ∈ FinSeq (omega : V) ∧
      v' ∈ FinSeq (omega : V) ∧ dom v = dom v' ∧ ForcesSub ℚ a r v ∧ ForcesSub ℚ a r' v' ∧
      v ≠ v' := by
  by_contra hcon
  have huniq : ∀ r r' v v', Le ℚ.P ℚ.R r p → Le ℚ.P ℚ.R r' p → v ∈ FinSeq (omega : V) →
      v' ∈ FinSeq (omega : V) → dom v = dom v' → ForcesSub ℚ a r v → ForcesSub ℚ a r' v' →
      v = v' := fun r r' v v' h1 h2 h3 h4 h5 h6 h7 => by
    by_contra h; exact hcon ⟨r, r', v, v', h1, h2, h3, h4, h5, h6, h7, h⟩
  have hd : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g →
      DP fun c => ForcesSub ℚ a (f c) (g c) := fun hf hg => DP.comp₂ (DP.forcesSub a) hf hg
  let B : V := sep (FinSeq omega) fun v => ∃ r, Le ℚ.P ℚ.R r p ∧ ForcesSub ℚ a r v
  have hB : ∀ v, v ∈ B ↔ v ∈ FinSeq omega ∧ ∃ r, Le ℚ.P ℚ.R r p ∧ ForcesSub ℚ a r v :=
    fun v => mem_sep
  obtain ⟨H, hH⟩ := exists_generic ℚ hp.1
  obtain ⟨hx, h1⟩ := hq H (H.up hH hp)
  suffices h : H.val a = H.chkEmb (sUnion B) from
    h1 _ (H.chkEmb.mem_Rl_iff.1 (h ▸ hx)) h
  have h2 : ∀ n, n ∈ (omega : V) → ∃ r v, Le ℚ.P ℚ.R r p ∧ v ∈ FinSeq (omega : V) ∧ dom v = n ∧
      ForcesSub ℚ a r v ∧ H.chkEmb v ⊆ H.val a := fun n hn => by
    obtain ⟨r, hr, h2, v, hv, h3, h4⟩ := H.meets_below (D := fun r =>
      ∃ v, v ∈ FinSeq (omega : V) ∧ dom v = n ∧ ForcesSub ℚ a r v) (by prove_def) hH
      fun r hr => (exists_forcesSub hq (ℚ.isPoset.trans hr hp) hn
        ⟨Subset.refl ℚ.P, fun p hp => ⟨p, hp, ℚ.isPoset.refl hp⟩⟩).imp fun s hs => hs.2
    exact ⟨r, v, h2, hv, h3, h4, h4.2 H hr⟩
  rw [H.chkEmb.map_sUnion]
  refine SetModel.ext fun z => ⟨fun hz => ?_, fun hz => ?_⟩
  · obtain ⟨m, hm, h3⟩ := (mem_Rl.1 hx).isFn.mem_iff.1 hz
    obtain ⟨m, hm', rfl⟩ := H.chkEmb.mem_map.1 (H.chkEmb.map_omega.symm ▸ hm)
    obtain ⟨r, v, hr, hv, h4, h5, h6⟩ := h2 _ (succ_mem_omega hm')
    have h7 : H.chkEmb v ∈ FinSeq (omega : H.Ext) := by
      rw [← H.chkEmb.map_omega, ← H.chkEmb.map_FinSeq]; exact H.chkEmb.mem_iff.2 hv
    refine mem_sUnion.2 ⟨H.chkEmb v, H.chkEmb.mem_iff.2 ((hB v).2 ⟨hv, r, hr, h5⟩), ?_⟩
    rw [← rst_dom_eq_of_subset h7 (mem_Rl.1 hx) h6, ← H.chkEmb.map_dom, h4]
    exact mem_rst_iff.2 ⟨hz, _, H.chkEmb.mem_iff.2 (mem_succ.2 (.inr rfl)), _, h3⟩
  · obtain ⟨w, hw, hz⟩ := mem_sUnion.1 hz
    obtain ⟨w, hw', rfl⟩ := H.chkEmb.mem_map.1 hw
    obtain ⟨hw, r, hr, h3⟩ := (hB w).1 hw'
    obtain ⟨r', v, hr', hv, h4, h5, h6⟩ := h2 _ (mem_FinSeq_dom hw).1
    rw [huniq r r' w v hr hr' hw hv h4.symm h3 h5] at hz
    exact h6 z hz

/-- **The splitting step.** Below `q` every condition `p` that forces `u ⊆ a` has two extensions in
a given dense set that force longer incompatible initial segments of `a`. -/
theorem exists_forcesSub_split {p u D : V} (hp : Le ℚ.P ℚ.R p q) (hu : u ∈ FinSeq (omega : V))
    (hpu : ForcesSub ℚ a p u) (hD : DenseIn ℚ D) : ∃ p₁ p₂ u₁ u₂,
      (p₁ ∈ D ∧ Le ℚ.P ℚ.R p₁ p ∧ u₁ ∈ FinSeq (omega : V) ∧ ForcesSub ℚ a p₁ u₁ ∧ u ⊆ u₁ ∧
        dom u ∈ dom u₁) ∧
      (p₂ ∈ D ∧ Le ℚ.P ℚ.R p₂ p ∧ u₂ ∈ FinSeq (omega : V) ∧ ForcesSub ℚ a p₂ u₂ ∧ u ⊆ u₂ ∧
        dom u ∈ dom u₂) ∧ ∃ m, m ∈ dom u₁ ∧ m ∈ dom u₂ ∧ app u₁ m ≠ app u₂ m := by
  obtain ⟨r, r', v, v', hr, hr', hv, hv', h1, h2, h3, hne⟩ := exists_forcesSub_ne hq hp
  have hn := isOrd_omega.union_mem (mem_FinSeq_dom hu).1 (mem_FinSeq_dom hv).1
  have key : ∀ r w, Le ℚ.P ℚ.R r p → w ∈ FinSeq (omega : V) → ForcesSub ℚ a r w →
      dom w ⊆ dom u ∪ dom v → ∃ p₁ u₁, (p₁ ∈ D ∧ Le ℚ.P ℚ.R p₁ p ∧ u₁ ∈ FinSeq (omega : V) ∧
        ForcesSub ℚ a p₁ u₁ ∧ u ⊆ u₁ ∧ dom u ∈ dom u₁) ∧ w ⊆ u₁ := fun r w hr hw h h' => by
    have hrq := ℚ.isPoset.trans hr hp
    obtain ⟨p₁, h4, h5, u₁, h6, h7, h8⟩ := exists_forcesSub hq hrq (succ_mem_omega hn) hD
    have h9 := ℚ.isPoset.trans h5 hr
    have h10 : dom u ⊆ dom u ∪ dom v := fun z hz => mem_union.2 (.inl hz)
    have h11 : ∀ {z}, z ⊆ dom u ∪ dom v → z ⊆ dom u₁ := fun h z hz => by
      rw [h7]; exact mem_succ.2 (.inl (h z hz))
    refine ⟨p₁, u₁, ⟨h4, h9, h6, h8, ?_, ?_⟩, ?_⟩
    · exact (hpu.of_le h9).subset hq (ℚ.isPoset.trans h9 hp) h8 hu h6 (h11 h10)
    · rw [h7]; exact mem_succ.2 (((isOrd_of_mem_omega (mem_FinSeq_dom hu).1).subset_iff
        (isOrd_of_mem_omega hn)).1 h10)
    · exact (h.of_le h5).subset hq (ℚ.isPoset.trans h9 hp) h8 hw h6 (h11 h')
  obtain ⟨p₁, u₁, h4, h5⟩ := key r v hr hv h2 fun z hz => mem_union.2 (.inr hz)
  obtain ⟨p₂, u₂, h6, h7⟩ := key r' v' hr' hv' h3 fun z hz => mem_union.2 (.inr (h1.symm ▸ hz))
  refine ⟨p₁, p₂, u₁, u₂, h4, h6, ?_⟩
  by_contra hcon
  push Not at hcon
  have hval : ∀ {w u₁ m}, w ∈ FinSeq (omega : V) → u₁ ∈ FinSeq (omega : V) → w ⊆ u₁ →
      m ∈ dom w → m ∈ dom u₁ ∧ app w m = app u₁ m := fun {w u₁ m} hw hu₁ h hm => by
    have h1 := h _ ((mem_FinSeq_dom hw).2.isFn.opair_app_mem hm)
    exact ⟨mem_dom.2 ⟨_, h1⟩, ((mem_FinSeq_dom hu₁).2.opair_mem_iff (mem_dom.2 ⟨_, h1⟩)).1 h1⟩
  refine hne ((mem_FinSeq_dom hv).2.ext (h1 ▸ (mem_FinSeq_dom hv').2) fun m hm => ?_)
  obtain ⟨h8, h9⟩ := hval hv h4.2.2.1 h5 hm
  obtain ⟨h10, h11⟩ := hval hv' h6.2.2.1 h7 (h1 ▸ hm)
  rw [h9, h11]; exact hcon m h8 h10

end Split

namespace CollapseLike

variable {W U : Type u} [L.Structure W] [L.Structure U] [IsZFC W] [IsZFC U] [Countable W]
  [Countable U] {e : EndEmb W U} {κ : W}

/-- **The perfect set property** for the sets of reals of the Chang model. -/
theorem hasPSP (h : CollapseLike e κ) {A : U} (hA : InChang A) (hAR : A ⊆ Rl U) : HasPSP A := by
  obtain ⟨W, _, _, _, e, κ, h, c, -, hAc⟩ := h.exists_definition hA
  have hκ := h.inacc.isLim
  have hωV := ord_mem_Vs hκ h.inacc.2.1
  by_cases hW : ∀ x, x ∈ A → x ∈ e (Rl W)
  · exact .inl ((leC_of_subset hW).trans (h.leC_omega (isTrans_mem_Vs hκ
      (fun x hx => mem_power.2 (mem_Rl.1 hx).1) (power_mem_Vs hκ (prod_mem_Vs hκ hωV hωV)))))
  push Not at hW
  obtain ⟨x, hxA, hxW⟩ := hW
  have hx := mem_Rl.1 (hAR x hxA)
  obtain ⟨ℚ, hℚ, k, g, hg, a, ha⟩ := h.caught x hx.isFn fun n hn => by
    obtain ⟨v, -, hv⟩ := e.mem_map.1 (e.map_omega.symm ▸ hx.app_mem hn); exact ⟨v, hv⟩
  obtain ⟨𝒯, 𝒯', h𝒯, h𝒯', h1, h2⟩ := h.exists_decision c hℚ (F := fun _ g σ => ev g σ)
    (by prove_up) a
  have h3 : ∀ {k : Generic ℚ} {g : U} (hk : IsImg e k g) q, q ∈ k →
      (𝒯 q → hk.emb (k.val a) ∈ A) ∧ (𝒯' q → hk.emb (k.val a) ∉ A) := fun {k g} hk q hq => by
    have h4 := h2 k g hk hk.emb hk.emb_val q hq
    rw [show ev k.gen (k.chkEmb a) = k.val a from k.ev_gen a] at h4
    exact ⟨fun h5 => (hAc _).2 (h4.1 h5), fun h5 h6 => h4.2 h5 ((hAc _).1 h6)⟩
  have hk : IsImg e k g := hg
  have hxk : hk.emb (k.val a) = x := (hk.emb_val a).trans ha.symm
  -- a condition that forces the relevant properties of `x`
  obtain ⟨p, hp⟩ := k.exists_mem
  obtain ⟨q₀, hq₀, -, h4⟩ := k.meets_below (D := fun q => 𝒯 q ∨ 𝒯' q) (h𝒯.or h𝒯') hp
    fun q hq => h1 q hq.1
  replace h4 := h4.resolve_right fun h5 => (h3 hk q₀ hq₀).2 h5 (hxk.symm ▸ hxA)
  obtain ⟨q₁, hq₁, h5⟩ := UP.exists_forced (Q := fun M d => d 0 ∈ Rl M ∧ d 0 ∉ d 1) (by prove_up) k
    ![a, chk (Rl W)] (show k.val a ∈ Rl k.Ext ∧ k.val a ∉ k.chkEmb (Rl W) from
      ⟨hk.emb.mem_Rl_iff.1 (hxk.symm ▸ hAR x hxA), fun h => hxW (by
        rw [← hxk]
        obtain ⟨y, hy, h⟩ := k.chkEmb.mem_map.1 h
        rw [h, hk.emb_chk]; exact e.mem_iff.2 hy)⟩)
  obtain ⟨q, hq, h6, h7⟩ := k.dir hq₀ hq₁
  have hq' : ∀ H : Generic ℚ, q ∈ H → H.val a ∈ Rl H.Ext ∧ ∀ y, y ∈ Rl W → H.val a ≠ H.chkEmb y :=
    fun H hH => ⟨(h5 H (H.up hH h7)).1, fun y hy h => (h5 H (H.up hH h7)).2
      (show H.val a ∈ H.chkEmb (Rl W) by rw [h]; exact H.chkEmb.mem_iff.2 hy)⟩
  have hqP := k.mem_P hq
  -- the pairs of a condition below `q` and an initial segment that it forces
  have hd : ∀ {n : ℕ} {f g : (Fin n → W) → W}, DT f → DT g →
      DP fun c => ForcesSub ℚ a (f c) (g c) := fun hf hg => DP.comp₂ (DP.forcesSub a) hf hg
  let X : W := sep (prod ℚ.P (FinSeq omega)) fun z =>
    Le ℚ.P ℚ.R (pfst z) q ∧ ForcesSub ℚ a (pfst z) (psnd z)
  have hXs : ∀ z, z ∈ X ↔ z ∈ prod ℚ.P (FinSeq omega) ∧ Le ℚ.P ℚ.R (pfst z) q ∧
      ForcesSub ℚ a (pfst z) (psnd z) := fun z => mem_sep
  have hX : ∀ p u, opair p u ∈ X ↔ u ∈ FinSeq omega ∧ Le ℚ.P ℚ.R p q ∧ ForcesSub ℚ a p u :=
    fun p u => by
      rw [hXs, opair_mem_prod, pfst_opair, psnd_opair]
      exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨h.2.1.1, h.1⟩, h.2⟩⟩
  have hX' : ∀ z, z ∈ e X → ∃ p u, z = opair (e p) (e u) ∧ u ∈ FinSeq omega ∧ Le ℚ.P ℚ.R p q ∧
      ForcesSub ℚ a p u := fun z hz => by
    obtain ⟨z, hz', rfl⟩ := e.mem_map.1 hz
    obtain ⟨p, u, -, -, rfl⟩ := mem_prod.1 ((hXs z).1 hz').1
    exact ⟨p, u, e.map_opair p u, (hX p u).1 hz'⟩
  have hmem : ∀ p u, u ∈ FinSeq omega → Le ℚ.P ℚ.R p q → ForcesSub ℚ a p u →
      opair (e p) (e u) ∈ e X := fun p u h1 h2 h3 => by
    rw [← e.map_opair]; exact e.mem_iff.2 ((hX p u).2 ⟨h1, h2, h3⟩)
  have hseq : ∀ u, u ∈ FinSeq omega → e u ∈ FinSeq omega := fun u hu => by
    rw [← e.map_omega, ← e.map_FinSeq]; exact e.mem_iff.2 hu
  have htr : ∀ {x y z}, Le (e ℚ.P) (e ℚ.R) x y → Le (e ℚ.P) (e ℚ.R) y z →
      Le (e ℚ.P) (e ℚ.R) x z := fun h1 h2 => by
    obtain ⟨p, -, rfl⟩ := e.mem_map.1 h1.1
    obtain ⟨p', -, rfl⟩ := e.mem_map.1 h1.2.1
    obtain ⟨p'', -, rfl⟩ := e.mem_map.1 h2.2.1
    exact e.le_iff.2 (ℚ.isPoset.trans (e.le_iff.1 h1) (e.le_iff.1 h2))
  have hrefl : ∀ {r}, r ∈ e ℚ.P → Le (e ℚ.P) (e ℚ.R) r r := fun h => by
    obtain ⟨p, hp, rfl⟩ := e.mem_map.1 h; exact e.le_iff.2 (ℚ.isPoset.refl hp)
  obtain ⟨f, hf⟩ := h.exists_enum_dense hℚ
  have hsplit : ∀ i, i ∈ (omega : U) → ∀ z, z ∈ e X → ∃ z₁ z₂,
      (z₁ ∈ e X ∧ Le (e ℚ.P) (e ℚ.R) (pfst z₁) (pfst z) ∧ pfst z₁ ∈ app f i ∧ psnd z ⊆ psnd z₁ ∧
        dom (psnd z) ∈ dom (psnd z₁)) ∧
      (z₂ ∈ e X ∧ Le (e ℚ.P) (e ℚ.R) (pfst z₂) (pfst z) ∧ pfst z₂ ∈ app f i ∧ psnd z ⊆ psnd z₂ ∧
        dom (psnd z) ∈ dom (psnd z₂)) ∧
      ∃ m, m ∈ dom (psnd z₁) ∧ m ∈ dom (psnd z₂) ∧ app (psnd z₁) m ≠ app (psnd z₂) m :=
    fun i hi z hz => by
    obtain ⟨p, u, rfl, hu, h1, h2⟩ := hX' z hz
    obtain ⟨D, hD, hDf⟩ := hf.2.1 i hi
    obtain ⟨p₁, p₂, u₁, u₂, h3, h4, m, hm, hm', hne⟩ := exists_forcesSub_split hq' h1 hu h2 hD
    have key : ∀ p₁ u₁, (p₁ ∈ D ∧ Le ℚ.P ℚ.R p₁ p ∧ u₁ ∈ FinSeq omega ∧ ForcesSub ℚ a p₁ u₁ ∧
        u ⊆ u₁ ∧ dom u ∈ dom u₁) → opair (e p₁) (e u₁) ∈ e X ∧ Le (e ℚ.P) (e ℚ.R) (e p₁) (e p) ∧
        e p₁ ∈ app f i ∧ e u ⊆ e u₁ ∧ dom (e u) ∈ dom (e u₁) :=
      fun p₁ u₁ ⟨h3, h4, h5, h6, h7, h8⟩ => ⟨hmem _ _ h5 (ℚ.isPoset.trans h4 h1) h6,
        e.le_iff.2 h4, hDf ▸ e.mem_iff.2 h3, e.subset_iff.2 h7, by
          rw [← e.map_dom, ← e.map_dom]; exact e.mem_iff.2 h8⟩
    refine ⟨opair (e p₁) (e u₁), opair (e p₂) (e u₂), ?_⟩
    simp only [pfst_opair, psnd_opair]
    refine ⟨key p₁ u₁ h3, key p₂ u₂ h4, e m, ?_, ?_, ?_⟩
    · rw [← e.map_dom]; exact e.mem_iff.2 hm
    · rw [← e.map_dom]; exact e.mem_iff.2 hm'
    · rw [← e.map_app, ← e.map_app]; exact fun h => hne (e.eq_iff.1 h)
  obtain ⟨T, hT, hT'⟩ := exists_perfTree (X := e X) (z₀ := opair (e q) (e ∅))
    (Q := fun z z' => Le (e ℚ.P) (e ℚ.R) (pfst z) (pfst z')) (D := fun k z => pfst z ∈ app f k)
    (ν := psnd) (hmem _ _ (empty_mem_FinSeq _) (ℚ.isPoset.refl hqP) ⟨hqP, fun H _ => by
      rw [H.chkEmb.map_empty]; exact fun z hz => (notMem_empty z hz).elim⟩)
    (by prove_def) (by prove_def) (by prove_def) (fun z hz => by
      obtain ⟨p, u, rfl, -, h1, -⟩ := hX' z hz
      rw [pfst_opair]; exact e.le_iff.2 (ℚ.isPoset.refl h1.1)) (fun x y z h1 h2 => htr h1 h2)
    (fun z hz => by
      obtain ⟨p, u, rfl, hu, -⟩ := hX' z hz
      rw [psnd_opair]; exact hseq u hu) hsplit
  refine .inr ⟨T, hT, fun y hy => ?_⟩
  obtain ⟨C, hC, hC₂, hC₃, hC₄⟩ := hT' y hy
  have hy := ((mem_sep).1 hy).1
  -- the filter that the branch `y` gives
  let g : U := sep (e ℚ.P) fun r => ∃ z, z ∈ C ∧ Le (e ℚ.P) (e ℚ.R) (pfst z) r
  have hg : ∀ r, r ∈ g ↔ r ∈ e ℚ.P ∧ ∃ z, z ∈ C ∧ Le (e ℚ.P) (e ℚ.R) (pfst z) r :=
    fun r => mem_sep
  have hg' : ∀ z, z ∈ C → pfst z ∈ g := fun z hz => by
    obtain ⟨p, u, rfl, -, h1, -⟩ := hX' z (hC z hz).1
    have h2 := e.mem_iff.2 h1.1
    refine (hg _).2 ⟨by rwa [pfst_opair], _, hz, hrefl (by rwa [pfst_opair])⟩
  obtain ⟨k', hk'⟩ : ∃ k' : Generic ℚ, IsImg e k' g := by
    refine hf.exists_generic (fun r hr => ((hg r).1 hr).1) (fun r hr r' hr' => ?_)
      (fun r hr r' hr' => ?_) fun i hi => ?_
    · obtain ⟨-, z, hz, h1⟩ := (hg r).1 hr
      exact (hg r').2 ⟨hr'.2.1, z, hz, htr h1 hr'⟩
    · obtain ⟨-, z, hz, h1⟩ := (hg r).1 hr
      obtain ⟨-, z', hz', h2⟩ := (hg r').1 hr'
      obtain ⟨w, hw, h3, h4⟩ := hC₂ z z' hz hz'
      exact ⟨_, hg' w hw, htr h3 h1, htr h4 h2⟩
    · obtain ⟨z, hz, h1⟩ := hC₃ i hi; exact ⟨_, h1, hg' z hz⟩
  have hqk : q ∈ k' := by
    obtain ⟨z, hz, -⟩ := hC₃ ∅ empty_mem_omega
    obtain ⟨p, u, rfl, -, h1, -⟩ := hX' z (hC z hz).1
    exact hk'.mem_iff.1 ((hg _).2 ⟨e.mem_iff.2 hqP, _, hz, by
      rw [pfst_opair]; exact e.le_iff.2 h1⟩)
  have hxA' := (h3 hk' q₀ (k'.up hqk h6)).1 h4
  have hx' := hAR _ hxA'
  refine (?_ : hk'.emb (k'.val a) = y) ▸ hxA'
  refine (mem_Rl.1 hx').ext (mem_Rl.1 hy) fun n hn => ?_
  obtain ⟨z, hz, h7⟩ := hC₄ _ (succ_mem_omega hn)
  obtain ⟨hzX, h8⟩ := hC z hz
  obtain ⟨p, u, rfl, hu, h9, h10⟩ := hX' z hzX
  have h11 := hg' _ hz
  rw [pfst_opair] at h11
  rw [psnd_opair] at h7 h8
  have h12 := h7 _ (mem_succ.2 (.inr rfl))
  refine (app_eq_of_subset hx' (hseq u hu) ?_ h12).symm.trans
    (app_eq_of_subset hy (hseq u hu) h8 h12)
  rw [← hk'.emb_chk u]
  exact hk'.emb.subset_iff.2 (h10.2 k' (hk'.mem_iff.1 h11))

end CollapseLike

end Larson2012
