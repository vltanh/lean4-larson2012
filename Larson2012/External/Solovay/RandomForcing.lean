module

public import Larson2012.External.Solovay.DenseSets
public import Larson2012.External.Solovay.TreeExhaustion
public import Larson2012.ForcingApplications.Defs

/-!
# Random forcing

The conditions of random forcing `rndF V` are the trees of finite sequences of `0` and `1` that have
positive measure, ordered by inclusion. Let `U` be an extension of `W`. If `x ∈ 2^ω` belongs to `U`
and each dense set of `W` contains a tree with the branch `x`, then the trees of `W` with the branch
`x` form a generic filter over `W`, from which `x` is defined (`exists_random_generic`). For a dense
set `D` of `W` and each finite set `a` of `U` there are finitely many members of `D` such that the
complement of their union has a measure of at most `1/|a|` (`exists_fins_full_of_dense`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

section Forcing

variable {V : Type u} [L.Structure V] [IsZFC V]

variable (V) in
/-- The set of the trees of positive measure. -/
noncomputable def rndP : V := sep (power (FinSeq (succ (succ ∅)))) PosTr

theorem mem_rndP {T : V} : T ∈ rndP V ↔ PosTr T := by
  rw [rndP, mem_sep, mem_power]
  exact and_iff_right_of_imp fun h => h.1.1

theorem posTr_FinSeq : PosTr (FinSeq (succ (succ (∅ : V)))) := by
  refine ⟨⟨Subset.refl _, fun s hs m hm => rst_mem_FinSeq_of_mem_omega hs hm⟩, ∅, empty_mem_omega,
    fun n hn => leC_of (F := fun s => opair s (lam ∅ fun _ => ∅)) (fun s hs => ?_)
      fun s t _ _ h => (opair_inj.1 h).1⟩
  exact opair_mem_prod.2 ⟨mem_lev.2 ⟨mem_FinSeq.2 ⟨n, hn, mem_pw.1 hs⟩, hs⟩, zero_mem_pw _⟩

variable (V) in
/-- **Random forcing**: the trees of positive measure, ordered by inclusion. -/
noncomputable def rndF : ForcingNotion V where
  P := rndP V
  R := sep (prod (rndP V) (rndP V)) fun w => pfst w ⊆ psnd w
  isPoset := by
    have h : ∀ {p q}, Le (rndP V) _ p q ↔ _ := fun {p q} => le_sep_iff (V := V)
      (P := rndP V) (p := p) (q := q) (Q := fun p q => p ⊆ q) (by prove_def)
    refine ⟨⟨_, mem_rndP.2 posTr_FinSeq⟩, fun p hp => h.2 ⟨hp, hp, Subset.refl p⟩,
      fun p q r h1 h2 => ?_⟩
    obtain ⟨hp, -, h3⟩ := h.1 h1
    obtain ⟨-, hr, h4⟩ := h.1 h2
    exact h.2 ⟨hp, hr, Subset.trans h3 h4⟩

theorem mem_rndF {T : V} : T ∈ (rndF V).P ↔ PosTr T := mem_rndP

theorem le_rndF {S T : V} : Le (rndF V).P (rndF V).R S T ↔ PosTr S ∧ PosTr T ∧ S ⊆ T :=
  (le_sep_iff (V := V) (Q := fun p q => p ⊆ q) (by prove_def)).trans
    (and_congr mem_rndP (and_congr_left' mem_rndP))

/-- The trees that are contained in `T` and `T'`, or are disjoint from one of them on some level,
are dense. -/
theorem denseIn_dir {T T' : V} (hT : IsTr T) (hT' : IsTr T') :
    DenseIn (rndF V) (sep (rndF V).P fun S => (S ⊆ T ∧ S ⊆ T') ∨ ∃ n, n ∈ (omega : V) ∧
      ((∀ s, s ∈ S → s ∈ pw n → s ∉ T) ∨ ∀ s, s ∈ S → s ∈ pw n → s ∉ T')) := by
  refine ⟨fun S hS => ((mem_sep).1 hS).1, fun S hS => ?_⟩
  rw [mem_rndF] at hS
  rcases hS.inter_or hT with h1 | ⟨S', h1, h2, n, hn, h3⟩
  · rcases h1.inter_or hT' with h4 | ⟨S', h4, h2, n, hn, h3⟩
    · exact ⟨_, (mem_sep).2 ⟨mem_rndF.2 h4, .inl ⟨fun z hz => (mem_inter.1 (mem_inter.1 hz).1).2,
        fun z hz => (mem_inter.1 hz).2⟩⟩, le_rndF.2 ⟨h4, hS, fun z hz =>
          (mem_inter.1 (mem_inter.1 hz).1).1⟩⟩
    · exact ⟨S', (mem_sep).2 ⟨mem_rndF.2 h4, .inr ⟨n, hn, .inr h3⟩⟩, le_rndF.2 ⟨h4, hS,
        fun z hz => (mem_inter.1 (h2 z hz)).1⟩⟩
  · exact ⟨S', (mem_sep).2 ⟨mem_rndF.2 h1, .inr ⟨n, hn, .inl h3⟩⟩, le_rndF.2 ⟨h1, hS, h2⟩⟩

/-- The trees with only one node on the level `n` are dense. -/
theorem denseIn_single {n : V} (hn : n ∈ (omega : V)) :
    DenseIn (rndF V) (sep (rndF V).P fun S =>
      ∀ s, s ∈ S → s ∈ pw n → ∀ t, t ∈ S → t ∈ pw n → s = t) := by
  refine ⟨fun S hS => ((mem_sep).1 hS).1, fun S hS => ?_⟩
  rw [mem_rndF] at hS
  obtain ⟨S', h1, h2, h3⟩ := hS.exists_single hn
  exact ⟨S', (mem_sep).2 ⟨mem_rndF.2 h1, h3⟩, le_rndF.2 ⟨h1, hS, h2⟩⟩

/-- The element of `2^ω` that is given by a generic filter `g` for random forcing: the union of the
sequences that belong to all members of `g`. -/
noncomputable def rndV {V : Type u} [L.Structure V] [IsZF V] (g : V) : V :=
  sUnion (sep (sUnion g) fun s => ∀ T, T ∈ g → s ∈ T)

@[defn] protected theorem DT.rndV {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}
    {f : (Fin n → V) → V} (hf : DT f) : DT fun c => rndV (f c) := by
  unfold Larson2012.rndV; prove_def

@[defnu] protected theorem UT.rndV {n : ℕ} {f : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : UT f) :
    UT fun M c => rndV (f M c) := by unfold Larson2012.rndV; prove_up

end Forcing

section Extension

variable {W U : Type u} [L.Structure W] [L.Structure U] [IsZF W] [IsZF U] (e : EndEmb W U)

theorem map_mem_pw {s n : W} : e s ∈ pw (e n) ↔ s ∈ pw n := by
  rw [mem_pw, mem_pw, ← e.isFunc_iff]; simp

theorem map_pw {n : W} (hn : n ∈ (omega : W)) : e (pw n) = pw (e n) := e.eq_of fun u => by
  constructor
  · intro hu
    have h1 : u ∈ FinSeq (succ (succ (∅ : U))) :=
      mem_FinSeq.2 ⟨e n, by rw [← e.map_omega]; exact e.mem_iff.2 hn, mem_pw.1 hu⟩
    rw [show FinSeq (succ (succ (∅ : U))) = e (FinSeq (succ (succ ∅))) by simp] at h1
    obtain ⟨s, -, rfl⟩ := e.mem_map.1 h1
    exact ⟨s, (map_mem_pw e).1 hu, rfl⟩
  · rintro ⟨s, hs, rfl⟩; exact (map_mem_pw e).2 hs

theorem isTr_map {T : W} (hT : IsTr T) : IsTr (e T) := by
  refine ⟨fun s hs => ?_, fun s hs m hm => ?_⟩
  · have h1 := e.subset_iff.2 hT.1 s hs; simpa using h1
  · obtain ⟨s, hs', rfl⟩ := e.mem_map.1 hs
    rw [← e.map_omega] at hm
    obtain ⟨m, hm', rfl⟩ := e.mem_map.1 hm
    rw [← e.map_rst]; exact e.mem_iff.2 (hT.2 s hs' m hm')

theorem full_map {T a : W} (h : Full T a) : Full (e T) (e a) := fun n hn => by
  rw [← e.map_omega] at hn
  obtain ⟨n, hn', rfl⟩ := e.mem_map.1 hn
  rw [← map_pw e hn', ← e.map_sdiff, ← e.map_prod]; exact e.leC (h n hn')

theorem map_rndV (g : W) : e (rndV g) = rndV (e g) := by
  rw [rndV, rndV, e.map_sUnion, e.map_sep (P' := fun s => ∀ T, T ∈ e g → s ∈ T) fun s _ => ?_,
    e.map_sUnion]
  exact ⟨fun h T hT => e.mem_iff.1 (h _ (e.mem_iff.2 hT)), fun h T hT => by
    obtain ⟨T, hT', rfl⟩ := e.mem_map.1 hT; exact e.mem_iff.2 (h T hT')⟩

end Extension

/-- **Random reals.** If each dense set of `W` contains a tree with the branch `x`, then the trees
of `W` with the branch `x` form a generic filter. -/
theorem exists_random_generic {W U : Type u} [L.Structure W] [L.Structure U] [IsZFC W] [IsZFC U]
    {e : EndEmb W U} {x : U} (hx : IsFunc x omega (succ (succ ∅)))
    (h : ∀ D, DenseIn (rndF W) D → ∃ T, T ∈ e D ∧ Thru x T) :
    ∃ (k : Generic (rndF W)) (g : U), IsImg e k g ∧
      (∀ T, T ∈ g ↔ T ∈ e (rndF W).P ∧ Thru x T) ∧ rndV g = x := by
  let g : U := sep (e (rndF W).P) (Thru x)
  have hg : ∀ T, T ∈ g ↔ T ∈ e (rndF W).P ∧ Thru x T := fun T => mem_sep
  have hr : ∀ {n : W}, n ∈ (omega : W) → rst x (e n) ∈ pw (e n) := fun {n} hn =>
    mem_pw.2 (hx.rst (mem_omega_subset (by rw [← e.map_omega]; exact e.mem_iff.2 hn)))
  have hb : ∀ {n T : W}, n ∈ (omega : W) → Thru x (e T) →
      ∃ s, s ∈ T ∧ s ∈ pw n ∧ e s = rst x (e n) := fun {n T} hn hT => by
      have h1 := hT (e n) (by rw [← e.map_omega]; exact e.mem_iff.2 hn)
      obtain ⟨s, hs, h2⟩ := e.mem_map.1 h1
      exact ⟨s, hs, (map_mem_pw e).1 (h2 ▸ hr hn), h2.symm⟩
  have hd : ∀ D, DenseIn (rndF W) D → ∃ T, T ∈ e D ∧ T ∈ g := fun D hD => by
    obtain ⟨T, hT, h1⟩ := h D hD
    exact ⟨T, hT, (hg T).2 ⟨e.subset_iff.2 hD.1 T hT, h1⟩⟩
  obtain ⟨k, hk⟩ := exists_generic_of_dense (e := e) (ℚ := rndF W) (g := g)
    (fun T hT => ((hg T).1 hT).1) (fun p hp q hq => by
      obtain ⟨p, hp', rfl⟩ := e.mem_map.1 hq.1
      obtain ⟨q, hq', rfl⟩ := e.mem_map.1 hq.2.1
      exact (hg _).2 ⟨hq.2.1, fun n hn => e.subset_iff.2 (le_rndF.1 (e.le_iff.1 hq)).2.2 _
        (((hg _).1 hp).2 n hn)⟩) (fun p hp q hq => by
      obtain ⟨hp, hpx⟩ := (hg p).1 hp
      obtain ⟨hq, hqx⟩ := (hg q).1 hq
      obtain ⟨p, hp', rfl⟩ := e.mem_map.1 hp
      obtain ⟨q, hq', rfl⟩ := e.mem_map.1 hq
      replace hp' := mem_rndF.1 hp'
      replace hq' := mem_rndF.1 hq'
      obtain ⟨S, hS, hSg⟩ := hd _ (denseIn_dir hp'.1 hq'.1)
      obtain ⟨S, hS', rfl⟩ := e.mem_map.1 hS
      obtain ⟨hSP, h1 | ⟨n, hn, h1⟩⟩ := (mem_sep).1 hS'
      · have hSP := mem_rndF.1 hSP
        exact ⟨_, hSg, e.le_iff.2 (le_rndF.2 ⟨hSP, hp', h1.1⟩),
          e.le_iff.2 (le_rndF.2 ⟨hSP, hq', h1.2⟩)⟩
      · obtain ⟨s, hs, hsn, h2⟩ := hb hn ((hg _).1 hSg).2
        rcases h1 with h1 | h1
        · obtain ⟨t, ht, -, h3⟩ := hb hn hpx
          exact (h1 s hs hsn (e.inj (h2.trans h3.symm) ▸ ht)).elim
        · obtain ⟨t, ht, -, h3⟩ := hb hn hqx
          exact (h1 s hs hsn (e.inj (h2.trans h3.symm) ▸ ht)).elim) hd
  refine ⟨k, g, hk, hg, Subset.antisymm (fun z hz => ?_) fun z hz => ?_⟩
  · obtain ⟨s, hs, hz⟩ := mem_sUnion.1 hz
    obtain ⟨hs, h1⟩ := (mem_sep).1 hs
    obtain ⟨T, hT, hs⟩ := mem_sUnion.1 hs
    obtain ⟨T, hT', rfl⟩ := e.mem_map.1 ((hg T).1 hT).1
    obtain ⟨s, hs', rfl⟩ := e.mem_map.1 hs
    obtain ⟨n, hn, h2⟩ := mem_FinSeq.1 ((mem_rndF.1 hT').1.1 s hs')
    obtain ⟨S, hS, hSg⟩ := hd _ (denseIn_single hn)
    obtain ⟨S, hS', rfl⟩ := e.mem_map.1 hS
    obtain ⟨t, ht, htn, h3⟩ := hb hn ((hg _).1 hSg).2
    have h4 := ((mem_sep).1 hS').2 s (e.mem_iff.1 (h1 _ hSg)) (mem_pw.2 h2) t ht htn
    rw [h4, h3] at hz
    exact rst_subset z hz
  · obtain ⟨a, ha, h4⟩ := hx.isFn.mem_iff.1 hz
    obtain ⟨T, hT⟩ := k.exists_mem
    have h5 : ∀ T, T ∈ g → rst x (succ a) ∈ T := fun T hT =>
      ((hg T).1 hT).2 _ (succ_mem_omega ha)
    exact mem_sUnion.2 ⟨rst x (succ a), (mem_sep).2 ⟨mem_sUnion.2 ⟨e T, hk.mem_iff.2 hT,
      h5 _ (hk.mem_iff.2 hT)⟩, h5⟩, mem_rst_iff.2 ⟨hz, a, mem_succ.2 (.inr rfl), _, h4⟩⟩

/-- **Exhaustion** for the dense sets of `W`. -/
theorem exists_fins_full_of_dense {W U : Type u} [L.Structure W] [L.Structure U] [IsZFC W] [IsZFC U]
    {e : EndEmb W U} {D : W} (hD : DenseIn (rndF W) D) {i m : U} (hi : i ∈ (omega : U))
    (hm : m ∈ (omega : U)) : ∃ F, F ∈ fins (e D) ∧
      Full (sUnion F) (prod (pw (succ i)) (pw m)) := by
  rw [← e.map_omega] at hi hm
  obtain ⟨i, hi', rfl⟩ := e.mem_map.1 hi
  obtain ⟨m, hm', rfl⟩ := e.mem_map.1 hm
  replace hi' := succ_mem_omega hi'
  obtain ⟨k, hk, h1⟩ := exists_leC_pw ((isFin_pw hi').prod (isFin_pw hm'))
  obtain ⟨F, hF, h2⟩ := exists_fins_full (D := D) (fun T hT => (mem_rndF.1 (hD.1 T hT)).1)
    (fun T hT => by
      obtain ⟨T', hT', h3⟩ := hD.2 T (mem_rndF.2 hT)
      exact ⟨T', hT', (le_rndF.1 h3).2.2, (le_rndF.1 h3).1⟩) hk
  refine ⟨e F, by rw [← e.map_fins]; exact e.mem_iff.2 hF, ?_⟩
  have h3 := full_map e (h2.mono h1)
  rwa [e.map_sUnion, e.map_prod, map_pw e hi', map_pw e hm', e.map_succ] at h3

end Larson2012
