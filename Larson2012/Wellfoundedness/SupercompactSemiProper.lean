module

public import Larson2012.External.Presat.Measurable
public import Larson2012.Wellfoundedness.SupercompactMeasures

/-!
# Semi-proper sets at supercompact cardinals

Let `κ` be `2^κ`-supercompact, and let `D` be a predense subset of the tower on `V_κ`. The module
proves that `D` is semi-proper (`IsSupercompactFor.isSemiProperFor`), by the argument of the hint of
Exercise 3.15. Suppose that the set `a` of the bad elementary submodels of `V_{κ+1}` is stationary,
and let `j : V_θ → N` be an embedding with critical point `κ` such that `2^κ < j(κ)` and `N` is
closed under sequences of length `2^κ`. The sets `V_{κ+1}`, `a` and `j ↾ V_{κ+1}` belong to `N`, and
`a` is a condition of the image of the tower. So `a` is compatible in `N` with some `b ∈ j(D)`, and
some `Y ∈ N` is closed under `j` on `V_{κ+1}`, contains `b`, and satisfies `Y ∩ V_{κ+1} ∈ a` and
`Y ∩ ⋃ b ∈ b`. By elementarity `Y ∩ V_{κ+1}` is not bad.

`HasTraces` is the statement on conditions `a` that is transferred to `N`, as a bounded formula.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

variable {V : Type u} [L.Structure V] {n : ℕ}

section ZF

variable [IsZF V]

/-- Some element of `W` is an injection of `X` in `Y`. -/
def InjIn (W X Y : V) : Prop :=
  ∃ f, f ∈ W ∧ (∀ x, x ∈ X → ∃ y, y ∈ Y ∧ opair x y ∈ f) ∧
    ∀ x, x ∈ X → ∀ x', x' ∈ X → ∀ y, y ∈ Y → opair x y ∈ f → opair x' y ∈ f → x = x'

/-- The set `u` is the trace of `B` on `⋃ d`, for some `u ∈ d`. -/
def HasTrace (B d : V) : Prop :=
  ∃ u, u ∈ d ∧ (∀ z, z ∈ u → z ∈ B) ∧ ∀ z, z ∈ B → (∃ v, v ∈ d ∧ z ∈ v) → z ∈ u

theorem hasTrace_iff {B d : V} : HasTrace B d ↔ B ∩ sUnion d ∈ d := exists_eq_inter_sUnion

/-- The set `a`, with the union `U`, is stationary for the functions that belong to `W`, and its
elements have the size `γ`, if `γ` is not empty. -/
def IsCondIn (W w γ a U : V) : Prop :=
  (∀ A, A ∈ a → ∀ z, z ∈ A → z ∈ U) ∧ (∀ z, z ∈ U → ∃ A, A ∈ a ∧ z ∈ A) ∧
    (∃ A, A ∈ a ∧ ∃ z, z ∈ A ∧ z ∈ U) ∧
    (∀ f, f ∈ W → (∀ t, t ∈ W → (∃ k, k ∈ w ∧ IsFunc t k U) → ∃ y, y ∈ U ∧ y = app f t) →
      ∃ A, A ∈ a ∧ ∀ t, t ∈ W → (∃ k, k ∈ w ∧ IsFunc t k A) → ∃ y, y ∈ A ∧ y = app f t) ∧
    ∀ z, z ∈ γ → ∀ X, X ∈ a → InjIn W X γ ∧ InjIn W γ X

/-- For each condition `a ∈ W₀` there is `b ∈ D` such that, for every partial function `h ∈ H`, some
`B ∈ P` that contains `b` and is closed under `g` and `h` has traces in `a` and in `b`. -/
def HasTraces (W₀ W Q g H P w D γ : V) : Prop :=
  ∀ a, a ∈ W₀ → ∀ U, U ∈ W₀ → IsCondIn W₀ w γ a U → ∃ b, b ∈ D ∧ ∀ h, h ∈ H →
    (∀ x, x ∈ W → ∀ y, y ∈ W → ∀ y', y' ∈ W → opair x y ∈ h → opair x y' ∈ h → y = y') →
    ∃ B, B ∈ P ∧ HasTrace B a ∧ HasTrace B b ∧ b ∈ B ∧
      (∀ t, t ∈ Q → (∃ k, k ∈ w ∧ IsFunc t k B) → ∃ y, y ∈ B ∧ y = app g t) ∧
      ∀ x, x ∈ B → ∀ y, y ∈ W → opair x y ∈ h → y ∈ B

local macro_rules
  | `(tactic| d0_step) => `(tactic| with_reducible refine D0.isFunc ?_ ?_ ?_)

theorem d0_hasTraces : D0.{u} (n := 9) fun _ c =>
    HasTraces (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) (c 6) (c 7) (c 8) := by
  unfold HasTraces HasTrace IsCondIn InjIn; prove_d0

end ZF

variable [IsZFC V] {κ l l' D θ N j g W X Y γ a U : V} {o : Option V}

theorem InjIn.leC (h : InjIn W X Y) : X ≼ᶜ Y := by
  obtain ⟨f, -, h1, h2⟩ := h
  obtain ⟨r, -, h3⟩ := exists_fn (R := fun x y => y ∈ Y ∧ opair x y ∈ f) X h1
  exact leC_of (F := app r) (fun x hx => (h3 x hx).1) fun x x' hx hx' h =>
    h2 x hx x' hx' _ (h3 x hx).1 (h3 x hx).2 (h ▸ (h3 x' hx').2)

/-- The statement `HasTraces` holds for a set `D` that is predense in a tower on `V_κ`. -/
theorem hasTraces_of_predense (hκ : IsInacc κ)
    (ho : ∀ γ, o = some γ → IsCard γ ∧ omega ⊆ γ ∧ γ ∈ κ) (hD : Predense (tow o κ) D)
    (hg : IsFunc g (FinSeq (Vs (succ κ))) (Vs (succ κ))) :
    HasTraces (Vs κ) (Vs (succ κ)) (FinSeq (Vs (succ κ))) g
      (power (prod (Vs (succ κ)) (Vs (succ κ)))) (power (Vs (succ κ))) omega D (o.getD ∅) := by
  intro a ha U hU ⟨h1, h2, ⟨A₀, hA₀, z₀, hz₀, _⟩, h3, h4⟩
  have hl := hκ.1.1
  have hω : omega ∈ κ := hκ.2.1
  have hWV : Vs κ ⊆ Vs (succ κ) := Vs_mono hl.1 hl.1.succ fun z hz => mem_succ.2 (.inl hz)
  have haU : sUnion a = U := ext fun z => by
    rw [mem_sUnion]; exact ⟨fun ⟨A, hA, hz⟩ => h1 A hA z hz, h2 z⟩
  subst haU
  have hSa : Stat a := by
    refine stat_iff.2 ⟨nonempty_iff.2 ⟨z₀, mem_sUnion.2 ⟨A₀, hA₀, hz₀⟩⟩, fun f hf => ?_⟩
    have hQ : FinSeq (sUnion a) ∈ Vs κ := FinSeq_mem_Vs_of hl hω hU
    obtain ⟨A, hA, h5⟩ := h3 f (isTrans_mem_Vs hl hf.1 (prod_mem_Vs hl hQ hU)) fun t _ ht =>
      ⟨_, hf.app_mem (mem_FinSeq.2 ht), rfl⟩
    refine ⟨A, hA, fun t ht => ?_⟩
    obtain ⟨y, hy, rfl⟩ := h5 t (isTrans_Vs hl.1 _ hQ t (FinSeq_subset (h1 A hA) t ht))
      (mem_FinSeq.1 ht)
    exact hy
  have haT : a ∈ tow o κ := by
    refine mem_tow.2 ⟨ha, hSa, fun X hX => ?_⟩
    cases o with
    | none => exact mem_power.2 (subset_sUnion hX)
    | some γ =>
      obtain ⟨h5, h6⟩ := h4 ∅ ((ho γ rfl).2.1 _ empty_mem_omega) X hX
      exact mem_pkEq.2 ⟨subset_sUnion hX, h5.leC, h6.leC⟩
  obtain ⟨b, hb, d, hd, hda, hdb⟩ := hD.2 a haT
  refine ⟨b, hb, fun h hh hfun => ?_⟩
  -- a function on `V_{κ+1}` that extends `h`
  have hW0 : Vs (succ κ) ≠ ∅ := nonempty_iff.2 ⟨a, hWV a ha⟩
  obtain ⟨r, -, h5⟩ := exists_fn (R := fun x y => y ∈ Vs (succ κ) ∧ ∀ y', y' ∈ Vs (succ κ) →
    opair x y' ∈ h → y' = y) (Vs (succ κ)) fun x hx => by
      by_cases h6 : ∃ y, y ∈ Vs (succ κ) ∧ opair x y ∈ h
      · obtain ⟨y, hy, h7⟩ := h6
        exact ⟨y, hy, fun y' hy' h8 => hfun x hx y' hy' y hy h8 h7⟩
      · exact ⟨x, hx, fun y' hy' h8 => (h6 ⟨y', hy', h8⟩).elim⟩
  obtain ⟨f₁, hf₁, h6⟩ := exists_seq_of_app (Z := Vs (succ κ)) hW0 fun x hx _ => (h5 x hx).1
  obtain ⟨f₂, hf₂, h7⟩ := exists_closedSeq_const (hWV b (mem_tow.1 (hD.1 b hb)).1)
  obtain ⟨f₃, hf₃, h8⟩ := exists_closedSeq_and hf₁ hf₂
  obtain ⟨f, hf, h9⟩ := exists_closedSeq_and hg hf₃
  have hdT := mem_tow.1 hd
  obtain ⟨B, hB, hBd, h10⟩ := hdT.2.1.exists_closed_trace (U := Vs (succ κ))
    (fun z hz => hWV z (isTrans_Vs hl.1 _ (sUnion_mem_Vs hl hdT.1) z hz)) hf
  obtain ⟨h11, h12⟩ := h9 B hB h10
  obtain ⟨h13, h14⟩ := h8 B hB h12
  refine ⟨B, mem_power.2 hB, hasTrace_iff.2 ?_, hasTrace_iff.2 ?_, h7 B h14, fun t _ ht =>
    ⟨_, h11 t (mem_FinSeq.2 ht), rfl⟩, fun x hx y hy hxy => ?_⟩
  · rw [← inter_inter_of hda.1]; exact hda.2 _ hBd
  · rw [← inter_inter_of hdb.1]; exact hdb.2 _ hBd
  · rw [(h5 x (hB x hx)).2 y hy hxy]; exact h6 B hB h13 x hx (hB x hx)

/-- A set of nonempty subsets of `V_{κ+1}`, each of size less than `κ`, has size at most
`|V_{κ+1}|`. -/
theorem leC_Vs_succ_of_small (hκ : IsLim κ)
    (ha : ∀ X, X ∈ a → X ⊆ Vs (succ κ) ∧ SizeLt X κ ∧ ∃ x, x ∈ X) : a ≼ᶜ Vs (succ κ) := by
  let S : V → V → V := fun R ξ => sep (Vs κ) fun z => opair ξ z ∈ R
  refine leC_of_surj (F := fun R => repl κ (S R)) fun X hX => ?_
  obtain ⟨h1, ⟨α, hα, h2⟩, x₀, hx₀⟩ := ha X hX
  obtain ⟨g, h3, h4⟩ := exists_onto_of_leC (nonempty_iff.2 ⟨x₀, hx₀⟩) (fun _ h => h)
    (h2.trans (leC_of_subset fun z hz => hκ.1.trans hz hα))
  have hW : ∀ {x}, x ∈ X → x ⊆ Vs κ := fun hx => by
    have := h1 _ hx
    rwa [Vs_succ hκ.1, mem_power] at this
  let R : V := sep (Vs κ) fun p => ∃ ξ, ξ ∈ κ ∧ ∃ z, z ∈ app g ξ ∧ p = opair ξ z
  have hS : ∀ ξ, ξ ∈ κ → S R ξ = app g ξ := fun ξ hξ => ext fun z => by
    rw [mem_sep (by prove_def), mem_sep (by prove_def)]
    refine ⟨fun ⟨_, _, ξ', _, z', hz', h5⟩ => ?_, fun hz => ?_⟩
    · obtain ⟨rfl, rfl⟩ := opair_inj.1 h5
      exact hz'
    · have hzW := hW (h3 ξ hξ) z hz
      exact ⟨hzW, opair_mem_Vs hκ (ord_mem_Vs hκ hξ) hzW, ξ, hξ, z, hz, rfl⟩
  refine ⟨R, ?_, ext fun x => ?_⟩
  · rw [Vs_succ hκ.1, mem_power]
    exact fun z hz => ((mem_sep (by prove_def)).1 hz).1
  · rw [mem_repl (by prove_def)]
    refine ⟨fun ⟨ξ, hξ, h5⟩ => ?_, fun hx => ?_⟩
    · rw [h5, hS ξ hξ]; exact h3 ξ hξ
    · obtain ⟨ξ, hξ, h5⟩ := h4 x hx
      exact ⟨ξ, hξ, by rw [hS ξ hξ, h5]⟩

section Embedding

variable (h : StrongEmb ∅ κ l' θ N j) (hl : l ∈ app j κ)
  (hf : ∀ f, IsFunc f l N → f ∈ N)
include h

theorem _root_.SetModel.StrongEmb.opair_mem_app_prod {A B x y : V} (hA : A ∈ Vs θ) (hB : B ∈ Vs θ)
    (hx : x ∈ app j A) (hy : y ∈ app j B) : opair x y ∈ app j (prod A B) := by
  obtain ⟨p, hp, rfl⟩ := (h.emb.d0_iff h.isTrans_Vs h.trans (P := fun _ c => ∀ x, x ∈ c 0 → ∀ y,
    y ∈ c 1 → ∃ p, p ∈ c 2 ∧ p = opair x y) (by prove_d0) ![A, B, prod A B]
    (by simp [Fin.forall_fin_succ, hA, hB, prod_mem_Vs h.card.1.1 hA hB])).2
    (fun x hx y hy => ⟨_, opair_mem_prod.2 ⟨hx, hy⟩, rfl⟩) x hx y hy
  exact hp

theorem _root_.SetModel.StrongEmb.opair_mem_app_Vs {x y : V} (hx : x ∈ app j (Vs κ))
    (hy : y ∈ app j (Vs κ)) : opair x y ∈ app j (Vs κ) := by
  obtain ⟨p, hp, rfl⟩ := (h.emb.d0_iff h.isTrans_Vs h.trans (P := fun _ c => ∀ x, x ∈ c 0 → ∀ y,
    y ∈ c 0 → ∃ p, p ∈ c 0 ∧ p = opair x y) (by prove_d0) ![Vs κ]
    (by simp [h.Vsκ_mem])).2
    (fun x hx y hy => ⟨_, opair_mem_Vs h.lim hx hy, rfl⟩) x hx y hy
  exact hp

include hf in
/-- If `N` is closed under sequences of length `l`, then it contains its subsets of size at most
`l`. -/
theorem _root_.SetModel.StrongEmb.mem_of_leC {u : V} (hu : u ⊆ N) (hul : u ≼ᶜ l) : u ∈ N := by
  by_cases h0 : u = ∅
  · have := h.isZT
    rw [h0, ← h.emb.map_empty h.isTrans_Vs h.trans]
    exact h.app_mem (ord_mem_Vs h.card.1.1 (empty_mem_lim h.card.1.1))
  · obtain ⟨g, h1, h2⟩ := exists_onto_of_leC h0 (fun _ h => h) hul
    rw [show u = repl l (app g) from ext fun z => by
      rw [mem_repl (by prove_def)]
      exact ⟨fun hz => (h2 z hz).imp fun _ h3 => ⟨h3.1, h3.2.symm⟩,
        fun ⟨ξ, hξ, h3⟩ => h3 ▸ h1 ξ hξ⟩]
    exact h.repl_mem hf (by prove_def) fun ξ hξ => hu _ (h1 ξ hξ)

include hf hl in
/-- A subset of `j(V_κ)` of size at most `l < j(κ)` belongs to `j(V_κ)`, if `N` is closed under
sequences of length `l`. -/
theorem _root_.SetModel.StrongEmb.mem_app_Vs_of_leC {u : V} (hu : u ⊆ app j (Vs κ))
    (hul : u ≼ᶜ l) : u ∈ app j (Vs κ) := by
  have := h.isZT
  have hμ := h.card.1.1
  have hW := h.Vsκ_mem
  have hκμ := ord_mem_Vs hμ h.κ_mem
  have hP := prod_mem_Vs hμ hκμ hW
  have hWN : app j (Vs κ) ⊆ N := h.trans _ (h.app_mem hW)
  have hWt := h.emb.isTrans_app h.isTrans_Vs h.trans hW (isTrans_Vs h.lim.1)
  by_cases h0 : u = ∅
  · rw [h0, ← h.emb.map_empty h.isTrans_Vs h.trans]
    exact (h.emb.mem_iff (ord_mem_Vs hμ (empty_mem_lim hμ)) hW).2
      (ord_mem_Vs h.lim (empty_mem_lim h.lim))
  obtain ⟨g, h1, h2⟩ := exists_onto_of_leC h0 (fun _ h => h) hul
  have hlκ : ∀ {ξ}, ξ ∈ l → ξ ∈ app j κ := fun hξ =>
    h.emb.isTrans_app h.isTrans_Vs h.trans hκμ h.lim.1.1 _ hl _ hξ
  -- the enumeration of `u` as an element of `N`
  let s : V := repl l fun ξ => opair ξ (app g ξ)
  have hs : ∀ {ξ y}, ξ ∈ l → (opair ξ y ∈ s ↔ y = app g ξ) := fun {ξ y} hξ => by
    refine ⟨fun h3 => ?_, fun h3 => h3 ▸ mem_repl_of_mem hξ (by prove_def)⟩
    obtain ⟨ξ', -, h4⟩ := (mem_repl (by prove_def)).1 h3
    obtain ⟨rfl, rfl⟩ := opair_inj.1 h4
    rfl
  have hsP : s ∈ app j (power (prod κ (Vs κ))) := by
    refine h.mem_app_power hP (h.repl_mem hf (by prove_def) fun ξ hξ =>
      h.opair_mem (h.trans _ (h.app_mem hκμ) _ (hlκ hξ)) (hWN _ (hu _ (h1 ξ hξ)))) fun z hz => ?_
    obtain ⟨ξ, hξ, rfl⟩ := (mem_repl (by prove_def)).1 hz
    exact h.opair_mem_app_prod hκμ hW (hlκ hξ) (hu _ (h1 ξ hξ))
  -- a set of pairs that enumerates elements of `V_κ` with a length less than `κ` has its range in
  -- `V_κ`
  have key := (h.emb.d0_iff h.isTrans_Vs h.trans (P := fun _ c => ∀ α, α ∈ c 0 →
    ∀ s, s ∈ c 1 → (∀ ξ, ξ ∈ α → ∃ y, y ∈ c 2 ∧ opair ξ y ∈ s ∧ ∀ z, z ∈ c 2 → opair ξ z ∈ s →
      z = y) → ∃ u, u ∈ c 2 ∧ (∀ y, y ∈ u → ∃ ξ, ξ ∈ α ∧ opair ξ y ∈ s) ∧
        ∀ y, y ∈ c 2 → ∀ ξ, ξ ∈ α → opair ξ y ∈ s → y ∈ u) (by prove_d0)
    ![κ, power (prod κ (Vs κ)), Vs κ] (by simp [Fin.forall_fin_succ, hκμ, hW,
      power_mem_Vs hμ hP])).2 fun α hα s _ h4 => by
    obtain ⟨r, -, h5⟩ := exists_fn (R := fun ξ y => y ∈ Vs κ ∧ opair ξ y ∈ s ∧
      ∀ z, z ∈ Vs κ → opair ξ z ∈ s → z = y) α h4
    refine ⟨repl α (app r), h.isInacc.smallCard.mem_Vs ⟨α, hα, repl_leC α (by prove_def)⟩
      fun y hy => ?_, fun y hy => ?_, fun y hy ξ hξ h6 => ?_⟩
    · obtain ⟨ξ, hξ, rfl⟩ := (mem_repl (by prove_def)).1 hy
      exact (h5 ξ hξ).1
    · obtain ⟨ξ, hξ, rfl⟩ := (mem_repl (by prove_def)).1 hy
      exact ⟨ξ, hξ, (h5 ξ hξ).2.1⟩
    · rw [(h5 ξ hξ).2.2 y hy h6]
      exact mem_repl_of_mem hξ (by prove_def)
  obtain ⟨v, hv, h3, h4⟩ := key l hl s hsP fun ξ hξ =>
    ⟨_, hu _ (h1 ξ hξ), (hs hξ).2 rfl, fun z _ hz => (hs hξ).1 hz⟩
  rwa [show u = v from ext fun z => ⟨fun hz => ?_, fun hz => ?_⟩]
  · obtain ⟨ξ, hξ, h5⟩ := h2 z hz
    exact h4 z (hu z hz) ξ hξ ((hs hξ).2 h5.symm)
  · obtain ⟨ξ, hξ, h5⟩ := h3 z hz
    rw [(hs hξ).1 h5]
    exact h1 ξ hξ

include hf hl in
/-- An injection between small subsets of `j(V_κ)` belongs to `j(V_κ)`. -/
theorem _root_.SetModel.StrongEmb.injIn_of_leC (hX : X ⊆ app j (Vs κ)) (hY : Y ⊆ app j (Vs κ))
    (hXl : X ≼ᶜ l) (hXY : X ≼ᶜ Y) : InjIn (app j (Vs κ)) X Y := by
  obtain ⟨i, hi, hinj⟩ := hXY
  have h1 : ∀ {x y}, opair x y ∈ repl X (fun x => opair x (app i x)) ↔ x ∈ X ∧ y = app i x :=
    fun {x y} => by
      rw [mem_repl (by prove_def)]
      refine ⟨fun ⟨x', hx', h2⟩ => ?_, fun h2 => ⟨x, h2.1, by rw [h2.2]⟩⟩
      obtain ⟨rfl, rfl⟩ := opair_inj.1 h2
      exact ⟨hx', rfl⟩
  refine ⟨repl X fun x => opair x (app i x), h.mem_app_Vs_of_leC hl hf (fun z hz => ?_)
    ((repl_leC X (by prove_def)).trans hXl), fun x hx => ⟨_, hi.app_mem hx, h1.2 ⟨hx, rfl⟩⟩,
    fun x hx x' hx' y _ h2 h3 => hinj x x' hx hx' ((h1.1 h2).2.symm.trans (h1.1 h3).2)⟩
  obtain ⟨x, hx, rfl⟩ := (mem_repl (by prove_def)).1 hz
  exact h.opair_mem_app_Vs (hX x hx) (hY _ (hi.app_mem hx))

end Embedding

/-- An `l`-supercompact ordinal is measurable. -/
theorem IsSupercompactFor.isMeasurable (hs : IsSupercompactFor κ l) (hκ : IsOrd κ)
    (hl : IsOrd l) : IsMeasurable κ := by
  obtain ⟨θ, hθ, hκθ, hlθ, hωθ⟩ : ∃ θ, IsReg θ ∧ κ ∈ θ ∧ l ∈ θ ∧ omega ∈ θ :=
    ⟨_, isReg_csucc (x := omega ∪ (κ ∪ l)) (leC_of_subset fun z hz => mem_union.2 (.inl hz)),
      mem_csucc.2 ⟨hκ, leC_of_subset fun z hz => mem_union.2 (.inr (mem_union.2 (.inl hz)))⟩,
      mem_csucc.2 ⟨hl, leC_of_subset fun z hz => mem_union.2 (.inr (mem_union.2 (.inr hz)))⟩,
      mem_csucc.2 ⟨isOrd_omega, leC_of_subset fun z hz => mem_union.2 (.inl hz)⟩⟩
  obtain ⟨N, j, hN, hj, hc, -, -⟩ := hs θ hθ hκθ hlθ
  have hL := hθ.1
  have hM := isTrans_Vs hL.1
  have hκM := ord_mem_Vs hL hκθ
  have := isZT_Vs hL hωθ
  have hlim := hj.setEmb.isLim_crit hM hN hκ hκM hc
  have h0 : Vs (∅ : V) = ∅ := eq_empty_iff.2 fun z hz => by
    obtain ⟨β, hβ, -⟩ := mem_Vs'.1 hz
    exact notMem_empty _ hβ
  have h : StrongEmb ∅ κ ∅ θ N j := by
    refine ⟨hθ.smallCard hωθ, hκθ, hlim.1, hlim.2, hN, hj.setEmb, hc, ?_, ?_, ?_⟩
    · have h1 := hc.1 ∅ (empty_mem_lim hlim.1)
      rw [← h1, hj.setEmb.mem_iff (ord_mem_Vs hL (empty_mem_lim hL)) hκM]
      exact empty_mem_lim hlim.1
    · rw [h0]; exact fun z hz => (notMem_empty z hz).elim
    · rw [h0]
      exact ext fun z => ⟨fun hz => (notMem_empty z (mem_inter.1 hz).2).elim, fun hz =>
        (notMem_empty z (mem_inter.1 hz).2).elim⟩
  exact h.isMeasurable

/-- **Exercise 3.15**, for both kinds of towers. The proof is that of the hint. The elementary
submodel `X` of `V_η^M` is replaced by its trace on `j(V_{κ+1})`, a set that is closed under `j` on
`V_{κ+1}` and under the image of a Skolem function of `V_{κ+1}`. The set `a` contains only the
`X ≺ V_{κ+1}` with `D ∈ X`. -/
theorem IsSupercompactFor.isSemiProperFor (hs : IsSupercompactFor κ (card (power κ)))
    (hκ : IsCard κ) (ho : ∀ γ, o = some γ → IsCard γ ∧ omega ⊆ γ ∧ γ ∈ κ)
    (hD : Predense (tow o κ) D) : IsSemiProperFor o κ D := by
  by_contra hcon
  have hκO := hκ.1
  -- the embedding
  let l : V := card (power κ)
  have hlO : IsOrd l := (isCard_card _).1
  have hω : omega ∈ κ := (hs.isMeasurable hκO hlO).2.1
  obtain ⟨θ, hθ, hκθ, hlθ⟩ : ∃ θ, IsReg θ ∧ κ ∈ θ ∧ l ∈ θ :=
    ⟨_, isReg_csucc (x := κ ∪ l) (leC_of_subset fun z hz => mem_union.2 (.inl (hκO.trans hz hω))),
      mem_csucc.2 ⟨hκO, leC_of_subset fun z hz => mem_union.2 (.inl hz)⟩,
      mem_csucc.2 ⟨hlO, leC_of_subset fun z hz => mem_union.2 (.inr hz)⟩⟩
  obtain ⟨N, j, h, hl, hf⟩ := hs.exists_strongEmb hκO hω hθ hκθ hlθ
  have := h.isZT
  have hμ := h.card.1.1
  have hW₀ := h.Vsκ_mem
  have hWθ : Vs (succ κ) ∈ Vs θ := Vs_mem_Vs hμ (hμ.2.2 _ h.κ_mem)
  have hWW : Vs κ ⊆ Vs (succ κ) := Vs_mono hκO hκO.succ fun z hz => mem_succ.2 (.inl hz)
  have hD₀ : D ⊆ Vs κ := fun z hz => (mem_tow.1 (hD.1 z hz)).1
  have hγκ : ∀ γ, o = some γ → γ ∈ κ := fun γ hγ => (ho γ hγ).2.2
  have hUD : D ∈ Vs (succ κ) := by rw [Vs_succ hκO]; exact mem_power.2 hD₀
  -- sizes
  have h1 : Vs (succ κ) ≼ᶜ l := by
    rw [Vs_succ hκO]; exact (power_leC h.isInacc.Vs_leC).trans (leC_card _)
  have h2 : Vs κ ≼ᶜ l := (leC_of_subset hWW).trans h1
  have h3 : κ ≼ᶜ l := (leC_of_subset fun z hz => ord_mem_Vs h.lim hz).trans h2
  have h4 : (omega : V) ≼ᶜ l := (leC_of_subset h.omega_sub).trans h3
  -- the stationary set `a` of the bad submodels belongs to `j(V_κ)`
  let a := badSet o κ D
  obtain ⟨ha, haU⟩ := stat_badSet hD₀ hγκ hcon
  have haW : ∀ X, X ∈ a → X ⊆ Vs (succ κ) := fun X hX => haU ▸ subset_sUnion hX
  have hj₀ : Vs κ ⊆ app j (Vs κ) := fun x hx => by
    have h5 := (h.emb.mem_iff (h.mem_of_mem hx) hW₀).2 hx
    rwa [h.app_eq_self hx] at h5
  have hj₁ : Vs (succ κ) ⊆ app j (Vs κ) := fun x hx => by
    rw [Vs_succ hκO, mem_power] at hx
    exact h.mem_app_Vs_of_leC hl hf (Subset.trans hx hj₀) ((leC_of_subset hx).trans h2)
  have hUj : Vs (succ κ) ∈ app j (Vs κ) := h.mem_app_Vs_of_leC hl hf hj₁ h1
  have haj : a ∈ app j (Vs κ) := by
    refine h.mem_app_Vs_of_leC hl hf (fun X hX => h.mem_app_Vs_of_leC hl hf
      (Subset.trans (haW X hX) hj₁) ((leC_of_subset (haW X hX)).trans h1))
      ((leC_Vs_succ_of_small h.lim fun X hX => ⟨haW X hX, (mem_badSet.1 hX).2.1, D,
        (mem_badSet.1 hX).2.2.2.1⟩).trans h1)
  have hγ : ∀ z, z ∈ o.getD ∅ → ∃ γ, o = some γ ∧ o.getD ∅ = γ := fun z hz => by
    cases o with
    | none => exact absurd hz (notMem_empty z)
    | some γ => exact ⟨γ, rfl, rfl⟩
  have hγW : o.getD ∅ ∈ Vs κ := by
    cases o with
    | none => exact ord_mem_Vs h.lim (empty_mem_lim h.lim)
    | some γ => exact ord_mem_Vs h.lim (hγκ γ rfl)
  have hcond : IsCondIn (app j (Vs κ)) omega (o.getD ∅) a (Vs (succ κ)) := by
    refine ⟨haW, fun z hz => mem_sUnion.1 (haU ▸ hz), ?_, fun f _ hfcl => ?_, fun z hz => ?_⟩
    · obtain ⟨X, hX, -⟩ := mem_sUnion.1 (haU.symm ▸ hUD : D ∈ sUnion a)
      have h5 := (mem_badSet.1 hX).2.2.2.1
      exact ⟨X, hX, D, h5, haW X hX D h5⟩
    · have h5 : ∀ {t}, t ∈ FinSeq (Vs (succ κ)) → t ∈ app j (Vs κ) := fun {t} ht => by
        obtain ⟨k, hk, htk⟩ := mem_FinSeq.1 ht
        refine h.mem_app_Vs_of_leC hl hf (fun p hp => ?_) ?_
        · obtain ⟨i, y, hi, hy, rfl⟩ := mem_prod.1 (htk.1 p hp)
          exact h.opair_mem_app_Vs (hj₀ _ (ord_mem_Vs h.lim (h.omega_sub _
            (isOrd_omega.trans hi hk)))) (hj₁ _ hy)
        · refine LeC.trans (leC_of_subset (y := repl k fun i => opair i (app t i)) fun p hp => ?_)
            ((repl_leC k (by prove_def)).trans ((leC_of_subset fun z hz =>
              isOrd_omega.trans hz hk).trans h4))
          obtain ⟨i, y, hi, hy, rfl⟩ := mem_prod.1 (htk.1 p hp)
          rw [(htk.opair_mem_iff hi).1 hp]
          exact mem_repl_of_mem hi (by prove_def)
      have h6 : IsFunc (lam (FinSeq (Vs (succ κ))) (app f)) (FinSeq (Vs (succ κ)))
          (Vs (succ κ)) := (isFn_lam _).isFunc fun t ht => by
        rw [app_lam ht]
        obtain ⟨y, hy, rfl⟩ := hfcl t (h5 ht) (mem_FinSeq.1 ht)
        exact hy
      obtain ⟨X, hX, h7⟩ := (stat_iff.1 ha).2 (lam (FinSeq (Vs (succ κ))) (app f)) (by rwa [haU])
      refine ⟨X, hX, fun t _ ht => ⟨_, ?_, rfl⟩⟩
      have h8 := h7 t (mem_FinSeq.2 ht)
      rwa [app_lam (FinSeq_subset (haW X hX) t (mem_FinSeq.2 ht))] at h8
    · obtain ⟨γ, hoγ, h5⟩ := hγ z hz
      rw [h5] at hz ⊢
      have hγV : γ ⊆ Vs κ := fun x hx => ord_mem_Vs h.lim (hκO.trans hx (hγκ γ hoγ))
      have hγl : γ ≼ᶜ l := (leC_of_subset hγV).trans h2
      intro X hX
      have hXj := Subset.trans (haW X hX) hj₁
      have h6 := (mem_badSet.1 hX).1
      subst hoγ
      have hγj := Subset.trans hγV hj₀
      exact ⟨h.injIn_of_leC hl hf hXj hγj ((leC_of_subset (haW X hX)).trans h1)
        (mem_pkEq.1 h6).2.1, h.injIn_of_leC hl hf hγj hXj hγl (mem_pkEq.1 h6).2.2⟩
  -- the statement `HasTraces` in `N`
  obtain ⟨g, hg, hgE⟩ := remark1_2_mem (M := Vs (succ κ)) (nonempty_iff.2 ⟨_, hWW ∅
    (ord_mem_Vs h.lim (empty_mem_lim h.lim))⟩)
  have hQ := FinSeq_mem_Vs_of hμ h.card.2.1 hWθ
  have hPθ := prod_mem_Vs hμ hWθ hWθ
  have hgθ : g ∈ Vs θ := isTrans_mem_Vs hμ hg.1 (prod_mem_Vs hμ hQ hWθ)
  have hωθ : omega ∈ Vs θ := h.mem_of_mem (ord_mem_Vs h.lim hω)
  have key := (h.emb.d0_iff h.isTrans_Vs h.trans d0_hasTraces
    ![Vs κ, Vs (succ κ), FinSeq (Vs (succ κ)), g, power (prod (Vs (succ κ)) (Vs (succ κ))),
      power (Vs (succ κ)), omega, D, o.getD ∅] (by simp [Fin.forall_fin_succ, hW₀, hWθ, hQ, hgθ,
        power_mem_Vs hμ hPθ, power_mem_Vs hμ hWθ, hωθ, h.mem_of_subset hD₀,
        h.mem_of_mem hγW])).2 (hasTraces_of_predense h.isInacc ho hD hg)
  change HasTraces (app j (Vs κ)) (app j (Vs (succ κ))) (app j (FinSeq (Vs (succ κ)))) (app j g)
    (app j (power (prod (Vs (succ κ)) (Vs (succ κ))))) (app j (power (Vs (succ κ))))
    (app j omega) (app j D) (app j (o.getD ∅)) at key
  rw [h.app_eq_self hγW, h.app_eq_self (ord_mem_Vs h.lim hω)] at key
  obtain ⟨b, hb, h5⟩ := key a haj _ hUj hcond
  -- the restriction of `j` to `V_{κ+1}`
  have hjj : app j (Vs κ) ⊆ app j (Vs (succ κ)) :=
    (h.emb.subset_iff h.isTrans_Vs h.trans hW₀ hWθ).2 hWW
  have hjW : ∀ {x}, x ∈ Vs (succ κ) → app j x ∈ app j (Vs (succ κ)) := fun hx =>
    (h.emb.mem_iff (h.isTrans_Vs _ hWθ _ hx) hWθ).2 hx
  have h6 : lam (Vs (succ κ)) (app j) ⊆ app j (prod (Vs (succ κ)) (Vs (succ κ))) := fun p hp => by
    obtain ⟨x, hx, rfl⟩ := (mem_lam (by prove_def)).1 hp
    exact h.opair_mem_app_prod hWθ hWθ (hjj _ (hj₁ x hx)) (hjW hx)
  have h7 : ∀ {x y}, opair x y ∈ lam (Vs (succ κ)) (app j) ↔ x ∈ Vs (succ κ) ∧ y = app j x :=
    fun {x y} => by
      rw [mem_lam (by prove_def)]
      refine ⟨fun ⟨x', hx', h2⟩ => ?_, fun h2 => ⟨x, h2.1, by rw [h2.2]⟩⟩
      obtain ⟨rfl, rfl⟩ := opair_inj.1 h2
      exact ⟨hx', rfl⟩
  obtain ⟨B, hB, hBa, hBb, hbB, hBg, hBj⟩ := h5 _ (h.mem_app_power hPθ (h.mem_of_leC hf
    (Subset.trans h6 (h.trans _ (h.app_mem hPθ))) (LeC.trans (leC_of_subset fun p hp => by
      obtain ⟨x, hx, rfl⟩ := (mem_lam (by prove_def)).1 hp
      exact mem_repl_of_mem (F := fun x => opair x (app j x)) hx (by prove_def))
      ((repl_leC (Vs (succ κ)) (by prove_def)).trans h1))) h6)
    fun x _ y _ y' _ h8 h9 => (h7.1 h8).2.trans (h7.1 h9).2.symm
  rw [hasTrace_iff, haU] at hBa
  obtain ⟨-, hXκ, hXe, hDX, hX⟩ := mem_badSet.1 hBa
  refine hX (h.mem_sp hD₀ hg hgE hXκ hXe hDX (h.trans _ (h.app_mem (power_mem_Vs hμ hWθ)) _ hB)
    (h.subset_of_mem_power hWθ hB) (fun t ht htB => ?_) (fun x hx => ?_)
    (fun y hy hyV => mem_inter.2 ⟨hy, hWW y hyV⟩) ⟨b, hb, hbB, hasTrace_iff.1 hBb⟩)
  · obtain ⟨y, hy, h8⟩ := hBg t ht htB
    exact h8 ▸ hy
  · obtain ⟨hxB, hxW⟩ := mem_inter.1 hx
    exact hBj x hxB _ (hjW hxW) (h7.2 ⟨hxW, rfl⟩)

end Larson2012
