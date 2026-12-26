module

public import Larson2012.Basic.Forcing.MaximalPrinciple
public import Larson2012.Basic.Forcing.UniformEvaluation
public import Larson2012.Wellfoundedness.CapturingChains

/-!
# Elementary submodels of a generic extension

Let `G` be a generic filter on a partial order `ℙ` of `V`. An elementary submodel `Y` of a level of
`V` that contains enough parameters gives the elementary submodel `{τ_G : τ ∈ Y}` of a level of
`V[G]`. If `Y` contains only countably many names for the elements of `V_μ`, then the trace of
`{τ_G : τ ∈ Y}` on the `V_μ` of `V[G]` is countable (`exists_isElemSub_ext`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

section Defs

variable {V : Type u} [L.Structure V] [IsZF V]

/-- The sequence of the values of a sequence `s` of names, for the set `g` of conditions. -/
noncomputable def evSeq (g s : V) : V := lam (dom s) fun k => ev g (app s k)

@[defn] protected theorem DT.evSeq {n : ℕ} {f h : (Fin n → V) → V} (hf : DT f) (hh : DT h) :
    DT fun c => evSeq (f c) (h c) := by unfold Larson2012.evSeq; prove_def

@[defnu] protected theorem UT.evSeq {n : ℕ} {f h : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : UT f)
    (hh : UT h) : UT fun A c => evSeq (f A c) (h A c) := by unfold Larson2012.evSeq; prove_up

/-- The set `y` belongs to `V_θ`, and it is the value of `F` at the sequence of the values of the
names `s(k)`, if that value belongs to `V_θ`. -/
def IsValueAt (y θ F g s : V) : Prop :=
  y ∈ Vs θ ∧ (app F (evSeq g s) ∈ Vs θ → y = app F (evSeq g s))

@[defnu] protected theorem UP.isValueAt {n : ℕ} {f₁ f₂ f₃ f₄ f₅ : ∀ A : ZModel.{u}, (Fin n → A) → A}
    (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) (h₄ : UT f₄) (h₅ : UT f₅) :
    UP fun A c => IsValueAt (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) (f₅ A c) := by
  unfold IsValueAt; prove_up

/-- The name that consists of the pairs `(c, p)` of a name `c ∈ nmL P γ`, for some `γ < β`, and a
condition `p` that forces `c` to be an element of `a`. -/
noncomputable def cutN (P R β a : V) : V := nm (sep (prod (bigU β (nmL P)) P) fun z =>
  ∃ c p, z = opair c p ∧ FMem P R p c a)

@[defn] protected theorem DT.cutN {n : ℕ} {f₁ f₂ f₃ f₄ : (Fin n → V) → V} (h₁ : DT f₁)
    (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) :
    DT fun c => cutN (f₁ c) (f₂ c) (f₃ c) (f₄ c) := by unfold Larson2012.cutN; prove_def

end Defs

variable {V : Type u} [L.Structure V] [IsZFC V]

theorem cutN_mem (P R β a : V) : cutN P R β a ∈ nmL P β :=
  mem_nmL.2 ⟨_, fun _ hz => ((mem_sep).1 hz).1, rfl⟩

/-- If the value of the name `a` has rank less than `β`, then `cutN P R β a` has the same value. -/
theorem val_cutN {ℙ : ForcingNotion V} (G : Generic ℙ) {β a : V} (hβ : IsOrd β)
    (ha : G.val a ∈ Vs (G.chkEmb β)) : G.val (cutN ℙ.P ℙ.R β a) = G.val a := by
  refine ext fun y => ?_
  rw [cutN, G.mem_val_nm]
  constructor
  · rintro ⟨c, p, hp, h, rfl⟩
    obtain ⟨-, c', p', h1, h2⟩ := (mem_sep).1 h
    obtain ⟨rfl, rfl⟩ := opair_inj.1 h1
    exact G.val_mem_val.2 ⟨_, hp, h2⟩
  · intro hy
    obtain ⟨γ', hγ', h1⟩ := mem_Vs'.1 ha
    obtain ⟨γ, hγ, rfl⟩ := G.chkEmb.mem_map.1 hγ'
    obtain ⟨c, hc, rfl⟩ := G.exists_mem_nmL (hβ.mem hγ) (h1 y hy)
    obtain ⟨p, hp, h⟩ := G.val_mem_val.1 hy
    exact ⟨c, p, hp, (mem_sep).2 ⟨opair_mem_prod.2 ⟨(mem_bigU).2 ⟨γ, hγ, hc⟩, G.mem_P hp⟩, c, p,
      rfl, h⟩, rfl⟩

/-- That `c` is forced to be a name for the value of the function named by `f` is definable. -/
theorem dp_isValueAt [Countable V] (ℙ : ForcingNotion V) (θ f : V) : DP fun c : Fin 3 → V =>
    c 2 ∈ ℙ.P ∧ ∀ H : Generic ℙ, c 2 ∈ H →
      IsValueAt (H.val (c 1)) (H.chkEmb θ) (H.val f) H.gen (H.chkEmb (c 0)) :=
  have hQ : UP.{u} fun A (c : Fin 5 → A) => IsValueAt (c 0) (c 1) (c 2) (c 3) (c 4) := by prove_up
  (hQ.forced ℙ).subst (t := ![fun c : Fin 3 → V => c 2, fun c => c 1, fun _ => chk θ, fun _ => f,
    fun _ => genN ℙ.P, fun c => chk (c 0)]) fun i => by
      fin_cases i
      exacts [.var 2, .var 1, .const _, .const _, .const _, .chk (.var 0)]

/-- **A function on names.** For a function `F` on the finite sequences of elements of `V_θ` in the
extension there is a function `H` of the ground model on the finite sequences of names in `nmL P θ`
such that the value of the name `H(s)` is the value of `F` at the sequence of the values of `s`. By
the maximal principle one name has this property in every generic extension. -/
theorem exists_name_fun [Countable V] {ℙ : ForcingNotion V} (G : Generic ℙ) {θ : V} (hθ : IsLim θ)
    (F : G.Ext) (hF : IsFunc F (FinSeq (Vs (G.chkEmb θ))) (Vs (G.chkEmb θ))) :
    ∃ H, IsFunc H (FinSeq (nmL ℙ.P θ)) (nmL ℙ.P θ) ∧ ∀ s, s ∈ FinSeq (nmL ℙ.P θ) →
      evSeq G.gen (G.chkEmb s) ∈ FinSeq (Vs (G.chkEmb θ)) →
        G.val (app H s) = app F (evSeq G.gen (G.chkEmb s)) := by
  obtain ⟨f, rfl⟩ := G.val_surjective F
  have hK : ∀ {n : ℕ} {e g h : (Fin n → V) → V}, DT e → DT g → DT h → DP fun c => h c ∈ ℙ.P ∧
      ∀ H : Generic ℙ, h c ∈ H →
        IsValueAt (H.val (g c)) (H.chkEmb θ) (H.val f) H.gen (H.chkEmb (e c)) := fun hf hg hh =>
    ((dp_isValueAt ℙ θ f).subst (t := ![_, _, _]) fun i => by fin_cases i <;> assumption)
  obtain ⟨H, hH, h1⟩ := exists_fn (R := fun s c => c ∈ nmL ℙ.P θ ∧ ∀ q, q ∈ ℙ.P → q ∈ ℙ.P ∧
    ∀ H : Generic ℙ, q ∈ H → IsValueAt (H.val c) (H.chkEmb θ) (H.val f) H.gen (H.chkEmb s))
    (FinSeq (nmL ℙ.P θ)) (fun s _ => by
      obtain ⟨a, ha⟩ := exists_name_forall ℙ
        (Q := fun A (c : Fin 5 → A) => IsValueAt (c 0) (c 1) (c 2) (c 3) (c 4)) (by prove_up)
        ![chk θ, f, genN ℙ.P, chk s] fun H => by
          by_cases h : app (H.val f) (evSeq H.gen (H.chkEmb s)) ∈ Vs (H.chkEmb θ)
          · exact ⟨_, h, fun _ => rfl⟩
          · exact ⟨∅, ord_mem_Vs (H.chkEmb.isLim_iff.2 hθ) (H.chkEmb.map_empty ▸
              H.chkEmb.mem_iff.2 (empty_mem_lim hθ)), fun h' => (h h').elim⟩
      refine ⟨_, cutN_mem ℙ.P ℙ.R θ a, fun q hq => ⟨hq, fun H _ => ?_⟩⟩
      have h2 : IsValueAt (H.val a) (H.chkEmb θ) (H.val f) H.gen (H.chkEmb s) := ha H
      rwa [val_cutN H hθ.1 h2.1])
    (.and (by prove_def) (.all (.imp (by prove_def)
      (hK (by prove_def) (by prove_def) (by prove_def)))))
  obtain ⟨q, hq⟩ := G.exists_mem
  refine ⟨H, hH.isFunc fun s hs => (h1 s hs).1, fun s hs hs' => ?_⟩
  exact (((h1 s hs).2 q (G.mem_P hq)).2 G hq).2 (hF.app_mem hs')

/-- **Elementary submodels of an extension.** Let `N_μ = nmL P μ` be the set of the names for the
elements of `V_μ`. Suppose that every parameter `q` of the ground model belongs to an elementary
submodel `Y` of some `V_l` such that `Y ∩ N_μ` is countable and `|Y ∩ α| = |α|`. Then every
parameter `p ∈ V_θ` of the extension, for a limit ordinal `θ ≥ α`, belongs to an elementary submodel
`X` of the `V_θ` of the extension such that `X ∩ V_μ` is countable and `|X ∩ α| = |α|`.

The set `X` consists of the values in `V_θ` of the names in `Y ∩ N_θ`, for a set `Y` that contains
the function on names that `exists_name_fun` gives for a Skolem function of `V_θ`. A name in `Y` for
an element of `V_μ` has the same value as a name in `Y ∩ N_μ`. The hypothesis is about the set `N_μ`
of names and not about the `V_μ` of the ground model, because `X` can contain elements of that `V_μ`
that are not in `Y`. -/
theorem exists_isElemSub_ext [Countable V] {ℙ : ForcingNotion V} (G : Generic ℙ) {α θ μ : V}
    {p : G.Ext} (hθ : IsLim θ) (hαθ : α ⊆ θ) (hμ : IsOrd μ) (hp : p ∈ Vs (G.chkEmb θ))
    (hY : ∀ q : V, ∃ l Y, IsLim l ∧ omega ∈ l ∧ IsElemSub Y (Vs l) ∧ q ∈ Y ∧
      Y ∩ nmL ℙ.P μ ≼ᶜ omega ∧ α ≼ᶜ Y ∩ α) :
    ∃ X, IsElemSub X (Vs (G.chkEmb θ)) ∧ p ∈ X ∧ X ∩ Vs (G.chkEmb μ) ≼ᶜ omega ∧
      G.chkEmb α ≼ᶜ X ∩ G.chkEmb α := by
  let i := G.chkEmb
  let N := nmL ℙ.P θ
  obtain ⟨F₁, hF₁, h1⟩ := remark1_2_mem (nonempty_iff.2 ⟨p, hp⟩)
  obtain ⟨F₂, hF₂, h2⟩ := exists_closedSeq_const hp
  obtain ⟨F, hF, h3⟩ := exists_closedSeq_and hF₁ hF₂
  obtain ⟨H, hH, h4⟩ := exists_name_fun G hθ F hF
  let r := lam N (cutN ℙ.P ℙ.R μ)
  let k := lam α fun ξ => cutN ℙ.P ℙ.R θ (chk ξ)
  obtain ⟨l, Y, hl, hωl, hY, hqY, hYμ, hYα⟩ := hY (opair H (opair r k))
  obtain ⟨hHY, h5⟩ := hY.of_opair_mem hl hqY
  obtain ⟨hrY, hkY⟩ := hY.of_opair_mem hl h5
  have happ : ∀ {e x}, e ∈ Y → x ∈ Y → app e x ∈ Y := fun {e x} he hx =>
    hY.app_mem_of_defF hl (F := fun x => app e x) (by prove_in) hx
  have hev : ∀ c, ev G.gen (i c) = G.val c := G.ev_gen
  let X := repl (i (Y ∩ N)) (ev G.gen) ∩ Vs (i θ)
  have hX : ∀ {y}, y ∈ X ↔ (∃ c, c ∈ Y ∧ c ∈ N ∧ y = G.val c) ∧ y ∈ Vs (i θ) := fun {y} => by
    rw [mem_inter, mem_repl (by prove_def), i.exists_mem]
    simp only [mem_inter, hev, and_assoc]
  have hcl : ClosedSeq F X := fun t ht => by
    obtain ⟨n, hn, ht'⟩ := mem_FinSeq.1 ht
    obtain ⟨s', hs', h6⟩ := exists_fn (R := fun j c => c ∈ i (Y ∩ N) ∧ app t j = ev G.gen c) n
      fun j hj => by
        obtain ⟨⟨c, h7, h8, h9⟩, -⟩ := hX.1 (ht'.app_mem hj)
        exact ⟨i c, i.mem_iff.2 (mem_inter.2 ⟨h7, h8⟩), h9.trans (hev c).symm⟩
    have h7 : s' ∈ i (FinSeq (Y ∩ N)) := by
      rw [i.map_FinSeq]
      exact mem_FinSeq.2 ⟨n, hn, hs'.isFunc fun j hj => (h6 j hj).1⟩
    obtain ⟨s, hs, rfl⟩ := i.mem_map.1 h7
    have h8 : evSeq G.gen (i s) = t := by
      have h9 : IsFn (evSeq G.gen (i s)) n := by
        have h10 : IsFn (evSeq G.gen (i s)) (dom (i s)) := isFn_lam _
        rwa [hs'.dom_eq] at h10
      refine h9.ext ht'.isFn fun j hj => ?_
      rw [evSeq, app_lam (hs'.dom_eq.symm ▸ hj), (h6 j hj).2]
    have h9 : t ∈ FinSeq (Vs (i θ)) := FinSeq_subset (fun z hz => (mem_inter.1 hz).2) t ht
    have hsN := FinSeq_subset (fun z hz => (mem_inter.1 hz).2) s hs
    have hsY := FinSeq_subset (fun z hz => (mem_inter.1 hz).1) s hs
    refine hX.2 ⟨⟨app H s, happ hHY (hY.finSeq_mem hl hωl hsY), hH.app_mem hsN, ?_⟩, hF.app_mem h9⟩
    rw [h4 s hsN (h8.symm ▸ h9), h8]
  have hXθ : X ⊆ Vs (i θ) := fun z hz => (mem_inter.1 hz).2
  obtain ⟨h6, h7⟩ := h3 X hXθ hcl
  refine ⟨X, h1 X hXθ h6, h2 X h7, ?_, ?_⟩
  · refine (leC_of_subset (y := repl (i (Y ∩ nmL ℙ.P μ)) (ev G.gen)) fun y hy => ?_).trans
      ((repl_leC _ (by prove_def)).trans (i.map_omega ▸ i.leC hYμ))
    obtain ⟨hy, hyμ⟩ := mem_inter.1 hy
    obtain ⟨⟨c, hc, hcN, rfl⟩, -⟩ := hX.1 hy
    refine (mem_repl (by prove_def)).2 ⟨i (cutN ℙ.P ℙ.R μ c), i.mem_iff.2 (mem_inter.2 ⟨?_,
      cutN_mem _ _ _ _⟩), ?_⟩
    · have h8 := happ hrY hc
      rwa [app_lam hcN] at h8
    · rw [hev, val_cutN G hμ hyμ]
  · refine (i.leC hYα).trans (leC_of_subset fun y hy => ?_)
    obtain ⟨ξ, hξ, rfl⟩ := i.mem_map.1 hy
    obtain ⟨hξY, hξα⟩ := mem_inter.1 hξ
    have h8 : i ξ ∈ Vs (i θ) := ord_mem_Vs (i.isLim_iff.2 hθ) (i.mem_iff.2 (hαθ ξ hξα))
    refine mem_inter.2 ⟨hX.2 ⟨⟨cutN ℙ.P ℙ.R θ (chk ξ), ?_, cutN_mem _ _ _ _,
      (val_cutN G hθ.1 h8).symm⟩, h8⟩, i.mem_iff.2 hξα⟩
    have h9 := happ hkY hξY
    rwa [app_lam hξα] at h9

end Larson2012
