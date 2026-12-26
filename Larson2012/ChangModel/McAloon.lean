module

public import Larson2012.ChangModel.Defs
public import Larson2012.ForcingApplications.BooleanAlgebras
public import Larson2012.Basic.Forcing.MaximalPrinciple
public import Larson2012.Basic.SetTheory.Bijections

/-!
# McAloon's theorem (Section 6, 6.3 and 6.4)

Let `ℙ` be an atomless partial order that makes itself countable. The proof follows the hint of
Exercise 6.3: a tree of maximal antichains of `ℙ`, each of size `|ℙ|`, decides the values of a name
for an enumeration of the generic filter. The tree is a dense copy of `Col(ω, ℙ)`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] {ℙ : ForcingNotion V}

/-! ### Antichains below a condition -/

/-- The values of `F` on `X` are pairwise incompatible conditions below `p`. -/
def IncFam (ℙ : ForcingNotion V) (X p F : V) : Prop :=
  (∀ x, x ∈ X → Le ℙ.P ℙ.R (app F x) p) ∧
    ∀ x y, x ∈ X → y ∈ X → x ≠ y → ¬ Comp ℙ (app F x) (app F y)

@[defn] protected theorem DP.incFam {n : ℕ} {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g)
    (hh : DT h) : DP fun c => IncFam ℙ (f c) (g c) (h c) := by
  unfold Larson2012.IncFam; prove_def

theorem Comp.symm {p q : V} (h : Comp ℙ p q) : Comp ℙ q p :=
  let ⟨r, h1, h2⟩ := h; ⟨r, h2, h1⟩

theorem Comp.mono {p q p' q' : V} (h : Comp ℙ p q) (hp : Le ℙ.P ℙ.R p p') (hq : Le ℙ.P ℙ.R q q') :
    Comp ℙ p' q' :=
  let ⟨r, h1, h2⟩ := h; ⟨r, ℙ.isPoset.trans h1 hp, ℙ.isPoset.trans h2 hq⟩

theorem Comp.exists_gen [Countable V] {p q : V} (h : Comp ℙ p q) :
    ∃ G : Generic ℙ, p ∈ G ∧ q ∈ G := by
  obtain ⟨r, h1, h2⟩ := h
  obtain ⟨G, hG⟩ := exists_generic ℙ h1.1
  exact ⟨G, G.up hG h1, G.up hG h2⟩

/-- That a condition forces a uniformly definable relation of three names is definable. -/
theorem dP_forced₃ [Countable V] (ℙ : ForcingNotion V) {Q : ∀ M : ZModel.{u}, M → M → M → Prop}
    (hQ : UP.{u} fun M (c : Fin 3 → M) => Q M (c 0) (c 1) (c 2)) {n : ℕ}
    {f g h k : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) (hk : DT k) :
    DP fun c => f c ∈ ℙ.P ∧ ∀ H : Generic ℙ, f c ∈ H →
      Q ⟨H.Ext⟩ (H.val (g c)) (H.val (h c)) (H.val (k c)) :=
  (hQ.forced ℙ).subst (t := ![f, g, h, k]) fun i => by fin_cases i <;> assumption

theorem IncFam.reindex {X Y p F g : V} (h : IncFam ℙ Y p F) (hg : IsInj g X Y) :
    IncFam ℙ X p (lam X fun x => app F (app g x)) := by
  have h1 : ∀ x, x ∈ X → app (lam X fun x => app F (app g x)) x = app F (app g x) :=
    fun x hx => app_lam hx
  refine ⟨fun x hx => ?_, fun x y hx hy hxy => ?_⟩
  · rw [h1 x hx]; exact h.1 _ (hg.1.app_mem hx)
  · rw [h1 x hx, h1 y hy]
    exact h.2 _ _ (hg.1.app_mem hx) (hg.1.app_mem hy) fun e => hxy (hg.2 x y hx hy e)

theorem IncFam.leC {X p F : V} (h : IncFam ℙ X p F) : X ≼ᶜ ℙ.P :=
  leC_of (F := app F) (fun x hx => (h.1 x hx).1) fun x y hx hy e => by
    by_contra hxy
    refine h.2 x y hx hy hxy ⟨app F x, ℙ.isPoset.refl (h.1 x hx).1, ?_⟩
    rw [← e]; exact ℙ.isPoset.refl (h.1 x hx).1

/-- An atomless partial order has infinite antichains below each condition. -/
theorem Atomless.exists_incFam_omega (ha : Atomless ℙ) {p : V} (hp : p ∈ ℙ.P) :
    ∃ F, IncFam ℙ omega p F := by
  obtain ⟨c, -, hc⟩ := exists_fn (R := fun p z => Le ℙ.P ℙ.R (pfst z) p ∧ Le ℙ.P ℙ.R (psnd z) p ∧
      ¬ Comp ℙ (pfst z) (psnd z)) ℙ.P (fun p hp => by
    obtain ⟨q, r, h⟩ := ha p hp
    exact ⟨opair q r, by simpa using h⟩) (by prove_def)
  obtain ⟨s, -, h0, hs⟩ := exists_rec_omega p (T := fun _ x => psnd (app c x)) (by prove_def)
  have h1 : ∀ n, n ∈ (omega : V) → app s n ∈ ℙ.P := fun n hn => by
    refine omega_induction (P := fun n => app s n ∈ ℙ.P) (by prove_def) (h0 ▸ hp)
      (fun n hn ih => ?_) hn
    rw [hs n hn]; exact (hc _ ih).2.1.1
  have h2 : ∀ n, n ∈ (omega : V) → ∀ m, m ∈ succ n → Le ℙ.P ℙ.R (app s n) (app s m) :=
    fun n hn => by
    refine omega_induction (P := fun n => ∀ m, m ∈ succ n → Le ℙ.P ℙ.R (app s n) (app s m))
      (by prove_def) (fun m hm => ?_) (fun n hn ih m hm => ?_) hn
    · rcases mem_succ.1 hm with h | rfl
      · exact (notMem_empty _ h).elim
      · exact ℙ.isPoset.refl (h1 _ empty_mem_omega)
    · rcases mem_succ.1 hm with h | rfl
      · refine ℙ.isPoset.trans ?_ (ih m h)
        rw [hs n hn]; exact (hc _ (h1 n hn)).2.1
      · exact ℙ.isPoset.refl (h1 _ (succ_mem_omega hn))
  have h3 : ∀ n, n ∈ (omega : V) →
      app (lam omega fun n => pfst (app c (app s n))) n = pfst (app c (app s n)) :=
    fun n hn => app_lam hn
  have h4 : ∀ n m, n ∈ m → m ∈ (omega : V) →
      ¬ Comp ℙ (pfst (app c (app s n))) (pfst (app c (app s m))) := fun n m hnm hm h => by
    have hn := isOrd_omega.trans hnm hm
    refine (hc _ (h1 n hn)).2.2 (h.mono (ℙ.isPoset.refl (hc _ (h1 n hn)).1.1) ?_)
    refine ℙ.isPoset.trans (hc _ (h1 m hm)).1 ?_
    rw [← hs n hn]
    refine h2 m hm _ (mem_succ.2 ?_)
    have h5 := (isOrd_of_mem_omega (succ_mem_omega hn)).subset_iff (isOrd_of_mem_omega hm)
    refine h5.1 fun z hz => ?_
    rcases mem_succ.1 hz with h | rfl
    · exact (isOrd_of_mem_omega hm).trans h hnm
    · exact hnm
  refine ⟨lam omega fun n => pfst (app c (app s n)), fun n hn => ?_, fun n m hn hm hnm => ?_⟩
  · rw [h3 n hn]
    refine ℙ.isPoset.trans (hc _ (h1 n hn)).1 ?_
    rw [← h0]
    refine h2 n hn ∅ ?_
    rcases omega_cases hn with rfl | ⟨k, hk, rfl⟩
    · simp
    · exact ((isOrd_empty).mem_succ_iff (isOrd_of_mem_omega (succ_mem_omega hk))).2
        fun z hz => (notMem_empty z hz).elim
  · rw [h3 n hn, h3 m hm]
    rcases (isOrd_of_mem_omega hn).trichotomy (isOrd_of_mem_omega hm) with h | h | h
    · exact h4 n m h hm
    · exact (hnm h).elim
    · exact fun h' => h4 m n h hn h'.symm

/-- If forcing with `ℙ` makes the uncountable regular cardinal `l` countable, then `ℙ` has
antichains of size `l` below each condition. -/
theorem exists_incFam_reg [Countable V] {l : V} (hl : IsReg l) (hω : omega ∈ l)
    (hc : ∀ H : Generic ℙ, H.chkEmb l ≼ᶜ omega) {p : V} (hp : p ∈ ℙ.P) :
    ∃ F, IncFam ℙ l p F := by
  obtain ⟨H, hH⟩ := exists_generic ℙ hp
  obtain ⟨i, hi⟩ := hc H
  obtain ⟨a, rfl⟩ := H.val_surjective i
  have u1 : UP.{u} fun _ (c : Fin 2 → _) => IsInj (c 0) (c 1) omega := by prove_up
  have u2 : UP.{u} fun _ (c : Fin 3 → _) => app (c 0) (c 1) = c 2 := by prove_up
  obtain ⟨p₀, hp₀, h1⟩ := u1.exists_forced H ![a, chk l] hi
  obtain ⟨p₁, hp₁, h2, h3⟩ := H.dir hH hp₀
  have h1' : ∀ K : Generic ℙ, p₁ ∈ K → IsInj (K.val a) (K.chkEmb l) omega := fun K hK =>
    h1 K (K.up hK h3)
  obtain ⟨f, -, hf⟩ := exists_fn (R := fun ξ z => Le ℙ.P ℙ.R (pfst z) p₁ ∧ psnd z ∈ (omega : V) ∧
      (pfst z ∈ ℙ.P ∧ ∀ K : Generic ℙ, pfst z ∈ K →
        app (K.val a) (K.chkEmb ξ) = K.chkEmb (psnd z))) l (fun ξ hξ => by
    obtain ⟨K, hK⟩ := exists_generic ℙ (H.mem_P hp₁)
    have h4 := (h1' K hK).1.app_mem (K.chkEmb.mem_iff.2 hξ)
    rw [← K.chkEmb.map_omega] at h4
    obtain ⟨n, hn, h5⟩ := K.chkEmb.mem_map.1 h4
    obtain ⟨q, hq, h6⟩ := u2.exists_forced K ![a, chk ξ, chk n] h5
    obtain ⟨r, -, h7, h8⟩ := K.dir hK hq
    exact ⟨opair r n, by simpa using ⟨h7, hn, h7.1, fun M hM => h6 M (M.up hM h8)⟩⟩) (by
    refine .and (by prove_def) (.and (by prove_def) ?_)
    exact dP_forced₃ ℙ (Q := fun _ x y z => app x y = z) u2 (by prove_def) (by prove_def)
      (by prove_def) (by prove_def))
  -- `l` conditions decide the same value
  obtain ⟨n, hn, h4⟩ : ∃ n, n ∈ (omega : V) ∧ ∀ β, β ∈ l → ∃ ξ, ξ ∈ l ∧ psnd (app f ξ) = n ∧
      β ⊆ ξ := by
    by_contra h4
    push Not at h4
    obtain ⟨b, hb, hb'⟩ := exists_fn_ord (R := fun n β => β ∈ l ∧
        ∀ ξ, ξ ∈ l → psnd (app f ξ) = n → ¬ β ⊆ ξ) omega (fun n hn => by
      obtain ⟨β, hβ, h5⟩ := h4 n hn
      exact ⟨β, hl.1.1.mem hβ, hβ, h5⟩) (by prove_def)
    obtain ⟨β, hβ, h5⟩ := hl.2 omega hω b (hb.isFunc fun n hn => (hb' n hn).2.1.1)
    obtain ⟨-, h6, -⟩ := hf β hβ
    exact (hb' _ h6).2.1.2 β hβ rfl ((hl.1.1.mem hβ).1 _ (h5 _ h6))
  let S := sep l fun ξ => psnd (app f ξ) = n
  have hS : ∀ ξ, ξ ∈ S ↔ ξ ∈ l ∧ psnd (app f ξ) = n := fun ξ => mem_sep
  have h5 : l ≼ᶜ S := by
    have h6 := cof_subset_ot (S := S) hl.1.1 (fun ξ hξ => ((hS ξ).1 hξ).1) fun β hβ => by
      obtain ⟨ξ, h7, h8, h9⟩ := h4 β hβ
      exact ⟨ξ, (hS ξ).2 ⟨h7, h8⟩, h9⟩
    rw [hl.cof_eq] at h6
    exact (leC_of_subset h6).trans (ot_leC fun ξ hξ => hl.1.1.mem ((hS ξ).1 hξ).1)
  obtain ⟨g, hg, hg'⟩ := h5
  have h6 : ∀ ξ, ξ ∈ l → app (lam l fun ξ => pfst (app f (app g ξ))) ξ = pfst (app f (app g ξ)) :=
    fun ξ hξ => app_lam hξ
  refine ⟨lam l fun ξ => pfst (app f (app g ξ)), fun ξ hξ => ?_, fun ξ η hξ hη hne h7 => ?_⟩
  · rw [h6 ξ hξ]
    exact ℙ.isPoset.trans (hf _ ((hS _).1 (hg.app_mem hξ)).1).1 h2
  · rw [h6 ξ hξ, h6 η hη] at h7
    obtain ⟨K, h8, h9⟩ := h7.exists_gen
    obtain ⟨h10, h11⟩ := (hS _).1 (hg.app_mem hξ)
    obtain ⟨h12, h13⟩ := (hS _).1 (hg.app_mem hη)
    have e1 := (hf _ h10).2.2.2 K h8
    have e2 := (hf _ h12).2.2.2 K h9
    rw [h11] at e1
    rw [h13, ← e1] at e2
    have h14 := (h1' K (K.up h8 (hf _ h10).1)).2 _ _ (K.chkEmb.mem_iff.2 h12)
      (K.chkEmb.mem_iff.2 h10) e2
    exact hne (hg' _ _ hξ hη (K.chkEmb.inj h14).symm)

/-- **Exercise 6.3**, the size of the antichains. If `ℙ` is atomless and makes itself countable,
then it has antichains of size `|ℙ|` below each condition. For a singular cardinal `|ℙ|`, take an
antichain whose size is the cofinality of `|ℙ|`, and below its elements antichains of regular
sizes that are cofinal in `|ℙ|`. -/
theorem exists_incFam_card [Countable V] (ha : Atomless ℙ)
    (hc : ∀ H : Generic ℙ, H.chkEmb ℙ.P ≼ᶜ omega) {p : V} (hp : p ∈ ℙ.P) :
    ∃ F, IncFam ℙ ℙ.P p F := by
  have hω : omega ≼ᶜ ℙ.P := let ⟨F, hF⟩ := ha.exists_incFam_omega hp; hF.leC
  -- antichains of regular size
  have h1 : ∀ l, IsReg l → l ≼ᶜ ℙ.P → ∀ p, p ∈ ℙ.P → ∃ F, IncFam ℙ l p F := fun l hl hlP p hp => by
    rcases isOrd_omega.trichotomy hl.1.1 with h | rfl | h
    · refine exists_incFam_reg hl h (fun H => ?_) hp
      obtain ⟨g, hg⟩ := hlP
      exact LeC.trans ⟨H.chkEmb g, H.chkEmb.isInj_iff.2 hg⟩ (hc H)
    · exact ha.exists_incFam_omega hp
    · refine (mem_irrefl l (omega_induction (P := fun n => n ∈ l) (by prove_def) ?_
        (fun n _ => hl.1.2.2 n) h)).elim
      obtain ⟨β, hβ⟩ := hl.1.2.1
      exact isOrd_empty.mem_of_subset_of_mem hl.1.1 (fun z hz => (notMem_empty z hz).elim) hβ
  obtain ⟨hκ, h2, h3⟩ := card_spec ℙ.P
  set κ := card ℙ.P
  have hωκ : omega ⊆ κ := omega_subset_card hω
  have hκl := hκ.isLim hωκ
  suffices h : ∃ F, IncFam ℙ κ p F by
    obtain ⟨F, hF⟩ := h
    obtain ⟨g, hg⟩ := h2
    exact ⟨_, hF.reindex hg⟩
  by_cases hr : IsReg κ
  · exact h1 κ hr h3 p hp
  -- the singular case
  have h4 := isReg_cof hκl
  have h5 : cof κ ∈ κ := (h4.1.1).mem_of_subset hκ.1 (cof_subset hκ.1) fun h =>
    hr ((isReg_iff_cof hκl).2 h)
  have h6 : omega ∈ κ := (isOrd_omega).mem_of_subset_of_mem hκ.1 (omega_subset_cof hκl) h5
  obtain ⟨f, hf, hf'⟩ := exists_cofinal hκ.1
  obtain ⟨A, hA⟩ := h1 _ h4 ((leC_of_subset (hκ.1.1 _ h5)).trans h3) p hp
  let l : V → V := fun ξ => csucc (app f ξ ∪ omega)
  have h7 : ∀ ξ, ξ ∈ cof κ → app f ξ ∪ omega ∈ κ := fun ξ hξ =>
    hκ.1.union_mem (hf.app_mem hξ) h6
  obtain ⟨B, -, hB⟩ := exists_fn (R := fun ξ F => IncFam ℙ (l ξ) (app A ξ) F) (cof κ)
    (fun ξ hξ => h1 _ (isReg_csucc (leC_of_subset fun z hz => mem_union.2 (.inr hz)))
      ((leC_of_subset (hκ.csucc_subset (h7 ξ hξ))).trans h3) _ (hA.1 ξ hξ).1)
    (by simp only [l]; prove_def)
  obtain ⟨s, -, hs⟩ := exists_fn (R := fun η ξ => ξ ∈ cof κ ∧ η ∈ l ξ) κ (fun η hη => by
    obtain ⟨ξ, hξ, h8⟩ := hf' η hη
    exact ⟨ξ, hξ, mem_csucc.2 ⟨hκ.1.mem hη, leC_of_subset fun z hz =>
      mem_union.2 (.inl (h8 z hz))⟩⟩) (by simp only [l]; prove_def)
  have h8 : ∀ η, η ∈ κ → app (lam κ fun η => app (app B (app s η)) η) η =
      app (app B (app s η)) η := fun η hη => app_lam hη
  refine ⟨lam κ fun η => app (app B (app s η)) η, fun η hη => ?_, fun η ζ hη hζ hne h => ?_⟩
  · rw [h8 η hη]
    obtain ⟨h9, h10⟩ := hs η hη
    exact ℙ.isPoset.trans ((hB _ h9).1 η h10) (hA.1 _ h9)
  · rw [h8 η hη, h8 ζ hζ] at h
    obtain ⟨h9, h10⟩ := hs η hη
    obtain ⟨h11, h12⟩ := hs ζ hζ
    by_cases e : app s η = app s ζ
    · rw [← e] at h h12
      exact (hB _ h9).2 η ζ h10 h12 hne h
    · exact hA.2 _ _ h9 h11 e (h.mono ((hB _ h9).1 η h10) ((hB _ h11).1 ζ h12))

end Larson2012
