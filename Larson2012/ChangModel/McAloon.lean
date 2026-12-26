module

public import Larson2012.ChangModel.Defs
public import Larson2012.ForcingApplications.Equivalence
public import Larson2012.Basic.Forcing.MaximalPrinciple
public import Larson2012.Basic.SetTheory.Bijections
public import SetModel.Forcing.Prikry

/-!
# McAloon's theorem (Section 6, 6.3 and 6.4)

Let `ℙ` be an atomless partial order that makes itself countable. The proof follows the hint of
Exercise 6.3: a tree of maximal antichains, each of size `|ℙ|`, decides the values of a name for an
enumeration of the generic filter. The tree is a dense copy of `Col(ω, ℙ)` in the regular open
algebra of `ℙ`.

Departure from the paper: the tree consists of regular open sets, not of conditions, because the
last step of the hint, `π(a) ≤ p`, needs a separative partial order. For example, let `ℙ` be the set
of the pairs `(s, i)` of a finite sequence `s` of zeros and ones and `i < 2`, with `(s, i) ≤ (t, j)`
if `t ⊆ s` and `j ≤ i`. The conditions `(s, 0)` and `(s, 1)` belong to the same generic filters, so
that all antichains of the hint can consist of conditions `(s, 0)`, and none of these is below
`(∅, 1)`. The hint also does not say why there are antichains of size `|ℙ|` below each condition:
for an uncountable regular size they exist because `ℙ` makes it countable (`exists_incFam_reg`), and
for a singular size they are unions of antichains of smaller sizes along the cofinality
(`exists_incFam_card`).

* `mcAloon`: Exercise 6.3. `mcAloon_false_of_atoms`: it fails for a partial order with atoms.
* `forcEquiv_of_countable`: two countable atomless partial orders are forcing equivalent.
* `remark6_4_step`: the absorption of small partial orders by `Col(ω, γ)`, for an ordinal `γ`.
* `prod_levyCol_forcEquiv`: Remark 6.4, the absorption of small partial orders by `Col(ω, <κ)`.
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

/-! ### The tree of antichains -/

theorem mem_roCone {p q : V} : q ∈ roCone ℙ p ↔ q ∈ ℙ.P ∧
    ∀ r, Le ℙ.P ℙ.R r q → ∃ t, Le ℙ.P ℙ.R t r ∧ Le ℙ.P ℙ.R t p := by
  rw [roCone, mem_sep]

theorem self_mem_roCone {p : V} (hp : p ∈ ℙ.P) : p ∈ roCone ℙ p :=
  mem_roCone.2 ⟨hp, fun r hr => ⟨r, ℙ.isPoset.refl hr.1, hr⟩⟩

theorem roCone_mem {p : V} (hp : p ∈ ℙ.P) : roCone ℙ p ∈ (roF ℙ).P := by
  have h := (isDenseEmb_ro ℙ).func.app_mem hp
  rwa [app_lam hp] at h

/-- The regular open set given by a condition of the regular open set `U` is contained in `U`. -/
theorem roCone_subset {p U : V} (hU : U ∈ roB ℙ) (hp : p ∈ U) : roCone ℙ p ⊆ U := fun q hq => by
  obtain ⟨h1, h2⟩ := mem_roCone.1 hq
  refine ((mem_roB.1 hU).2 q h1).1 fun r hr => ?_
  obtain ⟨t, h3, h4⟩ := h2 r hr
  exact ⟨t, h3, mem_of_le_ro hU hp h4⟩

/-- The values of `F` on `X` are a maximal antichain in the regular open set `U`, and they have the
property `D`. -/
def LevelOn (ℙ : ForcingNotion V) (D : V → Prop) (X U F : V) : Prop :=
  (∀ x, x ∈ X → app F x ∈ U ∧ D (app F x)) ∧
    (∀ x y, x ∈ X → y ∈ X → x ≠ y → ¬ Comp ℙ (app F x) (app F y)) ∧
      ∀ q, q ∈ U → ∃ x, x ∈ X ∧ Comp ℙ q (app F x)

/-- **Exercise 6.3**, one level of the tree. If `ℙ` has antichains of size `|ℙ| = |X|` below each
condition and `D` is dense, then a nonempty regular open set `U` has a maximal antichain of elements
of `D` that is indexed by `X`. -/
theorem exists_levelOn {X U : V} (hX : X ≼ᶜ ℙ.P) (hX' : ℙ.P ≼ᶜ X)
    (ha : ∀ p, p ∈ ℙ.P → ∃ F, IncFam ℙ ℙ.P p F) {D : V → Prop}
    (hd : ∀ p, p ∈ ℙ.P → ∃ q, Le ℙ.P ℙ.R q p ∧ D q) (hU : U ∈ roB ℙ) (hU' : ∃ p, p ∈ U)
    (hD : DP fun c : Fin 1 → V => D (c 0) := by prove_def) : ∃ F, LevelOn ℙ D X U F := by
  have hD' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DP fun c => D (f c) :=
    fun hf => DP.comp₁ hD hf
  have hUP := (mem_roB.1 hU).1
  obtain ⟨p, hp⟩ := hU'
  obtain ⟨F₀, hF₀⟩ := ha p (hUP p hp)
  obtain ⟨F₁, -, hF₁⟩ := exists_fn (R := fun x q => Le ℙ.P ℙ.R q (app F₀ x) ∧ D q) ℙ.P
    (fun x hx => hd _ (hF₀.1 x hx).1) (by prove_def)
  have h1 : IncFam ℙ ℙ.P p F₁ := ⟨fun x hx => ℙ.isPoset.trans (hF₁ x hx).1 (hF₀.1 x hx),
    fun x y hx hy hxy h => hF₀.2 x y hx hy hxy (h.mono (hF₁ x hx).1 (hF₁ y hy).1)⟩
  have h2 : ∀ x, x ∈ ℙ.P → app F₁ x ∈ sep U D := fun x hx =>
    (mem_sep hD).2 ⟨mem_of_le_ro hU hp (h1.1 x hx), (hF₁ x hx).2⟩
  obtain ⟨A, h3, h4, h5, h6⟩ := exists_maximal_family (E := sep U D) (A₀ := repl ℙ.P (app F₁))
    (R := fun a b => ¬ Comp ℙ a b) (fun z hz => by
      obtain ⟨x, hx, rfl⟩ := (mem_repl).1 hz
      exact h2 x hx) (fun a b ha hb hab => by
      obtain ⟨x, hx, rfl⟩ := (mem_repl).1 ha
      obtain ⟨y, hy, rfl⟩ := (mem_repl).1 hb
      exact h1.2 x y hx hy fun e => hab (e ▸ rfl)) (fun a b h h' => h h'.symm) (by prove_def)
  have h7 : ∀ a, a ∈ A → a ∈ U ∧ D a := fun a ha => (mem_sep hD).1 (h4 a ha)
  obtain ⟨F, hF, hF'⟩ := exists_bij (hX.trans (LeC.trans (leC_of (F := app F₁)
      (fun x hx => h3 _ (mem_repl_of_mem hx)) fun x y hx hy e => by
        by_contra hxy
        refine h1.2 x y hx hy hxy ⟨app F₁ x, ℙ.isPoset.refl (h1.1 x hx).1, ?_⟩
        rw [← e]; exact ℙ.isPoset.refl (h1.1 x hx).1) (.refl A)))
    ((leC_of_subset fun a ha => hUP a (h7 a ha).1).trans hX')
  refine ⟨F, fun x hx => h7 _ (hF.1.app_mem hx), fun x y hx hy hxy =>
    h5 _ _ (hF.1.app_mem hx) (hF.1.app_mem hy) fun e => hxy (hF.2 x y hx hy e), fun q hq => ?_⟩
  obtain ⟨d, hdq, hd'⟩ := hd q (hUP q hq)
  rcases h6 d ((mem_sep hD).2 ⟨mem_of_le_ro hU hq hdq, hd'⟩) with h | ⟨a, ha, h⟩
  · obtain ⟨x, hx, h8⟩ := hF' d h
    exact ⟨x, hx, d, hdq, by rw [h8]; exact ℙ.isPoset.refl hdq.1⟩
  · obtain ⟨x, hx, rfl⟩ := hF' a ha
    exact ⟨x, hx, (not_not.1 h).symm.mono (ℙ.isPoset.trans (ℙ.isPoset.refl hdq.1) hdq)
      (ℙ.isPoset.refl (hUP _ (h7 _ ha).1))⟩

/-- `e` is a tree of regular open sets indexed by the finite sequences of elements of `X`. The set
of the empty sequence is `ℙ`, and the sets of the one-step extensions of `s` are given by a maximal
antichain in the set of `s`, whose elements have the property `D (dom s)`. -/
structure IsAntiTree (ℙ : ForcingNotion V) (D : V → V → Prop) (X e : V) : Prop where
  func : IsFunc e (FinSeq X) (roF ℙ).P
  root : app e ∅ = ℙ.P
  cone : ∀ s x, s ∈ FinSeq X → x ∈ X → ∃ q, q ∈ app e s ∧ D (dom s) q ∧
    app e (snoc s x) = roCone ℙ q
  disj : ∀ s x y q, s ∈ FinSeq X → x ∈ X → y ∈ X → q ∈ app e (snoc s x) → q ∈ app e (snoc s y) →
    x = y
  dense : ∀ s q, s ∈ FinSeq X → q ∈ app e s → ∃ x r, x ∈ X ∧ Le ℙ.P ℙ.R r q ∧
    r ∈ app e (snoc s x)

/-- The recursion that gives the tree of antichains. -/
theorem exists_isAntiTree {X : V} {D : V → V → Prop}
    (hl : ∀ n U, n ∈ (omega : V) → U ∈ (roF ℙ).P → ∃ F, LevelOn ℙ (D n) X U F)
    (hD : DP fun c : Fin 2 → V => D (c 0) (c 1) := by prove_def) :
    ∃ e, IsAntiTree ℙ D X e := by
  have hD' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => D (f c) (g c) :=
    fun hf hg => DP.comp₂ hD hf hg
  obtain ⟨C, -, hC⟩ := exists_fn (R := fun z F => LevelOn ℙ (D (pfst z)) X (psnd z) F)
    (prod omega (roF ℙ).P) (fun z hz => by
      obtain ⟨n, U, hn, hU, rfl⟩ := mem_prod.1 hz
      simpa using hl n U hn hU) (by unfold LevelOn; prove_def)
  have hC' : ∀ n U, n ∈ (omega : V) → U ∈ (roF ℙ).P → LevelOn ℙ (D n) X U (app C (opair n U)) :=
    fun n U hn hU => by simpa using hC _ (opair_mem_prod.2 ⟨hn, hU⟩)
  let E : V → V → V := fun s k =>
    natRec ℙ.P (fun k U => roCone ℙ (app (app C (opair k U)) (app s k))) k
  have hE0 : ∀ s, E s ∅ = ℙ.P := fun s => natRec_empty (by prove_def)
  have hEs : ∀ s {k}, k ∈ (omega : V) →
      E s (succ k) = roCone ℙ (app (app C (opair k (E s k))) (app s k)) :=
    fun s k hk => natRec_succ (by prove_def) hk
  have hP : ℙ.P ∈ (roF ℙ).P := mem_cbaP_ro.2 ⟨mem_roB.2 ⟨Subset.refl _, fun p hp =>
    iff_of_true (fun q hq => ⟨q, ℙ.isPoset.refl hq.1, hq.1⟩) hp⟩, ℙ.isPoset.1⟩
  have hsub : ∀ {k d : V}, succ k ⊆ d → k ⊆ d ∧ k ∈ d :=
    fun h => ⟨fun z hz => h z (mem_succ.2 (.inl hz)), h _ (by simp)⟩
  have hEm : ∀ s, s ∈ FinSeq X → ∀ k, k ∈ (omega : V) → k ⊆ dom s → E s k ∈ (roF ℙ).P :=
    fun s hs k hk => by
    refine omega_induction (P := fun k => k ⊆ dom s → E s k ∈ (roF ℙ).P) (by prove_def)
      (fun _ => by rw [hE0]; exact hP) (fun k hk ih h => ?_) hk
    rw [hEs s hk]
    have h1 := ih (hsub h).1
    exact roCone_mem ((mem_roB.1 (mem_cbaP_ro.1 h1).1).1 _
      ((hC' k _ hk h1).1 _ ((mem_FinSeq_dom hs).2.app_mem (hsub h).2)).1)
  have hEn : ∀ s x, s ∈ FinSeq X → x ∈ X → ∀ k, k ∈ (omega : V) → k ⊆ dom s →
      E (snoc s x) k = E s k := fun s x hs hx k hk => by
    refine omega_induction (P := fun k => k ⊆ dom s → E (snoc s x) k = E s k) (by prove_def)
      (fun _ => by rw [hE0, hE0]) (fun k hk ih h => ?_) hk
    rw [hEs _ hk, hEs _ hk, ih (hsub h).1,
      app_snoc_of_mem (mem_FinSeq_dom hs).2 hx (hsub h).2]
  let e : V := lam (FinSeq X) fun s => E s (dom s)
  have he : ∀ s, s ∈ FinSeq X → app e s = E s (dom s) := fun s hs => app_lam hs
  have hem : ∀ s, s ∈ FinSeq X → app e s ∈ (roF ℙ).P := fun s hs => by
    rw [he s hs]; exact hEm s hs _ (mem_FinSeq_dom hs).1 (Subset.refl _)
  have hen : ∀ s x, s ∈ FinSeq X → x ∈ X →
      app e (snoc s x) = roCone ℙ (app (app C (opair (dom s) (app e s))) x) := fun s x hs hx => by
    have h1 := mem_FinSeq_dom hs
    rw [he _ (snoc_mem_FinSeq hs hx), he s hs, dom_snoc hs hx, hEs _ h1.1,
      hEn s x hs hx _ h1.1 (Subset.refl _), app_snoc_last h1.2 hx]
  have hL : ∀ s, s ∈ FinSeq X → LevelOn ℙ (D (dom s)) X (app e s)
      (app C (opair (dom s) (app e s))) := fun s hs => hC' _ _ (mem_FinSeq_dom hs).1 (hem s hs)
  refine ⟨e, ⟨(isFn_lam _).isFunc hem, ?_, fun s x hs hx => ?_, fun s x y q hs hx hy h1 h2 => ?_,
    fun s q hs hq => ?_⟩⟩
  · rw [he _ (empty_mem_FinSeq X), dom_empty, hE0]
  · obtain ⟨h1, h2⟩ := (hL s hs).1 x hx
    exact ⟨_, h1, h2, hen s x hs hx⟩
  · rw [hen s x hs hx] at h1
    rw [hen s y hs hy] at h2
    by_contra hxy
    obtain ⟨h3, h4⟩ := mem_roCone.1 h1
    obtain ⟨t, h5, h6⟩ := h4 q (ℙ.isPoset.refl h3)
    obtain ⟨t', h7, h8⟩ := (mem_roCone.1 h2).2 t h5
    exact (hL s hs).2.1 x y hx hy hxy ⟨t', ℙ.isPoset.trans h7 h6, h8⟩
  · obtain ⟨x, hx, r, h1, h2⟩ := (hL s hs).2.2 q hq
    have h3 := (mem_roB.1 (mem_cbaP_ro.1 (roCone_mem (ℙ := ℙ) h2.2.1)).1)
    refine ⟨x, r, hx, h1, ?_⟩
    rw [hen s x hs hx]
    exact mem_roCone.2 ⟨h2.1, fun t ht => ⟨t, ℙ.isPoset.refl ht.1, ℙ.isPoset.trans ht h2⟩⟩

namespace IsAntiTree

variable {D : V → V → Prop} {X e : V} (h : IsAntiTree ℙ D X e)
include h

theorem mem_ro {s : V} (hs : s ∈ FinSeq X) : app e s ∈ roB ℙ :=
  (mem_cbaP_ro.1 (h.func.app_mem hs)).1

theorem snoc_subset {s x : V} (hs : s ∈ FinSeq X) (hx : x ∈ X) : app e (snoc s x) ⊆ app e s := by
  obtain ⟨q, hq, -, h1⟩ := h.cone s x hs hx
  rw [h1]; exact roCone_subset (h.mem_ro hs) hq

/-- The sets of the tree decrease along the extension of finite sequences. -/
theorem anti {s t : V} (hs : s ∈ FinSeq X) (ht : t ∈ FinSeq X) (hst : s ⊆ t) :
    app e t ⊆ app e s :=
  FinSeq_induction_above (P := fun t => app e t ⊆ app e s) hs (Subset.refl _)
    (fun _ _ hs' _ hd ih => Subset.trans (h.snoc_subset hs' hd) ih) ht hst (by prove_def)

/-- Two sequences of the same length whose sets intersect are equal. -/
theorem eq_of_mem {n : V} (hn : n ∈ (omega : V)) : ∀ s t q, s ∈ FinSeq X → t ∈ FinSeq X →
    dom s = n → dom t = n → q ∈ app e s → q ∈ app e t → s = t := by
  refine omega_induction (P := fun n => ∀ s t q, s ∈ FinSeq X → t ∈ FinSeq X →
    dom s = n → dom t = n → q ∈ app e s → q ∈ app e t → s = t) (by prove_def)
    (fun s t q hs ht h1 h2 _ _ => ?_) (fun n hn ih s t q hs ht h1 h2 hq hq' => ?_) hn
  · have h3 := (mem_FinSeq_dom hs).2
    have h4 := (mem_FinSeq_dom ht).2
    rw [h1] at h3
    rw [h2] at h4
    exact h3.ext h4 fun a ha => (notMem_empty a ha).elim
  · have hn' : n ∈ succ n := by simp
    have key : ∀ s, s ∈ FinSeq X → dom s = succ n → rst s n ∈ FinSeq X ∧ dom (rst s n) = n ∧
        app s n ∈ X ∧ s = snoc (rst s n) (app s n) := fun s hs h1 => by
      have h3 := rst_mem_FinSeq_of_subset hs hn (fun z hz => h1 ▸ mem_succ.2 (.inl hz))
      refine ⟨h3.1, h3.2, (mem_FinSeq_dom hs).2.app_mem (h1 ▸ hn'), ?_⟩
      rw [snoc_rst_of_mem hs (h1 ▸ hn'), ← h1, (mem_FinSeq_dom hs).2.rst_self]
    obtain ⟨h3, h4, h5, h6⟩ := key s hs h1
    obtain ⟨h7, h8, h9, h10⟩ := key t ht h2
    rw [h6] at hq
    rw [h10] at hq'
    have h11 := ih _ _ q h3 h7 h4 h8 (h.snoc_subset h3 h5 q hq) (h.snoc_subset h7 h9 q hq')
    rw [← h11] at hq' h10
    rw [h6, h10, h.disj _ _ _ q h3 h5 h9 hq hq']

/-- The sets of the sequences of length `n` have a dense union. -/
theorem exists_len {n : V} (hn : n ∈ (omega : V)) : ∀ p, p ∈ ℙ.P →
    ∃ s r, s ∈ FinSeq X ∧ dom s = n ∧ Le ℙ.P ℙ.R r p ∧ r ∈ app e s := by
  refine omega_induction (P := fun n => ∀ p, p ∈ ℙ.P →
    ∃ s r, s ∈ FinSeq X ∧ dom s = n ∧ Le ℙ.P ℙ.R r p ∧ r ∈ app e s) (by prove_def)
    (fun p hp => ⟨∅, p, empty_mem_FinSeq X, dom_empty, ℙ.isPoset.refl hp, h.root ▸ hp⟩)
    (fun n _ ih p hp => ?_) hn
  obtain ⟨s, r, h1, h2, h3, h4⟩ := ih p hp
  obtain ⟨x, r', h5, h6, h7⟩ := h.dense s r h1 h4
  exact ⟨_, r', snoc_mem_FinSeq h1 h5, by rw [dom_snoc h1 h5, h2], ℙ.isPoset.trans h6 h3, h7⟩

/-- If the properties `D n` decide the conditions, then the tree is a dense copy of `Col(ω, X)` in
the regular open algebra of `ℙ`. -/
theorem isDenseEmb (hD : ∀ p, p ∈ ℙ.P → ∃ n r, n ∈ (omega : V) ∧ Le ℙ.P ℙ.R r p ∧
    ∀ q, q ∈ ℙ.P → D n q → Comp ℙ q r → q ∈ roCone ℙ p) : IsDenseEmb (colSeq X) (roF ℙ) e := by
  have hle' : ∀ {s t}, s ∈ FinSeq X → t ∈ FinSeq X → app e s ⊆ app e t →
      Le (roF ℙ).P (roF ℙ).R (app e s) (app e t) := fun hs ht hst =>
    le_cbaR.2 ⟨h.func.app_mem hs, h.func.app_mem ht, le_roR.2 ⟨h.mem_ro hs, h.mem_ro ht, hst⟩⟩
  refine ⟨h.func, fun s t hst => ?_, fun s t hs ht ⟨U, hU1, hU2⟩ => ?_, fun U hU => ?_⟩
  · obtain ⟨hs, ht, h1⟩ := le_colSeq.1 hst
    exact hle' hs ht (h.anti ht hs h1)
  · obtain ⟨q, hq⟩ := (mem_cbaP_ro.1 (le_cbaR.1 hU1).1).2
    have h1 := (le_roR.1 (le_cbaR.1 hU1).2.2).2.2 q hq
    have h2 := (le_roR.1 (le_cbaR.1 hU2).2.2).2.2 q hq
    have key : ∀ s t, s ∈ FinSeq X → t ∈ FinSeq X → q ∈ app e s → q ∈ app e t →
        dom s ⊆ dom t → s ⊆ t := fun s t hs ht h1 h2 h3 => by
      have h4 := (mem_FinSeq_dom hs).1
      have h5 := rst_mem_FinSeq_of_subset ht h4 h3
      rw [h.eq_of_mem h4 s _ q hs h5.1 rfl h5.2 h1 (h.anti h5.1 ht (rst_subset_self _ _) q h2)]
      exact rst_subset_self _ _
    have h3 := isOrd_of_mem_omega (mem_FinSeq_dom hs).1
    have h4 := isOrd_of_mem_omega (mem_FinSeq_dom ht).1
    rcases h3.mem_or_subset h4 with h5 | h5
    · exact ⟨t, le_colSeq.2 ⟨ht, hs, key s t hs ht h1 h2 (h4.1 _ h5)⟩,
        le_colSeq.2 ⟨ht, ht, Subset.refl _⟩⟩
    · exact ⟨s, le_colSeq.2 ⟨hs, hs, Subset.refl _⟩, le_colSeq.2 ⟨hs, ht, key t s ht hs h2 h1 h5⟩⟩
  · obtain ⟨h1, p, hp⟩ := mem_cbaP_ro.1 hU
    obtain ⟨n, r, hn, hr, h2⟩ := hD p ((mem_roB.1 h1).1 p hp)
    obtain ⟨s, r', h3, h4, h5, h6⟩ := h.exists_len (succ_mem_omega hn) r hr.1
    have h7 := rst_mem_FinSeq_of_subset h3 hn (fun z hz => h4 ▸ mem_succ.2 (.inl hz))
    have h8 : n ∈ dom s := h4 ▸ by simp
    have h9 : s = snoc (rst s n) (app s n) := by
      rw [snoc_rst_of_mem h3 h8, ← h4, (mem_FinSeq_dom h3).2.rst_self]
    obtain ⟨q, h10, h11, h12⟩ := h.cone _ _ h7.1 ((mem_FinSeq_dom h3).2.app_mem h8)
    rw [← h9] at h12
    rw [h7.2] at h11
    have h13 : app e s ⊆ U := by
      rw [h12] at h6 ⊢
      obtain ⟨t, h14, h15⟩ := (mem_roCone.1 h6).2 r' (ℙ.isPoset.refl h5.1)
      exact Subset.trans (roCone_subset (mem_cbaP_ro.1 (roCone_mem hr.2.1)).1
        (h2 q h15.2.1 h11 ⟨t, h15, ℙ.isPoset.trans h14 h5⟩)) (roCone_subset h1 hp)
    exact ⟨s, h3, le_cbaR.2 ⟨h.func.app_mem h3, hU, le_roR.2 ⟨h.mem_ro h3, h1, h13⟩⟩⟩

end IsAntiTree

/-- **Exercise 6.3** (`ex:6.3`, McAloon), with an index set `X` of the size of `ℙ`: if `ℙ` is
atomless and makes itself countable, then `Col(ω, X)` has a dense embedding in the regular open
algebra of `ℙ`. -/
theorem exists_isDenseEmb_colSeq [Countable V] (ha : Atomless ℙ)
    (hc : ∀ H : Generic ℙ, H.chkEmb ℙ.P ≼ᶜ omega) {X : V} (hX : X ≼ᶜ ℙ.P) (hX' : ℙ.P ≼ᶜ X) :
    ∃ e, IsDenseEmb (colSeq X) (roF ℙ) e := by
  -- a name for an enumeration of the generic filter
  obtain ⟨τ, hτ⟩ := exists_name_forall ℙ (n := 1) (Q := fun M c => IsFn (c 0) omega ∧
      ∀ y, y ∈ c 1 ↔ ∃ n, n ∈ (omega : M) ∧ app (c 0) n = y) (by prove_up) ![genN ℙ.P]
    (fun H => by
      obtain ⟨p, hp⟩ := H.exists_mem
      obtain ⟨f, hf, h1, h2⟩ := exists_enum_omega (H.val (chk p)) ((leC_of_subset fun y hy => by
        obtain ⟨q, hq, rfl⟩ := H.mem_gen.1 hy
        exact H.chkEmb.mem_iff.2 (H.mem_P hq)).trans (hc H) : H.gen ≼ᶜ omega)
      refine ⟨f, hf, fun y => ⟨h2 y, ?_⟩⟩
      rintro ⟨n, hn, rfl⟩
      rcases h1 n hn with h | h
      · exact h
      · exact h ▸ H.chk_mem_gen.2 hp)
  have hτ1 : ∀ (H : Generic ℙ) p, p ∈ H → ∃ n, n ∈ (omega : V) ∧
      app (H.val τ) (H.val (chk n)) = H.val (chk p) := fun H p hp => by
    obtain ⟨n, hn, h1⟩ := ((hτ H).2 _).1 (H.chk_mem_gen.2 hp)
    obtain ⟨m, hm, rfl⟩ := H.chkEmb.mem_map.1 (H.chkEmb.map_omega ▸ hn)
    exact ⟨m, hm, h1⟩
  have hτ2 : ∀ (H : Generic ℙ) n, n ∈ (omega : V) → ∃ p, p ∈ H ∧
      app (H.val τ) (H.val (chk n)) = H.val (chk p) := fun H n hn => by
    have h1 : H.chkEmb n ∈ (omega : H.Ext) := by
      rw [← H.chkEmb.map_omega]; exact H.chkEmb.mem_iff.2 hn
    exact H.mem_gen.1 (((hτ H).2 _).2 ⟨_, h1, rfl⟩)
  have u : UP.{u} fun _ (c : Fin 3 → _) => app (c 0) (c 1) = c 2 := by prove_up
  let F : V → V → V → Prop := fun q n y => q ∈ ℙ.P ∧
    ∀ H : Generic ℙ, q ∈ H → app (H.val τ) (H.val (chk n)) = H.val (chk y)
  have hF : ∀ {n : ℕ} {f g h : (Fin n → V) → V}, DT f → DT g → DT h →
      DP fun c => F (f c) (g c) (h c) := fun hf hg hh =>
    dP_forced₃ ℙ (Q := fun _ x y z => app x y = z) u hf (.const _) (by prove_def) (by prove_def)
  -- the conditions that decide the values of the enumeration
  let D : V → V → Prop := fun n q => ∃ y, F q n y
  have hD : ∀ n, n ∈ (omega : V) → ∀ p, p ∈ ℙ.P → ∃ q, Le ℙ.P ℙ.R q p ∧ D n q := fun n hn p hp => by
    obtain ⟨H, hH⟩ := exists_generic ℙ hp
    obtain ⟨y, -, h1⟩ := hτ2 H n hn
    obtain ⟨q, hq, h2⟩ := u.exists_forced H ![τ, chk n, chk y] h1
    obtain ⟨r, -, h3, h4⟩ := H.dir hH hq
    exact ⟨r, h3, y, h3.1, fun K hK => h2 K (K.up hK h4)⟩
  obtain ⟨e, he⟩ := exists_isAntiTree (ℙ := ℙ) (X := X) (D := D) (fun n U hn hU =>
    exists_levelOn hX hX' (fun p hp => exists_incFam_card ha hc hp) (hD n hn)
      (mem_cbaP_ro.1 hU).1 (mem_cbaP_ro.1 hU).2 (by simp only [D]; prove_def))
    (by simp only [D]; prove_def)
  refine ⟨e, he.isDenseEmb fun p hp => ?_⟩
  obtain ⟨H, hH⟩ := exists_generic ℙ hp
  obtain ⟨n, hn, h1⟩ := hτ1 H p hH
  obtain ⟨r₀, hr₀, h2⟩ := u.exists_forced H ![τ, chk n, chk p] h1
  obtain ⟨r, -, h3, h4⟩ := H.dir hH hr₀
  refine ⟨n, r, hn, h3, fun q hq ⟨y, _, h5⟩ h6 => ?_⟩
  obtain ⟨K, hK, hK'⟩ := h6.exists_gen
  have h7 := (h5 K hK).symm.trans (h2 K (K.up hK' h4))
  obtain rfl : y = p := K.chkEmb.inj h7
  refine mem_roCone.2 ⟨hq, fun t ht => ?_⟩
  obtain ⟨M, hM⟩ := exists_generic ℙ ht.1
  obtain ⟨z, hz, h8⟩ := hτ2 M n hn
  obtain rfl : z = y := M.chkEmb.inj (h8.symm.trans (h5 M (M.up hM ht)))
  obtain ⟨t', -, h9⟩ := M.dir hM hz
  exact ⟨t', h9⟩

/-- **Exercise 6.3** (`ex:6.3`, McAloon). If `ℙ` is an atomless partial order such that forcing with
`ℙ` makes `ℙ` countable, then `ℙ` is forcing equivalent to `Col(ω, ℙ)`.

Departure from the paper: the tree consists of regular open sets, not of conditions, because the
last step of the hint, `π(a) ≤ p`, needs a separative partial order. The module docstring has an
example, and says where the antichains of size `|ℙ|` come from. -/
theorem mcAloon [Countable V] (ha : Atomless ℙ)
    (hc : ∀ H : Generic ℙ, H.chkEmb ℙ.P ≼ᶜ omega) : ForcEquiv ℙ (colSeq ℙ.P) :=
  let ⟨e, he⟩ := exists_isDenseEmb_colSeq ha hc (.refl _) (.refl _)
  ⟨roF ℙ, _, e, isDenseEmb_ro ℙ, he⟩

/-- **Exercise 6.3** (`ex:6.3`) as printed is false: for a partial order `ℙ` that consists of two
incompatible conditions, `Col(ω, ℙ)` adds a real, and `ℙ` adds nothing. -/
theorem mcAloon_false_of_atoms [Countable V] : ∃ ℙ : ForcingNotion V,
    (∀ H : Generic ℙ, H.chkEmb ℙ.P ≼ᶜ omega) ∧ ¬ ForcEquiv ℙ (colSeq ℙ.P) := by
  let A : V := upair ∅ (succ ∅)
  let R : V := sep (prod A A) fun w => pfst w = psnd w
  have hR : ∀ {p q}, Le A R p q ↔ p ∈ A ∧ q ∈ A ∧ p = q := fun {p q} =>
    le_sep_iff (P := A) (Q := fun p q => p = q) (by prove_def)
  let ℙ : ForcingNotion V := ⟨A, R, ⟨∅, by simp [A]⟩, fun p hp => hR.2 ⟨hp, hp, rfl⟩,
    fun p q r h1 h2 => hR.2 ⟨(hR.1 h1).1, (hR.1 h2).2.1, (hR.1 h1).2.2.trans (hR.1 h2).2.2⟩⟩
  have h0 : (∅ : V) ∈ ℙ.P := by simp [ℙ, A]
  have h1 : succ (∅ : V) ∈ ℙ.P := by simp [ℙ, A]
  refine ⟨ℙ, fun H => ?_, fun ⟨𝔹, e, f, he, hf⟩ => ?_⟩
  · refine leC_of_subset ?_
    rw [← H.chkEmb.map_omega, H.chkEmb.subset_iff]
    intro z hz
    rcases mem_upair.1 hz with rfl | rfl
    · exact empty_mem_omega
    · exact succ_mem_omega empty_mem_omega
  -- a condition of `𝔹` below `e ∅` that is given by `Col(ω, ℙ)` lies above `e ∅`
  have key : ∀ s, s ∈ FinSeq ℙ.P → Le 𝔹.P 𝔹.R (app f s) (app e ∅) →
      Le 𝔹.P 𝔹.R (app e ∅) (app f s) := fun s hs h2 => by
    obtain ⟨p, hp, h3⟩ := he.dense _ h2.1
    obtain ⟨r, h4, h5⟩ := he.comp p ∅ hp h0 ⟨_, 𝔹.isPoset.refl h3.1, 𝔹.isPoset.trans h3 h2⟩
    rwa [← (hR.1 h4).2.2, (hR.1 h5).2.2] at h3
  obtain ⟨s, hs, h2⟩ := hf.dense _ (he.func.app_mem h0)
  have h3 : ∀ x, x ∈ ℙ.P → Le 𝔹.P 𝔹.R (app e ∅) (app f (snoc s x)) := fun x hx =>
    key _ (snoc_mem_FinSeq hs hx) (𝔹.isPoset.trans (hf.mono _ _ (le_colSeq.2
      ⟨snoc_mem_FinSeq hs hx, hs, subset_snoc s x⟩)) h2)
  obtain ⟨t, h4, h5⟩ := hf.comp _ _ (snoc_mem_FinSeq hs h0) (snoc_mem_FinSeq hs h1)
    ⟨app e ∅, h3 _ h0, h3 _ h1⟩
  obtain ⟨ht, -, h6⟩ := le_colSeq.1 h4
  obtain ⟨-, -, h7⟩ := le_colSeq.1 h5
  have h8 := mem_FinSeq_dom hs
  have h9 := (mem_FinSeq_dom ht).2
  have h10 : opair (dom s) ∅ ∈ t := h6 _ ((opair_mem_snoc h8.2).2 (.inr ⟨rfl, rfl⟩))
  have h11 : opair (dom s) (succ ∅) ∈ t := h7 _ ((opair_mem_snoc h8.2).2 (.inr ⟨rfl, rfl⟩))
  have h12 := (opair_mem_prod.1 (h9.1 _ h10)).1
  exact succ_ne_empty ∅ (((h9.opair_mem_iff h12).1 h11).trans ((h9.opair_mem_iff h12).1 h10).symm)

/-! ### Absorption by the Levy collapse -/

section Absorption

variable [Countable V] {X γ I κ : V}

omit [Countable V] in
/-- The one-step extensions of a finite sequence by different elements are incompatible in
`Col(ω, X)`. -/
theorem eq_of_comp_snoc {s x y : V} (hs : s ∈ FinSeq X)
    (h : Comp (colSeq X) (snoc s x) (snoc s y)) : x = y := by
  obtain ⟨t, h1, h2⟩ := h
  obtain ⟨ht, -, h3⟩ := le_colSeq.1 h1
  obtain ⟨-, -, h4⟩ := le_colSeq.1 h2
  have h5 := (mem_FinSeq_dom hs).2
  have h6 := (mem_FinSeq_dom ht).2
  have h7 : opair (dom s) x ∈ t := h3 _ ((opair_mem_snoc h5).2 (.inr ⟨rfl, rfl⟩))
  have h8 : opair (dom s) y ∈ t := h4 _ ((opair_mem_snoc h5).2 (.inr ⟨rfl, rfl⟩))
  have h9 := (opair_mem_prod.1 (h6.1 _ h7)).1
  exact ((h6.opair_mem_iff h9).1 h7).trans ((h6.opair_mem_iff h9).1 h8).symm

omit [Countable V] in
/-- `Col(ω, X)` is atomless if `X` has more than one element. -/
theorem atomless_colSeq {x y : V} (hx : x ∈ X) (hy : y ∈ X) (hxy : x ≠ y) : Atomless (colSeq X) :=
  fun s hs => ⟨snoc s x, snoc s y, le_colSeq.2 ⟨snoc_mem_FinSeq hs hx, hs, subset_snoc s x⟩,
    le_colSeq.2 ⟨snoc_mem_FinSeq hs hy, hs, subset_snoc s y⟩, fun h => hxy (eq_of_comp_snoc hs h)⟩

omit [Countable V] in
/-- `Col(ω, <μ)` is atomless for `μ > 2`: two conditions can have different values at a pair
`(2, m)`. -/
theorem atomless_levyCol (hκ : IsOrd κ) (h2 : succ (succ ∅) ∈ κ) :
    Atomless (levyCol κ) := fun p hp => by
  obtain ⟨m, hm⟩ := Descent.exists_isGap hp (succ (succ ∅))
  have key : ∀ v, v ∈ succ (succ (∅ : V)) → _ := fun v hv =>
    insert_mem_colP hp h2 hm.1 hv (hκ.trans hv h2) hm.2.1
  have h0 := key ∅ (by simp)
  have h1 := key (succ ∅) (by simp)
  refine ⟨_, _, le_colR.2 ⟨h0, hp, fun z hz => mem_union.2 (.inl hz)⟩,
    le_colR.2 ⟨h1, hp, fun z hz => mem_union.2 (.inl hz)⟩, fun ⟨r, h3, h4⟩ => ?_⟩
  obtain ⟨hr, -, h5⟩ := le_colR.1 h3
  obtain ⟨-, -, h6⟩ := le_colR.1 h4
  exact succ_ne_empty ∅ ((mem_colP.1 hr).2.1 (opair (succ (succ ∅)) m) _ _
    (h6 _ (mem_union.2 (.inr (by simp)))) (h5 _ (mem_union.2 (.inr (by simp)))))

omit [Countable V] in
theorem Atomless.prodF {ℚ : ForcingNotion V} (h : Atomless ℚ) (ℙ : ForcingNotion V) :
    Atomless (prodF ℙ ℚ) := fun z hz => by
  obtain ⟨p, q, hp, hq, rfl⟩ := mem_prod.1 hz
  obtain ⟨r, s, h1, h2, h3⟩ := h q hq
  exact ⟨opair p r, opair p s, le_prodF.2 ⟨ℙ.isPoset.refl hp, h1⟩,
    le_prodF.2 ⟨ℙ.isPoset.refl hp, h2⟩, fun h4 => h3 (comp_prodF.1 h4).2⟩

omit [Countable V] in
/-- `Col(ω, <κ)` is countable for `κ ≤ ω`. -/
theorem colP_leC_omega (hκ : κ ⊆ omega) : colP κ ≼ᶜ omega := by
  have h1 : prod (prod κ omega) κ ≼ᶜ omega :=
    (prod_leC ((prod_leC (leC_of_subset hκ) (.refl omega)).trans omega_prod_leC)
      (leC_of_subset hκ)).trans omega_prod_leC
  exact (leC_of_subset fun p hp => (mem_colP.1 hp).1).trans (fins_leC h1)

omit [Countable V] in
/-- The product `ℙ × Col(ω, X)` makes `X` countable. -/
theorem chk_leC_omega_prod (H : Generic (prodF ℙ (colSeq X))) : H.chkEmb X ≼ᶜ omega := by
  -- the pairs `(n, x)` of the generic sequence
  let τ : V := sep (prod (prod omega X) (prodF ℙ (colSeq X)).P) fun z => pfst z ∈ psnd (psnd z)
  let s := H.sel τ
  have hs : ∀ u v, opair u v ∈ s ↔ ∃ n x p t, u = H.chkEmb n ∧ v = H.chkEmb x ∧ n ∈ (omega : V) ∧
      x ∈ X ∧ opair p t ∈ H ∧ opair n x ∈ t := fun u v => by
    rw [H.mem_sel]
    constructor
    · rintro ⟨z, w, h1, h2, h3⟩
      obtain ⟨h4, h5⟩ := (mem_sep).1 h1
      obtain ⟨n, x, hn, hx, rfl⟩ := mem_prod.1 (opair_mem_prod.1 h4).1
      obtain ⟨p, t, -, -, rfl⟩ := mem_prod.1 (H.mem_P h2)
      obtain ⟨h6, h7⟩ := opair_inj.1 (h3.trans (H.chkEmb.map_opair n x))
      exact ⟨n, x, p, t, h6, h7, hn, hx, h2, by simpa using h5⟩
    · rintro ⟨n, x, p, t, rfl, rfl, hn, hx, h1, h2⟩
      exact ⟨_, _, (mem_sep).2 ⟨opair_mem_prod.2 ⟨opair_mem_prod.2 ⟨hn, hx⟩, H.mem_P h1⟩,
        by simpa using h2⟩, h1, (H.chkEmb.map_opair n x).symm⟩
  obtain ⟨g, hg, hg'⟩ := exists_fn (R := fun v u => u ∈ (omega : H.Ext) ∧ opair u v ∈ s)
      (H.chkEmb X) (fun v hv => by
    obtain ⟨x, hx, rfl⟩ := H.chkEmb.mem_map.1 hv
    obtain ⟨r, hr, p, t, rfl, n, hn, h1⟩ := H.meets' (D := fun r => ∃ p t, r = opair p t ∧
        ∃ n, n ∈ (omega : V) ∧ opair n x ∈ t) (by prove_def) fun r hr => by
      obtain ⟨p, t, hp, ht, rfl⟩ := mem_prod.1 hr
      obtain ⟨h1, h2⟩ := mem_FinSeq_dom ht
      exact ⟨_, le_prodF.2 ⟨ℙ.isPoset.refl hp, le_colSeq.2 ⟨snoc_mem_FinSeq ht hx, ht,
        subset_snoc t x⟩⟩, p, _, rfl, dom t, h1, (opair_mem_snoc h2).2 (.inr ⟨rfl, rfl⟩)⟩
    exact ⟨H.chkEmb n, H.chkEmb.mem_omega_iff.2 hn,
      (hs _ _).2 ⟨n, x, p, t, rfl, rfl, hn, hx, hr, h1⟩⟩) (by prove_def)
  refine ⟨g, hg.isFunc fun v hv => (hg' v hv).1, fun v v' hv hv' h => ?_⟩
  obtain ⟨n, x, p, t, h1, rfl, hn, -, h2, h3⟩ := (hs _ _).1 (hg' v hv).2
  obtain ⟨n', x', p', t', h4, rfl, -, -, h5, h6⟩ := (hs _ _).1 (hg' v' hv').2
  obtain rfl := H.chkEmb.inj (h1.symm.trans (h.trans h4))
  obtain ⟨r, hr, h7, h8⟩ := H.dir h2 h5
  obtain ⟨q, w, -, hw, rfl⟩ := mem_prod.1 (H.mem_P hr)
  have h9 := (le_colSeq.1 (le_prodF.1 h7).2).2.2 _ h3
  have h10 := (le_colSeq.1 (le_prodF.1 h8).2).2.2 _ h6
  have h11 := (mem_FinSeq_dom hw).2
  have h12 := (opair_mem_prod.1 (h11.1 _ h9)).1
  rw [(h11.opair_mem_iff h12).1 h9, ← (h11.opair_mem_iff h12).1 h10]

/-- Two countable atomless partial orders are forcing equivalent. -/
theorem forcEquiv_of_countable {ℚ : ForcingNotion V} (hP : Atomless ℙ) (hQ : Atomless ℚ)
    (h1 : ℙ.P ≼ᶜ omega) (h2 : ℚ.P ≼ᶜ omega) : ForcEquiv ℙ ℚ := by
  have key : ∀ {ℝ : ForcingNotion V}, Atomless ℝ → ℝ.P ≼ᶜ omega → ForcEquiv ℝ (colSeq omega) :=
    fun {ℝ} ha h => by
      obtain ⟨p, hp⟩ := ℝ.isPoset.1
      obtain ⟨F, hF⟩ := ha.exists_incFam_omega hp
      obtain ⟨e, he⟩ := exists_isDenseEmb_colSeq ha (fun H => by
        obtain ⟨g, hg⟩ := h
        exact ⟨H.chkEmb g, H.chkEmb.map_omega ▸ H.chkEmb.isInj_iff.2 hg⟩) hF.leC h
      exact ⟨_, _, e, isDenseEmb_ro ℝ, he⟩
  exact (key hP h1).trans (key hQ h2).symm

omit [Countable V] in
/-- For `X` with at most one element, the conditions of `Col(ω, X)` are pairwise compatible. -/
theorem comp_colSeq_of_forall_eq (h : ∀ x y, x ∈ X → y ∈ X → x = y) {s t : V} (hs : s ∈ FinSeq X)
    (ht : t ∈ FinSeq X) : Comp (colSeq X) s t := by
  have key : ∀ {s t}, s ∈ FinSeq X → t ∈ FinSeq X → dom s ⊆ dom t → s ⊆ t :=
    fun {s t} hs ht hst z hz => by
      have h1 := (mem_FinSeq_dom hs).2
      have h2 := (mem_FinSeq_dom ht).2
      obtain ⟨n, x, hn, hx, rfl⟩ := mem_prod.1 (h1.1 z hz)
      exact (h2.opair_mem_iff (hst n hn)).2 (h _ _ hx (h2.app_mem (hst n hn)))
  have h1 := isOrd_of_mem_omega (mem_FinSeq_dom hs).1
  have h2 := isOrd_of_mem_omega (mem_FinSeq_dom ht).1
  rcases h1.mem_or_subset h2 with h3 | h3
  · exact ⟨t, le_colSeq.2 ⟨ht, hs, key hs ht (h2.1 _ h3)⟩, le_colSeq.2 ⟨ht, ht, Subset.refl _⟩⟩
  · exact ⟨s, le_colSeq.2 ⟨hs, hs, Subset.refl _⟩, le_colSeq.2 ⟨hs, ht, key ht hs h3⟩⟩

/-- **Remark 6.4** (`rem:6.4-step`), the step for one ordinal: for an ordinal `γ` and a partial
order `ℙ` with `|ℙ| ≤ |γ|`, the product `ℙ × Col(ω, γ)` is forcing equivalent to `Col(ω, γ)`. The
paper has `|ℙ| < γ`. For an infinite `γ` the product is atomless, has the size of `γ` and makes
itself countable, so that Exercise 6.3 applies to it. For a finite `γ > 1` both partial orders are
countable and atomless. For `γ = 1` all conditions of both partial orders are compatible. -/
theorem remark6_4_step (hγ : IsOrd γ) (hP : ℙ.P ≼ᶜ γ) :
    ForcEquiv (prodF ℙ (colSeq γ)) (colSeq γ) := by
  obtain ⟨p, hp⟩ := ℙ.isPoset.1
  by_cases h1 : succ ∅ ∈ γ
  · have h0 : ∅ ∈ γ := hγ.trans (mem_succ.2 (.inr rfl)) h1
    have ha : Atomless (colSeq γ) := atomless_colSeq h0 h1 (succ_ne_empty ∅).symm
    rcases hγ.mem_or_subset isOrd_omega with hω | hω
    · have h2 : γ ≼ᶜ omega := leC_of_subset (isOrd_omega.1 _ hω)
      have h3 : FinSeq γ ≼ᶜ omega := FinSeq_leC h2
      exact forcEquiv_of_countable (ha.prodF ℙ) ha
        ((prod_leC (hP.trans h2) h3).trans omega_prod_leC) h3
    · have h2 : (prodF ℙ (colSeq γ)).P ≼ᶜ γ :=
        (prod_leC hP (FinSeq_leC_of_leC_ord (.refl γ) hγ hω)).trans (square_leC_ord hγ hω)
      have h3 : γ ≼ᶜ (prodF ℙ (colSeq γ)).P := leC_of (F := fun α => opair p (snoc ∅ α))
        (fun α hα => opair_mem_prod.2 ⟨hp, snoc_mem_FinSeq (empty_mem_FinSeq γ) hα⟩)
        fun α β hα hβ h => eq_of_comp_snoc (empty_mem_FinSeq γ) (by
          rw [(opair_inj.1 h).2]
          exact comp_self (snoc_mem_FinSeq (empty_mem_FinSeq γ) hβ))
      obtain ⟨e, he⟩ := exists_isDenseEmb_colSeq (ha.prodF ℙ) (fun H => by
        obtain ⟨g, hg⟩ := h2
        exact LeC.trans ⟨H.chkEmb g, H.chkEmb.isInj_iff.2 hg⟩ (chk_leC_omega_prod H)) h3 h2
      exact ⟨_, _, e, isDenseEmb_ro _, he⟩
  · -- `ℙ` has one element
    have h2 : ∀ ξ, ξ ∈ γ → ξ = ∅ := fun ξ hξ => by
      rcases (hγ.mem hξ).mem_or_subset isOrd_empty.succ with h | h
      · exact (mem_succ.1 h).resolve_left (notMem_empty ξ)
      · exact (h1 (isOrd_empty.succ.mem_of_subset_of_mem hγ h hξ)).elim
    have h3 : ∀ x y, x ∈ γ → y ∈ γ → x = y := fun x y hx hy => (h2 x hx).trans (h2 y hy).symm
    obtain ⟨f, hf, hinj⟩ := hP
    refine forcEquiv_of_forall_comp (fun z w hz hw => ?_)
      fun s t hs ht => comp_colSeq_of_forall_eq h3 hs ht
    obtain ⟨p, s, hp, hs, rfl⟩ := mem_prod.1 hz
    obtain ⟨q, t, hq, ht, rfl⟩ := mem_prod.1 hw
    obtain rfl := hinj p q hp hq (h3 _ _ (hf.app_mem hp) (hf.app_mem hq))
    exact comp_prodF.2 ⟨comp_self hp, comp_colSeq_of_forall_eq h3 hs ht⟩

omit [Countable V] in
/-- A bijection that preserves and reflects the order is a dense embedding. -/
theorem isDenseEmb_of_iso {ℚ : ForcingNotion V} {e : V} (he : IsFunc e ℙ.P ℚ.P)
    (hs : ∀ q, q ∈ ℚ.P → ∃ p, p ∈ ℙ.P ∧ app e p = q)
    (h : ∀ p q, p ∈ ℙ.P → q ∈ ℙ.P → (Le ℚ.P ℚ.R (app e p) (app e q) ↔ Le ℙ.P ℙ.R p q)) :
    IsDenseEmb ℙ ℚ e where
  func := he
  mono p q hpq := (h p q hpq.1 hpq.2.1).2 hpq
  comp p q hp hq := fun ⟨r, h1, h2⟩ => by
    obtain ⟨t, ht, rfl⟩ := hs r h1.1
    exact ⟨t, (h t p ht hp).1 h1, (h t q ht hq).1 h2⟩
  dense q hq := by
    obtain ⟨p, hp, rfl⟩ := hs q hq
    exact ⟨p, hp, ℚ.isPoset.refl hq⟩

omit [Countable V] in
/-- A subset of a condition of `Col(ω, <κ)` is a condition. -/
theorem colP_of_subset {p q : V} (hp : p ∈ colP κ) (h : q ⊆ p) : q ∈ colP κ := by
  obtain ⟨h1, h2, h3⟩ := mem_colP.1 hp
  exact mem_colP.2 ⟨fins_of_subset h1 h, fun z β β' h4 h5 => h2 z β β' (h _ h4) (h _ h5),
    fun α n β h4 => h3 α n β (h _ h4)⟩

/-- The set of the triples `((α, n), β)` with `α ∈ I`, `n < ω` and `β < κ`. -/
noncomputable def colCrd (I κ : V) : V := prod (prod I omega) κ

omit [Countable V] in
@[defn] protected theorem DT.colCrd {n : ℕ} {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DT fun c => colCrd (f c) (g c) := by unfold Larson2012.colCrd; prove_def

/-- `Col(ω, <I)`, for a set `I ⊆ κ`: the conditions of `Col(ω, <κ)` whose coordinates belong
to `I`. -/
noncomputable def colOn (I κ : V) : ForcingNotion V where
  P := sep (colP κ) fun p => p ⊆ colCrd I κ
  R := sep (prod (sep (colP κ) fun p => p ⊆ colCrd I κ)
    (sep (colP κ) fun p => p ⊆ colCrd I κ)) fun w => psnd w ⊆ pfst w
  isPoset := by
    have h : ∀ {p q}, Le (sep (colP κ) fun p => p ⊆ colCrd I κ) _ p q ↔ _ :=
      fun {p q} => le_sep_iff (V := V) (P := sep (colP κ) fun p => p ⊆ colCrd I κ)
        (p := p) (q := q) (Q := fun p q => q ⊆ p) (by prove_def)
    refine ⟨⟨∅, (mem_sep).2 ⟨empty_mem_colP κ, fun z hz => (notMem_empty z hz).elim⟩⟩,
      fun p hp => h.2 ⟨hp, hp, Subset.refl p⟩, fun p q r h1 h2 => ?_⟩
    exact h.2 ⟨(h.1 h1).1, (h.1 h2).2.1, Subset.trans (h.1 h2).2.2 (h.1 h1).2.2⟩

omit [Countable V] in
theorem mem_colOn {p : V} : p ∈ (colOn I κ).P ↔ p ∈ colP κ ∧ p ⊆ colCrd I κ :=
  mem_sep (P := fun p => p ⊆ colCrd I κ)

omit [Countable V] in
theorem le_colOn {p q : V} : Le (colOn I κ).P (colOn I κ).R p q ↔
    p ∈ (colOn I κ).P ∧ q ∈ (colOn I κ).P ∧ q ⊆ p :=
  le_sep_iff (P := sep (colP κ) fun p => p ⊆ colCrd I κ) (Q := fun p q => q ⊆ p)
    (by prove_def)

omit [Countable V] in
/-- A condition of `Col(ω, <κ)` consists of its parts on `I` and on `κ ∖ I`. -/
theorem split_colP (I κ : V) :
    (∀ p, p ∈ colP κ → p ∩ colCrd I κ ∈ (colOn I κ).P ∧
      p \ colCrd I κ ∈ (colOn (κ \ I) κ).P) ∧
    (∀ a t, a ∈ (colOn I κ).P → t ∈ (colOn (κ \ I) κ).P → a ∪ t ∈ colP κ ∧
      (a ∪ t) ∩ colCrd I κ = a ∧ (a ∪ t) \ colCrd I κ = t) ∧
    ∀ p q : V, (p ∩ colCrd I κ ⊆ q ∩ colCrd I κ ∧
      p \ colCrd I κ ⊆ q \ colCrd I κ) ↔ p ⊆ q := by
  refine ⟨fun p hp => ⟨mem_colOn.2 ⟨colP_of_subset hp fun z hz => (mem_inter.1 hz).1, fun z hz =>
      (mem_inter.1 hz).2⟩, mem_colOn.2 ⟨colP_of_subset hp fun z hz => (mem_sdiff.1 hz).1,
      fun z hz => ?_⟩⟩, fun a t ha ht => ?_, fun p q => ⟨fun h z hz => ?_, fun h =>
      ⟨fun z hz => ?_, fun z hz => ?_⟩⟩⟩
  · obtain ⟨h1, h2⟩ := mem_sdiff.1 hz
    obtain ⟨w, β, hw, hβ, rfl⟩ := mem_prod.1 (colP_subset hp h1)
    obtain ⟨α, n, hα, hn, rfl⟩ := mem_prod.1 hw
    exact opair_mem_prod.2 ⟨opair_mem_prod.2 ⟨mem_sdiff.2 ⟨hα, fun h3 =>
      h2 (opair_mem_prod.2 ⟨opair_mem_prod.2 ⟨h3, hn⟩, hβ⟩)⟩, hn⟩, hβ⟩
  · obtain ⟨h1, h2⟩ := mem_colOn.1 ha
    obtain ⟨h3, h4⟩ := mem_colOn.1 ht
    have h5 : ∀ w β β', opair w β ∈ t → opair w β' ∈ colCrd I κ → False :=
      fun w β β' h h' => by
        obtain ⟨α, n, hα, -, rfl⟩ := mem_prod.1 (opair_mem_prod.1 (h4 _ h)).1
        exact (mem_sdiff.1 hα).2 (opair_mem_prod.1 (opair_mem_prod.1 h').1).1
    have h6 : ∀ z, z ∈ t → z ∉ colCrd I κ := fun z hz hz' => by
      obtain ⟨w, β, -, -, rfl⟩ := mem_prod.1 hz'
      exact h5 w β β hz hz'
    obtain ⟨h7, h8, h9⟩ := mem_colP.1 h1
    obtain ⟨h10, h11, h12⟩ := mem_colP.1 h3
    refine ⟨mem_colP.2 ⟨union_mem_fins h7 h10, fun w β β' h h' => ?_, fun α n β h =>
      (mem_union.1 h).elim (h9 α n β) (h12 α n β)⟩, ext fun z => ?_, ext fun z => ?_⟩
    · rcases mem_union.1 h with h | h <;> rcases mem_union.1 h' with h' | h'
      · exact h8 w β β' h h'
      · exact (h5 w β' β h' (h2 _ h)).elim
      · exact (h5 w β β' h (h2 _ h')).elim
      · exact h11 w β β' h h'
    · rw [mem_inter, mem_union]
      exact ⟨fun h => h.1.resolve_right fun h' => h6 z h' h.2, fun h => ⟨.inl h, h2 z h⟩⟩
    · rw [mem_sdiff, mem_union]
      exact ⟨fun h => h.1.resolve_left fun h' => h.2 (h2 z h'), fun h => ⟨.inr h, h6 z h⟩⟩
  · by_cases h1 : z ∈ colCrd I κ
    · exact (mem_inter.1 (h.1 z (mem_inter.2 ⟨hz, h1⟩))).1
    · exact (mem_sdiff.1 (h.2 z (mem_sdiff.2 ⟨hz, h1⟩))).1
  · exact mem_inter.2 ⟨h z (mem_inter.1 hz).1, (mem_inter.1 hz).2⟩
  · exact mem_sdiff.2 ⟨h z (mem_sdiff.1 hz).1, (mem_sdiff.1 hz).2⟩

omit [Countable V] in
/-- `ℙ × Col(ω, <κ)` is the product of `ℙ × Col(ω, <I)` and `Col(ω, <κ ∖ I)`. -/
theorem isDenseEmb_split_prod (ℙ : ForcingNotion V) (I κ : V) :
    IsDenseEmb (prodF ℙ (levyCol κ)) (prodF (prodF ℙ (colOn I κ)) (colOn (κ \ I) κ))
      (lam (prod ℙ.P (colP κ)) fun z =>
        opair (opair (pfst z) (psnd z ∩ colCrd I κ)) (psnd z \ colCrd I κ)) := by
  obtain ⟨h1, h2, h3⟩ := split_colP I κ
  have h4 : ∀ r p, r ∈ ℙ.P → p ∈ colP κ → app (lam (prod ℙ.P (colP κ)) fun z =>
      opair (opair (pfst z) (psnd z ∩ colCrd I κ)) (psnd z \ colCrd I κ)) (opair r p) =
        opair (opair r (p ∩ colCrd I κ)) (p \ colCrd I κ) := fun r p hr hp => by
    rw [app_lam (opair_mem_prod.2 ⟨hr, hp⟩), pfst_opair, psnd_opair]
  refine isDenseEmb_of_iso ((isFn_lam _).isFunc fun z hz => ?_) (fun q hq => ?_)
    fun z w hz hw => ?_
  · obtain ⟨r, p, hr, hp, rfl⟩ := mem_prod.1 hz
    rw [h4 r p hr hp]
    exact opair_mem_prod.2 ⟨opair_mem_prod.2 ⟨hr, (h1 p hp).1⟩, (h1 p hp).2⟩
  · obtain ⟨b, t, hb, ht, rfl⟩ := mem_prod.1 hq
    obtain ⟨r, a, hr, ha, rfl⟩ := mem_prod.1 hb
    obtain ⟨h5, h6, h7⟩ := h2 a t ha ht
    exact ⟨_, opair_mem_prod.2 ⟨hr, h5⟩, by rw [h4 _ _ hr h5, h6, h7]⟩
  · obtain ⟨r, p, hr, hp, rfl⟩ := mem_prod.1 hz
    obtain ⟨s, q, hs, hq, rfl⟩ := mem_prod.1 hw
    rw [h4 r p hr hp, h4 s q hs hq, le_prodF, le_prodF, le_prodF]
    refine ⟨fun h => ⟨h.1.1, le_colR.2 ⟨hp, hq, (h3 q p).1
      ⟨(le_colOn.1 h.1.2).2.2, (le_colOn.1 h.2).2.2⟩⟩⟩, fun h => ?_⟩
    have h5 := (h3 q p).2 (le_colR.1 h.2).2.2
    exact ⟨⟨h.1, le_colOn.2 ⟨(h1 p hp).1, (h1 q hq).1, h5.1⟩⟩,
      le_colOn.2 ⟨(h1 p hp).2, (h1 q hq).2, h5.2⟩⟩

omit [Countable V] in
/-- `Col(ω, <κ)` is the product of `Col(ω, <I)` and `Col(ω, <κ ∖ I)`. -/
theorem isDenseEmb_split_levyCol (I κ : V) :
    IsDenseEmb (levyCol κ) (prodF (colOn I κ) (colOn (κ \ I) κ))
      (lam (colP κ) fun p => opair (p ∩ colCrd I κ) (p \ colCrd I κ)) := by
  obtain ⟨h1, h2, h3⟩ := split_colP I κ
  have h4 : ∀ p, p ∈ colP κ →
      app (lam (colP κ) fun p => opair (p ∩ colCrd I κ) (p \ colCrd I κ)) p =
        opair (p ∩ colCrd I κ) (p \ colCrd I κ) := fun p hp => app_lam hp
  refine isDenseEmb_of_iso ((isFn_lam _).isFunc fun p hp => ?_) (fun q hq => ?_)
    fun p q hp hq => ?_
  · rw [h4 p hp]; exact opair_mem_prod.2 (h1 p hp)
  · obtain ⟨a, t, ha, ht, rfl⟩ := mem_prod.1 hq
    obtain ⟨h5, h6, h7⟩ := h2 a t ha ht
    exact ⟨_, h5, by rw [h4 _ h5, h6, h7]⟩
  · rw [h4 p hp, h4 q hq, le_prodF]
    refine ⟨fun h => le_colR.2 ⟨hp, hq, (h3 q p).1 ⟨(le_colOn.1 h.1).2.2, (le_colOn.1 h.2).2.2⟩⟩,
      fun h => ?_⟩
    have h5 := (h3 q p).2 (le_colR.1 h).2.2
    exact ⟨le_colOn.2 ⟨(h1 p hp).1, (h1 q hq).1, h5.1⟩,
      le_colOn.2 ⟨(h1 p hp).2, (h1 q hq).2, h5.2⟩⟩

omit [Countable V] in
/-- One coordinate of the collapse: `Col(ω, <{γ})` is forcing equivalent to `Col(ω, γ)`, for
`0 < γ < κ`. A finite sequence `s` is sent to the condition with the values `s(n)` at `(γ, n)`, and
these conditions are dense. -/
theorem forcEquiv_colSeq_colOn (hκ : IsOrd κ) (hγ : γ ∈ κ) (h0 : ∅ ∈ γ) :
    ForcEquiv (colSeq γ) (colOn (upair γ γ) κ) := by
  let E : V → V := fun s => repl s fun w => opair (opair γ (pfst w)) (psnd w)
  have hE : ∀ {s z}, z ∈ E s ↔ ∃ w, w ∈ s ∧ z = opair (opair γ (pfst w)) (psnd w) := mem_repl
  have hE' : ∀ {s α n β}, s ∈ FinSeq γ →
      (opair (opair α n) β ∈ E s ↔ α = γ ∧ opair n β ∈ s) := fun {s α n β} hs => by
    rw [hE]
    constructor
    · rintro ⟨w, hw, h1⟩
      obtain ⟨m, v, -, -, rfl⟩ := mem_prod.1 ((mem_FinSeq_dom hs).2.1 w hw)
      simp only [pfst_opair, psnd_opair, opair_inj] at h1
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h1
      exact ⟨rfl, hw⟩
    · rintro ⟨rfl, h1⟩
      exact ⟨_, h1, by simp⟩
  have hEP : ∀ {s}, s ∈ FinSeq γ → E s ∈ (colOn (upair γ γ) κ).P := fun {s} hs => by
    obtain ⟨hd, hf⟩ := mem_FinSeq_dom hs
    have h1 : ∀ w, w ∈ s → opair (opair γ (pfst w)) (psnd w) ∈
        colCrd (upair γ γ) κ := fun w hw => by
      obtain ⟨m, v, hm, hv, rfl⟩ := mem_prod.1 (hf.1 w hw)
      rw [pfst_opair, psnd_opair]
      exact opair_mem_prod.2 ⟨opair_mem_prod.2 ⟨by simp, isOrd_omega.trans hm hd⟩, hκ.trans hv hγ⟩
    have h2 : colCrd (upair γ γ) κ ⊆ prod (prod κ omega) κ := fun z hz => by
      obtain ⟨w, β, hw, hβ, rfl⟩ := mem_prod.1 hz
      obtain ⟨α, n, hα, hn, rfl⟩ := mem_prod.1 hw
      obtain rfl : α = γ := by simpa using hα
      exact opair_mem_prod.2 ⟨opair_mem_prod.2 ⟨hγ, hn⟩, hβ⟩
    have h3 : ∀ z β, opair z β ∈ E s → ∃ n, z = opair γ n ∧ opair n β ∈ s := fun z β hz => by
      obtain ⟨w, hw, h4⟩ := hE.1 hz
      obtain ⟨m, v, -, -, rfl⟩ := mem_prod.1 (hf.1 w hw)
      simp only [pfst_opair, psnd_opair, opair_inj] at h4
      obtain ⟨rfl, rfl⟩ := h4
      exact ⟨m, rfl, hw⟩
    refine mem_colOn.2 ⟨mem_colP.2 ⟨repl_mem_fins (hf.mem_fins hd) fun w hw => h2 _ (h1 w hw),
      fun z β β' h4 h5 => ?_, fun α n β h4 => ?_⟩, fun z hz => ?_⟩
    · obtain ⟨n, rfl, h6⟩ := h3 z β h4
      have h7 := ((hE' hs).1 h5).2
      have h8 := (opair_mem_prod.1 (hf.1 _ h6)).1
      exact ((hf.opair_mem_iff h8).1 h6).trans ((hf.opair_mem_iff h8).1 h7).symm
    · obtain ⟨rfl, h5⟩ := (hE' hs).1 h4
      exact (opair_mem_prod.1 (hf.1 _ h5)).2
    · obtain ⟨w, hw, rfl⟩ := hE.1 hz
      exact h1 w hw
  have he : ∀ {s}, s ∈ FinSeq γ → app (lam (FinSeq γ) E) s = E s := fun hs => app_lam hs
  have key : ∀ {s t r}, s ∈ FinSeq γ → t ∈ FinSeq γ → r ∈ colP κ → E s ⊆ r → E t ⊆ r →
      dom s ⊆ dom t → s ⊆ t := fun {s t r} hs ht hr h1 h2 h3 z hz => by
    have h4 := (mem_FinSeq_dom hs).2
    have h5 := (mem_FinSeq_dom ht).2
    obtain ⟨n, v, hn, -, rfl⟩ := mem_prod.1 (h4.1 z hz)
    exact (h5.opair_mem_iff (h3 n hn)).2 ((mem_colP.1 hr).2.1 (opair γ n) _ _
      (h1 _ ((hE' hs).2 ⟨rfl, hz⟩)) (h2 _ ((hE' ht).2 ⟨rfl, h5.opair_app_mem (h3 n hn)⟩)))
  refine IsDenseEmb.forcEquiv (e := lam (FinSeq γ) E) ⟨(isFn_lam _).isFunc fun s hs => ?_,
    fun s t hst => ?_, fun s t hs ht ⟨r, h1, h2⟩ => ?_, fun q hq => ?_⟩
  · rw [he hs]; exact hEP hs
  · obtain ⟨hs, ht, h1⟩ := le_colSeq.1 hst
    rw [he hs, he ht]
    refine le_colOn.2 ⟨hEP hs, hEP ht, fun z hz => ?_⟩
    obtain ⟨w, hw, rfl⟩ := hE.1 hz
    exact hE.2 ⟨w, h1 w hw, rfl⟩
  · rw [he hs] at h1
    rw [he ht] at h2
    obtain ⟨hr, -, h3⟩ := le_colOn.1 h1
    obtain ⟨-, -, h4⟩ := le_colOn.1 h2
    have hr' := (mem_colOn.1 hr).1
    have h5 := isOrd_of_mem_omega (mem_FinSeq_dom hs).1
    have h6 := isOrd_of_mem_omega (mem_FinSeq_dom ht).1
    rcases h5.mem_or_subset h6 with h7 | h7
    · exact ⟨t, le_colSeq.2 ⟨ht, hs, key hs ht hr' h3 h4 (h6.1 _ h7)⟩,
        le_colSeq.2 ⟨ht, ht, Subset.refl _⟩⟩
    · exact ⟨s, le_colSeq.2 ⟨hs, hs, Subset.refl _⟩,
        le_colSeq.2 ⟨hs, ht, key ht hs hr' h4 h3 h7⟩⟩
  · obtain ⟨h1, h2⟩ := mem_colOn.1 hq
    obtain ⟨h3, h4, h5⟩ := mem_colP.1 h1
    -- the numbers `n` with a value at `(γ, n)` are bounded
    obtain ⟨N, hN, h6⟩ : ∃ N, N ∈ (omega : V) ∧ ∀ n β, opair (opair γ n) β ∈ q → n ∈ N := by
      refine fins_induction (P := fun q => ∃ N, N ∈ (omega : V) ∧
        ∀ n β, opair (opair γ n) β ∈ q → n ∈ N) ⟨∅, empty_mem_omega, fun n β h =>
          (notMem_empty _ h).elim⟩ (fun q w _ hw ⟨N, hN, ih⟩ => ?_) h3
      obtain ⟨v, β, hv, -, rfl⟩ := mem_prod.1 hw
      obtain ⟨α, m, -, hm, rfl⟩ := mem_prod.1 hv
      obtain ⟨K, hK, h6, h7⟩ := exists_omega_max hN hm
      refine ⟨K, hK, fun n β' h8 => ?_⟩
      rcases mem_union.1 h8 with h8 | h8
      · exact h6 n (ih n β' h8)
      · simp only [mem_upair, or_self, opair_inj] at h8
        obtain ⟨⟨-, rfl⟩, -⟩ := h8
        exact h7
    obtain ⟨s, hs, hs'⟩ := exists_fn (R := fun n v => v ∈ γ ∧
        ∀ β, opair (opair γ n) β ∈ q → β = v) N fun n _ => by
      by_cases h7 : ∃ β, opair (opair γ n) β ∈ q
      · obtain ⟨β, h7⟩ := h7
        exact ⟨β, h5 _ _ _ h7, fun β' h8 => h4 _ _ _ h8 h7⟩
      · exact ⟨∅, h0, fun β h8 => (h7 ⟨β, h8⟩).elim⟩
    have h7 : IsFunc s N γ := hs.isFunc fun n hn => (hs' n hn).1
    have h8 : s ∈ FinSeq γ := mem_FinSeq.2 ⟨N, hN, h7⟩
    refine ⟨s, h8, ?_⟩
    rw [he h8]
    refine le_colOn.2 ⟨hEP h8, hq, fun z hz => ?_⟩
    obtain ⟨w, β, hw, -, rfl⟩ := mem_prod.1 (h2 z hz)
    obtain ⟨α, n, hα, -, rfl⟩ := mem_prod.1 hw
    obtain rfl : α = γ := by simpa using hα
    have h9 := h6 n β hz
    exact (hE' h8).2 ⟨rfl, (h7.opair_mem_iff h9).2 ((hs' n h9).2 β hz)⟩

omit [Countable V] in
/-- For `κ ≤ 2`, all values of the conditions of `Col(ω, <κ)` are `0`, so that the conditions are
pairwise compatible. -/
theorem comp_levyCol_of_subset_two (h : κ ⊆ succ (succ ∅)) {p q : V} (hp : p ∈ colP κ)
    (hq : q ∈ colP κ) : Comp (levyCol κ) p q := by
  obtain ⟨h1, -, h2⟩ := mem_colP.1 hp
  obtain ⟨h3, -, h4⟩ := mem_colP.1 hq
  have h5 := union_mem_fins h1 h3
  have h6 : ∀ α n β, opair (opair α n) β ∈ p ∪ q → β ∈ α := fun α n β h =>
    (mem_union.1 h).elim (h2 α n β) (h4 α n β)
  have h7 : ∀ z β, opair z β ∈ p ∪ q → β = ∅ := fun z β hz => by
    obtain ⟨hz', -⟩ := opair_mem_prod.1 (fins_subset h5 _ hz)
    obtain ⟨α, n, hα, -, rfl⟩ := mem_prod.1 hz'
    have h8 := h6 α n β hz
    rcases mem_succ.1 (h α hα) with h9 | rfl
    · rcases mem_succ.1 h9 with h9 | rfl
      · exact (notMem_empty _ h9).elim
      · exact (notMem_empty _ h8).elim
    · exact (mem_succ.1 h8).resolve_left (notMem_empty β)
  have h8 : p ∪ q ∈ colP κ :=
    mem_colP.2 ⟨h5, fun z β β' hz hz' => (h7 z β hz).trans (h7 z β' hz').symm, h6⟩
  exact ⟨p ∪ q, le_colR.2 ⟨h8, hp, fun z hz => mem_union.2 (.inl hz)⟩,
    le_colR.2 ⟨h8, hq, fun z hz => mem_union.2 (.inr hz)⟩⟩

/-- **Remark 6.4** (`rem:6.4-absorption`). For every cardinal `κ` and every partial order `ℙ` of
cardinality less than `κ`, the product `ℙ × Col(ω, <κ)` is forcing equivalent to `Col(ω, <κ)`. For
an uncountable `κ`, there is an infinite ordinal `γ < κ` with `|ℙ| ≤ |γ|`. The collapse is the
product of its coordinate `Col(ω, <{γ})` and the other coordinates, and the coordinate absorbs `ℙ`
(`remark6_4_step`). For `2 < κ ≤ ω`, both partial orders are countable and atomless. For `κ ≤ 2`,
all conditions of both partial orders are compatible. -/
theorem prod_levyCol_forcEquiv (hκ : IsCard κ) (hP : SizeLt ℙ.P κ) :
    ForcEquiv (prodF ℙ (levyCol κ)) (levyCol κ) := by
  obtain ⟨α, hα, hPα⟩ := hP
  have h2ω : succ (succ (∅ : V)) ∈ (omega : V) := succ_mem_omega (succ_mem_omega empty_mem_omega)
  rcases isOrd_omega.mem_or_subset hκ.1 with h | hκω
  · -- the coordinate `γ = α ∪ ω`
    have hγ : α ∪ omega ∈ κ := hκ.1.union_mem hα h
    have h1 := forcEquiv_colSeq_colOn hκ.1 hγ (mem_union.2 (.inr empty_mem_omega))
    have h2 : ForcEquiv (prodF ℙ (colOn (upair (α ∪ omega) (α ∪ omega)) κ))
        (colOn (upair (α ∪ omega) (α ∪ omega)) κ) :=
      (forcEquiv_prodF_comm ℙ _).trans <| (h1.symm.prod_right ℙ).trans <|
        (forcEquiv_prodF_comm _ ℙ).trans <| (remark6_4_step (hκ.1.mem hγ)
          (hPα.trans (leC_of_subset fun z hz => mem_union.2 (.inl hz)))).trans h1
    exact (isDenseEmb_split_prod ℙ _ κ).forcEquiv.trans <| (h2.prod_right _).trans
      (isDenseEmb_split_levyCol _ κ).forcEquiv.symm
  rcases (isOrd_of_mem_omega h2ω).mem_or_subset hκ.1 with h2 | h2
  · have hc := colP_leC_omega hκω
    have hPω : ℙ.P ≼ᶜ omega := hPα.trans (leC_of_subset (isOrd_omega.1 _ (hκω α hα)))
    have ha := atomless_levyCol hκ.1 h2
    exact forcEquiv_of_countable (ha.prodF ℙ) ha ((prod_leC hPω hc).trans omega_prod_leC) hc
  · -- `ℙ` has one element
    have h1 : ∀ ξ, ξ ∈ α → ξ = ∅ := fun ξ hξ => by
      rcases mem_succ.1 (h2 α hα) with h | rfl
      · rcases mem_succ.1 h with h | rfl
        · exact (notMem_empty _ h).elim
        · exact (notMem_empty _ hξ).elim
      · exact (mem_succ.1 hξ).resolve_left (notMem_empty ξ)
    obtain ⟨f, hf, hinj⟩ := hPα
    refine forcEquiv_of_forall_comp (fun z w hz hw => ?_)
      fun p q hp hq => comp_levyCol_of_subset_two h2 hp hq
    obtain ⟨p, r, hp, hr, rfl⟩ := mem_prod.1 hz
    obtain ⟨q, s, hq, hs, rfl⟩ := mem_prod.1 hw
    obtain rfl := hinj p q hp hq ((h1 _ (hf.app_mem hp)).trans (h1 _ (hf.app_mem hq)).symm)
    exact comp_prodF.2 ⟨comp_self hp, comp_levyCol_of_subset_two h2 hr hs⟩

end Absorption

end Larson2012
