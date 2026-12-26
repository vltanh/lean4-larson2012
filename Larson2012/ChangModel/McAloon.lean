module

public import Larson2012.ChangModel.Defs
public import Larson2012.ForcingApplications.BooleanAlgebras
public import Larson2012.Basic.Forcing.MaximalPrinciple
public import Larson2012.Basic.SetTheory.Bijections
public import SetModel.Forcing.Prikry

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
  have hle : ∀ {s t}, Le (colSeq X).P (colSeq X).R s t ↔ s ∈ FinSeq X ∧ t ∈ FinSeq X ∧ t ⊆ s :=
    fun {s t} => le_sep_iff (P := FinSeq X) (Q := fun p q => q ⊆ p) (by prove_def)
  have hle' : ∀ {s t}, s ∈ FinSeq X → t ∈ FinSeq X → app e s ⊆ app e t →
      Le (roF ℙ).P (roF ℙ).R (app e s) (app e t) := fun hs ht hst =>
    le_cbaR.2 ⟨h.func.app_mem hs, h.func.app_mem ht, le_roR.2 ⟨h.mem_ro hs, h.mem_ro ht, hst⟩⟩
  refine ⟨h.func, fun s t hst => ?_, fun s t hs ht ⟨U, hU1, hU2⟩ => ?_, fun U hU => ?_⟩
  · obtain ⟨hs, ht, h1⟩ := hle.1 hst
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
    · exact ⟨t, hle.2 ⟨ht, hs, key s t hs ht h1 h2 (h4.1 _ h5)⟩, hle.2 ⟨ht, ht, Subset.refl _⟩⟩
    · exact ⟨s, hle.2 ⟨hs, hs, Subset.refl _⟩, hle.2 ⟨hs, ht, key t s ht hs h2 h1 h5⟩⟩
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

/-- **Exercise 6.3** (McAloon), with an index set `X` of the size of `ℙ`: if `ℙ` is atomless and
makes itself countable, then `Col(ω, X)` has a dense embedding in the regular open algebra
of `ℙ`. -/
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
`ℙ` makes `ℙ` countable, then `ℙ` is forcing equivalent to `Col(ω, ℙ)`. -/
theorem mcAloon [Countable V] (ha : Atomless ℙ)
    (hc : ∀ H : Generic ℙ, H.chkEmb ℙ.P ≼ᶜ omega) : ForcEquiv ℙ (colSeq ℙ.P) :=
  let ⟨e, he⟩ := exists_isDenseEmb_colSeq ha hc (.refl _) (.refl _)
  ⟨roF ℙ, _, e, isDenseEmb_ro ℙ, he⟩

end Larson2012
