module

public import SetModel.Forcing.Iteration

/-!
# One condition for a class of statements, and the forcing below a condition

* `Generic.exists_forces_forall`: if all statements `Φ(F(β), ẋ)`, for the ordinals `β` of the ground
  model, are true in a generic extension, then one condition of the filter forces all of them. For
  each condition that does not force all of them there is a least ordinal at which it fails. These
  ordinals are bounded, and one condition forces the statements up to the bound.
* `ForcingNotion.exists_below`: the forcing below a condition `p`. Its extensions contain the
  extensions by generic filters that contain `p`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

variable {W : Type u} [L.Structure W] [IsZF W] [Countable W] {ℙ : ForcingNotion W}

/-- **One condition for all ordinals.** -/
theorem Generic.exists_forces_forall (K : Generic ℙ) {n : ℕ}
    {Φ : ∀ M : ZModel.{u}, M → (Fin n → M) → Prop}
    (hΦ : UP fun M (c : Fin (n + 1) → M) => Φ M (c 0) fun i => c i.succ) {F : W → W}
    (hF : DT fun c : Fin 1 → W => F (c 0)) (v : Fin n → W)
    (h : ∀ β, IsOrd β → Φ ⟨K.Ext⟩ (K.chkEmb (F β)) fun i => K.val (v i)) :
    ∃ p, p ∈ K ∧ ∀ K' : Generic ℙ, p ∈ K' → ∀ β, IsOrd β →
      Φ ⟨K'.Ext⟩ (K'.chkEmb (F β)) fun i => K'.val (v i) := by
  have hF' : ∀ {m : ℕ} {f : (Fin m → W) → W}, DT f → DT fun c => F (f c) := fun hf =>
    hF.subst (t := fun _ => _) fun _ => hf
  -- the relation "`p` forces the statement for `β`"
  let R : W → W → Prop := fun p β =>
    p ∈ ℙ.P ∧ ∀ H : Generic ℙ, p ∈ H → Φ ⟨H.Ext⟩ (H.chkEmb (F β)) fun i => H.val (v i)
  have hR : DP fun c : Fin 2 → W => R (c 0) (c 1) := by
    have ht : ∀ i, DT ((Fin.cons (fun c => c 0) (Fin.cons (fun c => chk (F (c 1)))
        fun i _ => v i) : Fin (n + 2) → (Fin 2 → W) → W) i) := by
      refine Fin.cases (.var 0) (Fin.cases ?_ fun i => ?_)
      · simpa using (hF' (.var 1)).chk
      · simpa using DT.const _
    exact (UP.forced ℙ hΦ).subst ht
  have hR' : ∀ {m : ℕ} {f g : (Fin m → W) → W}, DT f → DT g → DP fun c => R (f c) (g c) :=
    fun hf hg => DP.comp₂ hR hf hg
  obtain ⟨f, -, hf⟩ := exists_fn_ord (R := fun p β => (∃ γ, IsOrd γ ∧ ¬ R p γ) → ¬ R p β) ℙ.P
    (fun p _ => by
      by_cases h1 : ∃ γ, IsOrd γ ∧ ¬ R p γ
      · obtain ⟨γ, hγ, h2⟩ := h1; exact ⟨γ, hγ, fun _ => h2⟩
      · exact ⟨∅, isOrd_empty, fun h2 => (h1 h2).elim⟩) (by prove_def)
  -- one condition forces the statements for all values of `f`
  let r : W := repl (repl ℙ.P (app f)) F
  have hall : UP fun M (c : Fin (n + 1) → M) => ∀ x, x ∈ c 0 → Φ M x fun i => c i.succ := by
    refine UP.ball (.var 0) ((hΦ.rename (Fin.cons (Fin.last _) fun i => i.succ.castSucc)).congr
      fun M c => ?_)
    simp [Fin.init]
  obtain ⟨p, hp, h1⟩ := UP.exists_forced hall K (Fin.cons (chk r) v) (fun x hx => by
        obtain ⟨y, hy, rfl⟩ := K.chkEmb.mem_map.1 hx
        obtain ⟨β, hβ, rfl⟩ := (mem_repl hF).1 hy
        obtain ⟨q, hq, rfl⟩ := (mem_repl).1 hβ
        exact h _ (hf q hq).1)
  refine ⟨p, hp, fun K' hK' β hβ => ?_⟩
  by_contra h2
  have hpP := K.mem_P hp
  refine (hf p hpP).2.1 ⟨β, hβ, fun h3 => h2 (h3.2 K' hK')⟩ ⟨hpP, fun H hH => ?_⟩
  exact h1 H hH _ (H.chkEmb.mem_iff.2 ((mem_repl hF).2 ⟨_, mem_repl_of_mem hpP, rfl⟩))

omit [Countable W] in
/-- **The forcing below a condition.** -/
theorem ForcingNotion.exists_below {p : W} (hp : p ∈ ℙ.P) : ∃ ℚ : ForcingNotion W,
    ∀ K : Generic ℚ, ∃ K' : Generic ℙ, p ∈ K' ∧ ∃ I : EndEmb K'.Ext K.Ext,
      ∀ x, I (K'.chkEmb x) = K.chkEmb x := by
  let B : W := sep ℙ.P fun q => Le ℙ.P ℙ.R q p
  have hB : ∀ q, q ∈ B ↔ Le ℙ.P ℙ.R q p := fun q => by
    rw [show q ∈ B ↔ _ from mem_sep]; exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩
  let S : W := sep (prod B B) fun z => Le ℙ.P ℙ.R (pfst z) (psnd z)
  have hS : ∀ q r, Le B S q r ↔ q ∈ B ∧ r ∈ B ∧ Le ℙ.P ℙ.R q r := fun q r => by
    rw [Le, show opair q r ∈ S ↔ _ from mem_sep, opair_mem_prod, pfst_opair, psnd_opair]
    tauto
  have hP := ℙ.isPoset
  let ℚ : ForcingNotion W := ⟨B, S, ⟨p, (hB p).2 (hP.refl hp)⟩,
    fun q hq => (hS _ _).2 ⟨hq, hq, hP.refl ((hB q).1 hq).1⟩, fun a b c h1 h2 =>
      (hS _ _).2 ⟨((hS _ _).1 h1).1, ((hS _ _).1 h2).2.1,
        hP.trans ((hS _ _).1 h1).2.2 ((hS _ _).1 h2).2.2⟩⟩
  refine ⟨ℚ, fun K => ?_⟩
  let K' : Generic ℙ := {
    carrier := {q | ∃ r, r ∈ K ∧ Le ℙ.P ℙ.R r q}
    mem_P := fun ⟨_, _, h⟩ => h.2.1
    up := fun ⟨r, hr, h⟩ h' => ⟨r, hr, hP.trans h h'⟩
    dir := by
      rintro a b ⟨r, hr, h⟩ ⟨s, hs, h'⟩
      obtain ⟨t, ht, h1, h2⟩ := K.dir hr hs
      have h3 := ((hS _ _).1 h1).2.2
      exact ⟨t, ⟨t, ht, hP.refl h3.1⟩, hP.trans h3 h, hP.trans ((hS _ _).1 h2).2.2 h'⟩
    meets := fun D hD => by
      obtain ⟨d, hd, x, hx, h1⟩ := K.meets' (D := fun q => ∃ x, x ∈ D ∧ Le ℙ.P ℙ.R q x)
        (by prove_def) fun q hq => by
          obtain ⟨x, hx, h1⟩ := hD q ((hB q).1 hq).1
          exact ⟨x, (hS _ _).2 ⟨(hB x).2 (hP.trans h1 ((hB q).1 hq)), hq, h1⟩, x, hx, hP.refl h1.1⟩
      exact ⟨x, hx, d, hd, h1⟩ }
  have hK' : ∀ q, q ∈ K' ↔ ∃ r, r ∈ K ∧ Le ℙ.P ℙ.R r q := fun q => Iff.rfl
  obtain ⟨r₀, hr₀⟩ := K.exists_mem
  refine ⟨K', ⟨r₀, hr₀, (hB _).1 (K.mem_P hr₀)⟩, ?_⟩
  let g : K.Ext := sep (K.chkEmb ℙ.P) fun q =>
    ∃ r, r ∈ K.gen ∧ Le (K.chkEmb ℙ.P) (K.chkEmb ℙ.R) r q
  have hg : ∀ q, K.chkEmb q ∈ g ↔ q ∈ K' := fun q => by
    rw [show K.chkEmb q ∈ g ↔ _ from mem_sep, hK']
    constructor
    · rintro ⟨-, r, hr, h1⟩
      obtain ⟨r, hr', rfl⟩ := K.mem_gen.1 hr
      exact ⟨r, hr', K.chkEmb.le_iff.1 h1⟩
    · rintro ⟨r, hr, h1⟩
      exact ⟨K.chkEmb.mem_iff.2 h1.2.1, _, K.chk_mem_gen.2 hr, K.chkEmb.le_iff.2 h1⟩
  exact ⟨Generic.evEmb K.chkEmb hg, fun x => Generic.evEmb_chk K.chkEmb hg x⟩

end SetModel
