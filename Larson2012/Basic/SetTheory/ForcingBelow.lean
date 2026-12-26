module

public import SetModel.Forcing.Iteration

/-!
# The forcing below a condition

* `ForcingNotion.nonempty_generic`: over a countable model every forcing notion has a generic
  filter.
* `ForcingNotion.exists_below`: the forcing below a condition `p`. Its extensions contain the
  extensions by generic filters that contain `p`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

variable {W : Type u} [L.Structure W] [IsZF W] [Countable W] {ℙ : ForcingNotion W}

theorem ForcingNotion.nonempty_generic (ℙ : ForcingNotion W) : Nonempty (Generic ℙ) :=
  let ⟨_, hp⟩ := ℙ.isPoset.1; let ⟨G, _⟩ := exists_generic ℙ hp; ⟨G⟩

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
