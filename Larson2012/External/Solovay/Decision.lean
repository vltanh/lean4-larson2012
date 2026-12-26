module

public import Larson2012.External.Solovay.Definition

/-!
# The conditions that decide membership in a set of the Chang model

Let `U` look like an extension of `W` by `Col(ω, <κ)`, let `A` be a set of the Chang model of `U`
that is defined there from a parameter `c` of `W`, and let `ℚ` be a forcing notion of `V_κ`. For a
uniformly definable operation `F` the generic filters `k ∈ U` on `ℚ` give elements `F(k, σ)` of
`U`. Densely many conditions of `ℚ` decide whether `F(k, σ)` belongs to `A`
(`CollapseLike.exists_decision`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

namespace CollapseLike

variable {W U : Type u} [L.Structure W] [L.Structure U] [IsZFC W] [IsZFC U] [Countable W]
  [Countable U] {e : EndEmb W U} {κ : W}

/-- **Deciding membership.** The predicates `𝒯` and `𝒯'` of `W` hold for the conditions that force
the value of `F` at the generic filter and `σ` to be in the set defined from `c`, or not to be in
it. -/
theorem exists_decision (h : CollapseLike e κ) (c : W) {ℚ : ForcingNotion W} (hℚ : ℚ.P ∈ Vs κ)
    {F : ∀ M : ZModel.{u}, M → M → M} (hF : UT fun M (d : Fin 2 → M) => F M (d 0) (d 1)) (σ : W) :
    ∃ 𝒯 𝒯' : W → Prop, (DP fun d : Fin 1 → W => 𝒯 (d 0)) ∧ (DP fun d : Fin 1 → W => 𝒯' (d 0)) ∧
      (∀ q, q ∈ ℚ.P → ∃ r, Le ℚ.P ℚ.R r q ∧ (𝒯 r ∨ 𝒯' r)) ∧
      ∀ (k : Generic ℚ) (g : U), (∀ x, x ∈ g ↔ ∃ q, q ∈ k ∧ x = e q) → ∀ E : EndEmb k.Ext U,
        (∀ a, E (k.val a) = ev g (e a)) → ∀ q, q ∈ k →
          (𝒯 q → DefChang (e c) (E (F ⟨k.Ext⟩ k.gen (k.chkEmb σ)))) ∧
          (𝒯' q → ¬ DefChang (e c) (E (F ⟨k.Ext⟩ k.gen (k.chkEmb σ)))) := by
  obtain ⟨Q, hQ, hQ'⟩ := exists_formula (n := 2) (Φ := fun M d => DefMem M (d 0) (d 1))
    (by prove_up)
  have hF' : ∀ {n : ℕ} {f g : ∀ M : ZModel.{u}, (Fin n → M) → M}, UT f → UT g →
      UT fun M d => F M (f M d) (g M d) := fun {n f g} hf hg =>
    hF.subst (t := ![f, g]) fun i => by fin_cases i <;> [exact hf; exact hg]
  let P : ∀ M : ZModel.{u}, (Fin 4 → M) → Prop := fun M d => Q M (d 0) ![d 1, F M (d 2) (d 3)]
  have hP : UP P := by
    refine (hQ.subst (t := ![fun _ d => d 0, fun _ d => d 1, fun M d => F M (d 2) (d 3)])
      fun i => ?_).congr fun M d => iff_of_eq ?_
    · fin_cases i <;> [exact .var 0; exact .var 1; exact hF' (.var 2) (.var 3)]
    · refine congrArg (Q M (d 0)) (funext fun i => ?_)
      fin_cases i <;> rfl
  let v : Fin 4 → W := ![chk κ, chk c, genN ℚ.P, chk σ]
  have hv : ∀ H : Generic ℚ,
      (fun i => H.val (v i)) = ![H.chkEmb κ, H.chkEmb c, H.gen, H.chkEmb σ] := fun H =>
    funext fun i => by fin_cases i <;> rfl
  have hd : ∀ {P : ∀ M : ZModel.{u}, (Fin 4 → M) → Prop}, UP P → DP fun d : Fin 1 → W =>
      d 0 ∈ ℚ.P ∧ ∀ H : Generic ℚ, d 0 ∈ H → P ⟨H.Ext⟩ fun i => H.val (v i) := fun hP =>
    (UP.forced ℚ hP).subst (t := Fin.cons (fun d => d 0) fun i _ => v i)
      (Fin.cases (.var 0) fun i => .const _)
  refine ⟨fun q => q ∈ ℚ.P ∧ ∀ H : Generic ℚ, q ∈ H → P ⟨H.Ext⟩ fun i => H.val (v i),
    fun q => q ∈ ℚ.P ∧ ∀ H : Generic ℚ, q ∈ H → ¬ P ⟨H.Ext⟩ fun i => H.val (v i),
    hd hP, hd hP.not, fun q hq => ?_, fun k g hg E hE q hq => ?_⟩
  · obtain ⟨H, hH⟩ := exists_generic ℚ hq
    have key : ∀ {P : ∀ M : ZModel.{u}, (Fin 4 → M) → Prop}, UP P →
        P ⟨H.Ext⟩ (fun i => H.val (v i)) → ∃ r, Le ℚ.P ℚ.R r q ∧ r ∈ ℚ.P ∧
          ∀ H : Generic ℚ, r ∈ H → P ⟨H.Ext⟩ fun i => H.val (v i) := fun hP h1 => by
      obtain ⟨r, hr, h2⟩ := hP.exists_forced H v h1
      obtain ⟨s, hs, h3, h4⟩ := H.dir hH hr
      exact ⟨s, h3, H.mem_P hs, fun H' hH' => h2 H' (H'.up hH' h4)⟩
    by_cases h1 : P ⟨H.Ext⟩ fun i => H.val (v i)
    · obtain ⟨r, h2, h3⟩ := key hP h1; exact ⟨r, h2, .inl h3⟩
    · obtain ⟨r, h2, h3⟩ := key hP.not h1; exact ⟨r, h2, .inr h3⟩
  · have hEe : ∀ x, E (k.chkEmb x) = e x := fun x => by
      rw [k.chkEmb_apply, hE, e.map_chk, ev_chk]
    have h1 : P ⟨k.Ext⟩ (fun i => k.val (v i)) ↔
        DefChang (e c) (E (F ⟨k.Ext⟩ k.gen (k.chkEmb σ))) := by
      rw [hv]
      refine (hQ' (h.small_ext hℚ k hg E hE) _).trans (iff_of_eq ?_)
      refine congrArg (relP (InChang (V := U)) _) (funext fun i => ?_)
      fin_cases i <;> [exact hEe c; rfl]
    exact ⟨fun h2 => h1.1 (h2.2 k hq), fun h2 h3 => h2.2 k hq (h1.2 h3)⟩

end CollapseLike

end Larson2012
