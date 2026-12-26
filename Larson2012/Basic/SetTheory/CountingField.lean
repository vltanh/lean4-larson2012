module

public import Mathlib.Algebra.Order.Ring.Cone
public import Mathlib.GroupTheory.MonoidLocalization.GrothendieckGroup
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# The ordered field of a semiring of natural numbers

`exists_orderedField`: a commutative semiring that behaves like the natural numbers of a model of
Peano arithmetic embeds into an ordered field.
-/

@[expose] public section

open scoped TensorProduct

namespace SetModel

universe u

/-- **The ordered field of fractions.** Let `N` be a cancellative commutative semiring without zero
divisors, in which a sum is `0` only if its terms are `0`, and in which one of two elements is the
sum of the other one and a third one. Then `N` embeds into the nonnegative elements of an ordered
field. -/
theorem exists_orderedField (N : Type u) [CommSemiring N] [IsCancelAdd N] [Nontrivial N]
    [NoZeroDivisors N] (h0 : ∀ a b : N, a + b = 0 → a = 0)
    (ht : ∀ a b : N, ∃ c, a + c = b ∨ b + c = a) :
    ∃ (K : Type u) (_ : Field K) (_ : LinearOrder K) (_ : IsStrictOrderedRing K) (ι : N →+* K),
      Function.Injective ι ∧ ∀ a, 0 ≤ ι a := by
  classical
  let Z := ℤ ⊗[ℕ] N
  let j : N →+* Z := (Algebra.TensorProduct.includeRight : N →ₐ[ℕ] Z).toRingHom
  have hj : ∀ n, j n = 1 ⊗ₜ n := fun _ => rfl
  -- the elements of `Z` are differences
  have hZ : ∀ z : Z, ∃ n, z = j n ∨ z = - j n := by
    have hsub : ∀ n m, ∃ c, j n - j m = j c ∨ j n - j m = - j c := fun n m => by
      obtain ⟨c, h | h⟩ := ht n m
      · exact ⟨c, .inr (by rw [← h, map_add]; ring)⟩
      · exact ⟨c, .inl (by rw [← h, map_add]; ring)⟩
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul a n =>
      have h1 : ∀ m : ℕ, (m : ℤ) ⊗ₜ[ℕ] n = j (m • n) := fun m => by
        rw [hj, ← TensorProduct.smul_tmul, nsmul_eq_mul, mul_one]
      rcases Int.eq_nat_or_neg a with ⟨m, rfl | rfl⟩
      · exact ⟨_, .inl (h1 m)⟩
      · exact ⟨_, .inr (by rw [TensorProduct.neg_tmul, h1])⟩
    | add x y hx hy =>
      obtain ⟨n, rfl | rfl⟩ := hx <;> obtain ⟨m, rfl | rfl⟩ := hy
      · exact ⟨n + m, .inl (map_add j n m).symm⟩
      · simpa only [sub_eq_add_neg] using hsub n m
      · simpa only [sub_eq_add_neg, add_comm] using hsub m n
      · exact ⟨n + m, .inr (by rw [map_add]; ring)⟩
  have hji : Function.Injective j := fun n m h => by
    let G := Algebra.GrothendieckAddGroup N
    let f : Z →ₗ[ℕ] G := TensorProduct.lift (LinearMap.mk₂ ℕ
      (fun (a : ℤ) (n : N) => a • (Algebra.GrothendieckAddGroup.of n : G))
      (fun a b n => add_smul a b _) (fun k a n => by simp [mul_smul])
      (fun a n m => by rw [map_add, smul_add]) fun k a n => by
        rw [map_nsmul, smul_comm])
    have hf : ∀ n, f (j n) = Algebra.GrothendieckAddGroup.of n := fun n => by
      exact (TensorProduct.lift.tmul (1 : ℤ) n).trans (one_smul ℤ _)
    exact Algebra.GrothendieckAddGroup.of_injective
      ((hf n).symm.trans ((congrArg f h).trans (hf m)))
  have hj0 : ∀ {n}, j n = 0 → n = 0 := fun h => hji (h.trans (map_zero j).symm)
  have : Nontrivial Z := hji.nontrivial
  have : NoZeroDivisors Z := ⟨fun {z w} h => by
    obtain ⟨n, hn⟩ := hZ z
    obtain ⟨m, hm⟩ := hZ w
    have h1 : j (n * m) = 0 := by
      rw [map_mul]
      rcases hn with rfl | rfl <;> rcases hm with rfl | rfl <;> simpa using h
    rcases mul_eq_zero.1 (hj0 h1) with rfl | rfl
    · exact .inl (by simpa using hn)
    · exact .inr (by simpa using hm)⟩
  have : IsDomain Z := NoZeroDivisors.to_isDomain Z
  let K := FractionRing Z
  let ι : N →+* K := (algebraMap Z K).comp j
  have hι : Function.Injective ι := (IsFractionRing.injective Z K).comp hji
  have hι0 : ∀ {n}, ι n = 0 → n = 0 := fun h => hι (h.trans (map_zero ι).symm)
  let S : Subsemiring K :=
    { carrier := {x | ∃ a b, b ≠ 0 ∧ x * ι b = ι a}
      zero_mem' := ⟨0, 1, one_ne_zero, by simp⟩
      one_mem' := ⟨1, 1, one_ne_zero, by simp⟩
      add_mem' := by
        rintro x y ⟨a, b, hb, h1⟩ ⟨c, d, hd, h2⟩
        refine ⟨a * d + c * b, b * d, mul_ne_zero hb hd, ?_⟩
        simp only [map_add, map_mul, ← h1, ← h2]; ring
      mul_mem' := by
        rintro x y ⟨a, b, hb, h1⟩ ⟨c, d, hd, h2⟩
        refine ⟨a * c, b * d, mul_ne_zero hb hd, ?_⟩
        simp only [map_mul, ← h1, ← h2]; ring }
  have hSp : S.toAddSubmonoid.IsPointed := by
    rintro x ⟨a, b, hb, h1⟩ ⟨c, d, hd, h2⟩
    have h3 : ι (a * d + c * b) = 0 := by
      simp only [map_add, map_mul, ← h1, ← h2]; ring
    have h4 := (mul_eq_zero.1 (h0 _ _ (hι0 h3))).resolve_right hd
    rw [h4, map_zero] at h1
    exact (mul_eq_zero.1 h1).resolve_right fun h => hb (hι0 h)
  have hSs : S.toAddSubmonoid.IsSpanning := fun x => by
    obtain ⟨z, w, hw, rfl⟩ := IsFractionRing.div_surjective (A := Z) x
    have hw : algebraMap Z K w ≠ 0 := fun h => nonZeroDivisors.ne_zero hw
      (IsFractionRing.injective Z K (h.trans (map_zero _).symm))
    have hw' : ∀ {m}, w = j m ∨ w = - j m → m ≠ 0 := fun {m} h h' => by
      subst h'; exact hw (by rcases h with rfl | rfl <;> simp)
    obtain ⟨a, ha⟩ := hZ z
    obtain ⟨b, hb⟩ := hZ w
    have hb' := hw' hb
    have h1 : ∀ n, ι n = algebraMap Z K (j n) := fun _ => rfl
    have h2 : algebraMap Z K (j b) ≠ 0 := fun h => hb' (hι0 h)
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> [left; right; right; left] <;>
      refine ⟨a, b, hb', ?_⟩ <;> simp only [h1, map_neg] <;> field_simp
  let _ : LinearOrder K := LinearOrder.ofAddSubmonoid hSp hSs
  have : IsOrderedRing K := IsOrderedRing.ofSubsemiring hSp
  exact ⟨K, inferInstance, inferInstance, IsOrderedRing.toIsStrictOrderedRing K, ι, hι, fun a =>
    show ι a - 0 ∈ S from ⟨a, 1, one_ne_zero, by simp⟩⟩

end SetModel
