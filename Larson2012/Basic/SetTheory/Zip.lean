module

public import Larson2012.Basic.SetTheory.PairedSequences

/-!
# Sequences of pairs in end extensions

End embeddings commute with the function `zp a b` with the values `(a(k), b(k))`, and with the
functions `fsq t` and `snq t` of the components of the values of `t`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u v

variable {W : Type u} {U : Type v} [L.Structure W] [L.Structure U] [IsZF W] [IsZF U]
  (e : EndEmb W U)

theorem EndEmb.map_zp (a b : W) : e (zp a b) = zp (e a) (e b) := by
  unfold zp
  rw [e.map_lam (F' := fun i => opair (app (e a) i) (app (e b) i)) (fun i _ => by simp), e.map_dom]

theorem EndEmb.map_fsq' (w : W) : e (fsq w) = fsq (e w) := by
  unfold fsq
  rw [e.map_lam (F' := fun i => pfst (app (e w) i)) (fun i _ => by simp), e.map_dom]

theorem EndEmb.map_snq' (w : W) : e (snq w) = snq (e w) := by
  unfold snq
  rw [e.map_lam (F' := fun i => psnd (app (e w) i)) (fun i _ => by simp), e.map_dom]

end SetModel
