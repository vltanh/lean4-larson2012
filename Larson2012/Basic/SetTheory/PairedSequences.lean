module

public import SetModel.UniversallyBaire.RealQuantifiers
public import SetModel.UniversallyBaire.SuslinSets

/-!
# Sequences of pairs

For functions `a : l → A` and `b : l → B`, the function `zp a b` has the value `(a(k), b(k))` at
`k`. Its components are `fsq (zp a b) = a` and `snq (zp a b) = b`, and it commutes with
restrictions. End embeddings commute with `zp`, `fsq` and `snq`.
-/

@[expose] public section

namespace SetModel

universe u v

variable {V : Type u} [L.Structure V] [IsZF V] {a b l m t A B : V}

theorem isFunc_zp_prod (ha : IsFunc a l A) (hb : IsFunc b l B) : IsFunc (zp a b) l (prod A B) := by
  have h : IsFn (zp a b) l := by rw [zp, ha.dom_eq]; exact isFn_lam _
  exact h.isFunc fun k hk => by
    rw [zp, ha.dom_eq, app_lam hk]; exact opair_mem_prod.2 ⟨ha.app_mem hk, hb.app_mem hk⟩

theorem app_zp_of_isFunc {k : V} (ha : IsFunc a l A) (hk : k ∈ l) :
    app (zp a b) k = opair (app a k) (app b k) := by rw [zp, ha.dom_eq, app_lam hk]

theorem fsq_zp (ha : IsFunc a l A) (hb : IsFunc b l B) : fsq (zp a b) = a :=
  (isFunc_fsq (isFunc_zp_prod ha hb)).ext ha fun k hk => by
    rw [app_fsq (isFunc_zp_prod ha hb) hk, app_zp_of_isFunc ha hk, pfst_opair]

theorem snq_zp (ha : IsFunc a l A) (hb : IsFunc b l B) : snq (zp a b) = b :=
  (isFunc_snq (isFunc_zp_prod ha hb)).ext hb fun k hk => by
    rw [app_snq (isFunc_zp_prod ha hb) hk, app_zp_of_isFunc ha hk, psnd_opair]

theorem rst_zp_of_subset (ha : IsFunc a l A) (hb : IsFunc b l B) (hm : m ⊆ l) :
    rst (zp a b) m = zp (rst a m) (rst b m) :=
  ((isFunc_zp_prod ha hb).rst hm).ext (isFunc_zp_prod (ha.rst hm) (hb.rst hm)) fun k hk => by
    rw [(isFunc_zp_prod ha hb).app_rst hm hk, app_zp_of_isFunc ha (hm k hk),
      app_zp_of_isFunc (ha.rst hm) hk, ha.app_rst hm hk, hb.app_rst hm hk]

theorem zp_fsq_snq (ht : IsFunc t l (prod A B)) : zp (fsq t) (snq t) = t :=
  (isFunc_zp_prod (isFunc_fsq ht) (isFunc_snq ht)).ext ht fun k hk => by
    rw [app_zp_of_isFunc (isFunc_fsq ht) hk, app_fsq ht hk, app_snq ht hk]
    obtain ⟨x, y, -, -, h⟩ := mem_prod.1 (ht.app_mem hk)
    rw [h, pfst_opair, psnd_opair]

section EndEmb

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

end EndEmb

end SetModel
