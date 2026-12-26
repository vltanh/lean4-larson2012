module

public import SetModel.Forcing.Iteration
public import SetModel.SetTheory.Choice

/-!
# The maximal principle

If a uniformly definable predicate of names has a witness in every generic extension of a countable
model of ZFC, then one name is a witness in all of them (`exists_name_forall`).

The name is built from an enumeration of the conditions: for each condition `p` choose a condition
`q ≤ p` and a name that `q` forces to be a witness. The value of the new name in `V[G]` is the value
of the name chosen for the first of these `q` that belongs to `G`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] [Countable V] {n : ℕ}

omit [Countable V] in
/-- **The mixing of names.** For a family of conditions `q ξ` (`ξ < α`) that is predense, and names
`c ξ`, some name has in every generic extension the value of `c ξ`, for some `ξ` with `q ξ ∈ G`. -/
theorem exists_mixed_name (ℙ : ForcingNotion V) {α : V} (hα : IsOrd α) {q c : V → V}
    (hd : ∀ p, p ∈ ℙ.P → ∃ ξ r, ξ ∈ α ∧ Le ℙ.P ℙ.R r p ∧ Le ℙ.P ℙ.R r (q ξ))
    (hq : DT fun x : Fin 1 → V => q (x 0) := by prove_def)
    (hc : DT fun x : Fin 1 → V => c (x 0) := by prove_def) :
    ∃ a, ∀ G : Generic ℙ, ∃ ξ, ξ ∈ α ∧ q ξ ∈ G ∧ G.val a = G.val (c ξ) := by
  have hq' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun x => q (f x) := fun hf =>
    hq.subst fun _ => hf
  have hc' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun x => c (f x) := fun hf =>
    hc.subst fun _ => hf
  let P := ℙ.P
  let R := ℙ.R
  -- `r` is below `q ξ`, and incompatible with the earlier conditions
  let First : V → V → Prop := fun r ξ =>
    Le P R r (q ξ) ∧ ∀ η, η ∈ ξ → ¬ ∃ t, Le P R t r ∧ Le P R t (q η)
  obtain ⟨T, hT, hT'⟩ := exists_nclosed P (nm (prod (repl α c) P))
  let τ : V := sep (prod T P) fun z => ∃ ξ, ξ ∈ α ∧ First (psnd z) ξ ∧
    ∃ s, NE P (c ξ) (pfst z) s ∧ Le P R (psnd z) s
  have hτ : ∀ d r, opair d r ∈ τ ↔ (d ∈ T ∧ r ∈ P) ∧ ∃ ξ, ξ ∈ α ∧ First r ξ ∧
      ∃ s, NE P (c ξ) d s ∧ Le P R r s := fun d r => by
    rw [mem_sep (by simp only [First]; prove_def), opair_mem_prod, pfst_opair, psnd_opair]
  refine ⟨nm τ, fun G => ?_⟩
  obtain ⟨r, hr, ξ, hξ, h1⟩ := G.meets' (D := fun r => ∃ ξ, ξ ∈ α ∧ First r ξ)
      (by simp only [First]; prove_def) fun p hp => by
    obtain ⟨ξ₀, r₀, h1, h2, h3⟩ := hd p hp
    obtain ⟨ξ, hξ, ⟨h4, r, h5, h6⟩, h7⟩ := (hα.mem h1).exists_least
      (P := fun ξ => ξ ∈ α ∧ ∃ r, Le P R r p ∧ Le P R r (q ξ)) ⟨h1, r₀, h2, h3⟩ (by prove_def)
    exact ⟨r, h5, ξ, h4, h6, fun η hη ⟨t, h8, h9⟩ =>
      h7 η hη ⟨hα.trans hη h4, t, ℙ.isPoset.trans h8 h5, h9⟩⟩
  have hu : ∀ r' ξ', r' ∈ G → ξ' ∈ α → First r' ξ' → ξ' = ξ := fun r' ξ' hr' hξ' h2 => by
    obtain ⟨t, -, h3, h4⟩ := G.dir hr hr'
    rcases (hα.mem hξ').trichotomy (hα.mem hξ) with h | h | h
    · exact (h1.2 _ h ⟨t, h3, ℙ.isPoset.trans h4 h2.1⟩).elim
    · exact h
    · exact (h2.2 _ h ⟨t, h4, ℙ.isPoset.trans h3 h1.1⟩).elim
  refine ⟨ξ, hξ, G.up hr h1.1, SetModel.ext fun y => ?_⟩
  rw [G.mem_val, G.mem_val]
  constructor
  · rintro ⟨d, r', h2, h3, rfl⟩
    obtain ⟨-, ξ', h4, h5, s, h6, h7⟩ := (hτ d r').1 (NE_nm.1 h2).2
    obtain rfl := hu r' ξ' h3 h4 h5
    exact ⟨d, s, h6, G.up h3 h7, rfl⟩
  · rintro ⟨d, s, h2, h3, rfl⟩
    obtain ⟨t, ht, h4, h5⟩ := G.dir hr h3
    have h6 : c ξ ∈ T := hT' _ hT _ _ (NE_nm.2 ⟨h2.1, opair_mem_prod.2 ⟨mem_repl_of_mem hξ, h2.1⟩⟩)
    refine ⟨d, t, NE_nm.2 ⟨h4.1, (hτ d t).2 ⟨⟨hT' _ h6 _ _ h2, h4.1⟩, ξ, hξ,
      ⟨ℙ.isPoset.trans h4 h1.1, fun η hη ⟨w, h7, h8⟩ => h1.2 η hη
        ⟨w, ℙ.isPoset.trans h7 h4, h8⟩⟩, s, h2, h5⟩⟩, ht, rfl⟩

/-- **The maximal principle.** If a uniformly definable predicate of the values of the names `v` has
a witness in every generic extension, then one name is a witness in all generic extensions. -/
theorem exists_name_forall (ℙ : ForcingNotion V) {Q : ∀ M : ZModel.{u}, (Fin (n + 1) → M) → Prop}
    (hQ : UP.{u} Q) (v : Fin n → V)
    (h : ∀ G : Generic ℙ, ∃ y : G.Ext, Q ⟨G.Ext⟩ (Fin.cons y fun i => G.val (v i))) :
    ∃ a : V, ∀ G : Generic ℙ, Q ⟨G.Ext⟩ (Fin.cons (G.val a) fun i => G.val (v i)) := by
  have hv : ∀ (G : Generic ℙ) (a : V), (Fin.cons (G.val a) fun i => G.val (v i) : Fin (n + 1) →
      G.Ext) = fun i => G.val ((Fin.cons a v : Fin (n + 1) → V) i) := fun G a =>
    funext (Fin.cases rfl fun _ => rfl)
  let F : V → V → Prop := fun q a =>
    q ∈ ℙ.P ∧ ∀ H : Generic ℙ, q ∈ H → Q ⟨H.Ext⟩ fun i => H.val ((Fin.cons a v : Fin _ → V) i)
  have hF : DP fun c : Fin 2 → V => F (c 0) (c 1) := by
    refine ((hQ.forced ℙ).subst (t := Fin.cons (fun c : Fin 2 → V => c 0)
      (Fin.cons (fun c => c 1) fun i _ => v i)) (Fin.cases (.var 0) (Fin.cases (.var 1)
        fun i => .const _))).congr fun c => and_congr_right fun _ => forall_congr' fun H =>
          imp_congr_right fun _ => iff_of_eq (congrArg _ (funext (Fin.cases rfl fun _ => rfl)))
  have hF' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => F (f c) (g c) :=
    fun hf hg => DP.comp₂ hF hf hg
  obtain ⟨f, -, hf⟩ := exists_fn (R := fun p z => ∃ q a, z = opair q a ∧ Le ℙ.P ℙ.R q p ∧ F q a)
    ℙ.P (fun p hp => by
      obtain ⟨G, hG⟩ := exists_generic ℙ hp
      obtain ⟨y, hy⟩ := h G
      obtain ⟨a, rfl⟩ := G.val_surjective y
      rw [hv] at hy
      obtain ⟨q, hq, h1⟩ := hQ.exists_forced G _ hy
      obtain ⟨r, -, h2, h3⟩ := G.dir hG hq
      exact ⟨_, r, a, rfl, h2, h2.1, fun H hH => h1 H (H.up hH h3)⟩) (by prove_def)
  obtain ⟨α, e, hα, he, hr, -⟩ := exists_ordinal_enum ℙ.P
  have he' : ∀ ξ, ξ ∈ α → app e ξ ∈ ℙ.P := fun ξ hξ => hr ▸ he.app_mem hξ
  obtain ⟨a, ha⟩ := exists_mixed_name ℙ hα (q := fun ξ => pfst (app f (app e ξ)))
    (c := fun ξ => psnd (app f (app e ξ))) (fun p hp => by
      obtain ⟨ξ, hξ⟩ := mem_ran.1 (hr.symm ▸ hp)
      have h1 := (opair_mem_prod.1 (he.1 _ hξ)).1
      obtain rfl := (he.opair_mem_iff h1).1 hξ
      obtain ⟨q, a, h2, h3, -⟩ := hf _ hp
      exact ⟨ξ, q, h1, h3, by rw [h2, pfst_opair]; exact ℙ.isPoset.refl h3.1⟩)
  refine ⟨a, fun G => ?_⟩
  obtain ⟨ξ, hξ, h1, h2⟩ := ha G
  obtain ⟨q, c, h3, -, h4⟩ := hf _ (he' ξ hξ)
  rw [h3, pfst_opair] at h1
  rw [h2, h3, psnd_opair, hv]
  exact h4.2 G h1

end SetModel
