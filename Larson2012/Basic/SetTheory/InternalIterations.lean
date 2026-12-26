module

public import SetModel.SetTheory.Skolem

/-!
# Iterated ultrapowers of a transitive set

Let `N` be a transitive set, `k ∈ N`, and `W` a set of subsets of `k`. The ultrapower `Ult(N, W)` is
formed with the functions `f ∈ N` with the domain `k`.

* `IsUltEmb N W k N' i`: `N'` is the transitive collapse of `Ult(N, W)`, and `i : N → N'` is the map
  given by the constant functions.
* `IsIteration M W k θ N i`: the sequence `⟨N_α : α ≤ θ⟩` with the maps `i_{αβ} : N_α → N_β` is the
  iteration of `M` of length `θ` by `W`: the step `N_{α+1}` is the ultrapower of `N_α` by the image
  of `W`, and `N_β` is the direct limit of the earlier stages for limit ordinals `β`.
* `IsUltEmb.unique`, `IsIteration.unique`: these conditions determine the ultrapower with its map,
  and the iteration with its maps.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

/-- The set of the functions `f ∈ N` with the domain `k`. -/
noncomputable def fnsIn (N k : V) : V := sep N fun f => IsFn f k

theorem mem_fnsIn {N k f : V} : f ∈ fnsIn N k ↔ f ∈ N ∧ IsFn f k := mem_sep (by prove_def)

@[defn] protected theorem DT.fnsIn {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DT fun c => fnsIn (f c) (g c) := by unfold SetModel.fnsIn; prove_def

/-- `N'` is the transitive collapse of the ultrapower `Ult(N, W)` of the transitive set `N`, formed
with the functions `f ∈ N` with the domain `k`, and `i : N → N'` is its embedding. The function `e`
maps `f` to its class `[f]`: the elements of `N'` are the classes, `[f] ∈ [g]` if and only if
`{ξ ∈ k | f(ξ) ∈ g(ξ)} ∈ W`, and `[f] = [g]` if and only if `{ξ ∈ k | f(ξ) = g(ξ)} ∈ W`. The value
`i(x)` is the class of the constant function with the value `x`, which belongs to `N`. -/
def IsUltEmb (N W k N' i : V) : Prop :=
  IsTrans N' ∧ IsFunc i N N' ∧ ∃ e, IsFunc e (fnsIn N k) N' ∧
    (∀ z, z ∈ N' → ∃ f, f ∈ fnsIn N k ∧ z = app e f) ∧
    (∀ f g, f ∈ fnsIn N k → g ∈ fnsIn N k →
      (app e f ∈ app e g ↔ sep k (fun ξ => app f ξ ∈ app g ξ) ∈ W) ∧
      (app e f = app e g ↔ sep k (fun ξ => app f ξ = app g ξ) ∈ W)) ∧
    ∀ x, x ∈ N → lam k (fun _ => x) ∈ N ∧ app i x = app e (lam k fun _ => x)

/-- The sequence `⟨N_α : α ≤ θ⟩` of transitive sets, with the maps `i_{αβ} : N_α → N_β` for
`α ≤ β ≤ θ`, is the iteration of `M` of length `θ` by the ultrafilter `W` on `k`. The maps commute
and preserve the membership relation in both directions, `N_0 = M`, the set `N_{α+1}` is the
transitive collapse of the ultrapower of `N_α` by `i_{0α}(W)`, formed with the functions in `N_α`,
and `i_{α,α+1}` is its embedding. For a limit ordinal `β` each element of `N_β` is a value of some
`i_{αβ}`, for `α < β`, so that `N_β` is the direct limit of the earlier sets. -/
structure IsIteration (M W k θ N i : V) : Prop where
  zero : app N ∅ = M
  trans : ∀ α, α ∈ succ θ → IsTrans (app N α)
  map : ∀ α β, β ∈ succ θ → α ∈ succ β → IsFunc (app i (opair α β)) (app N α) (app N β)
  mem_iff : ∀ α β x y, β ∈ succ θ → α ∈ succ β → x ∈ app N α → y ∈ app N α →
    (app (app i (opair α β)) x ∈ app (app i (opair α β)) y ↔ x ∈ y)
  refl : ∀ α x, α ∈ succ θ → x ∈ app N α → app (app i (opair α α)) x = x
  comp : ∀ α β γ x, γ ∈ succ θ → β ∈ succ γ → α ∈ succ β → x ∈ app N α →
    app (app i (opair β γ)) (app (app i (opair α β)) x) = app (app i (opair α γ)) x
  ult : ∀ α, α ∈ θ → IsUltEmb (app N α) (app (app i (opair ∅ α)) W) (app (app i (opair ∅ α)) k)
    (app N (succ α)) (app i (opair α (succ α)))
  lim : ∀ β z, β ∈ succ θ → IsLim β → z ∈ app N β →
    ∃ α, α ∈ β ∧ ∃ x, x ∈ app N α ∧ z = app (app i (opair α β)) x

/-- **Uniqueness of the transitive collapse.** Let `u` and `v` be maps on `S` whose ranges are
transitive, such that `u(s) ∈ u(t)` if and only if `v(s) ∈ v(t)`. Then `u` and `v` agree on `S`. -/
theorem eq_of_mem_iff {S : V → Prop} {u v : V → V}
    (hu : ∀ s, S s → ∀ z, z ∈ u s → ∃ t, S t ∧ z = u t)
    (hv : ∀ s, S s → ∀ z, z ∈ v s → ∃ t, S t ∧ z = v t)
    (h : ∀ s t, S s → S t → (u s ∈ u t ↔ v s ∈ v t))
    (hS : DP fun c : Fin 1 → V => S (c 0) := by prove_def)
    (hu' : DT fun c : Fin 1 → V => u (c 0) := by prove_def)
    (hv' : DT fun c : Fin 1 → V => v (c 0) := by prove_def) {s : V} (hs : S s) : u s = v s := by
  have hu1 : DT fun c : Fin 2 → V => u (c 1) :=
    Set.DefinableFun.comp (g := fun c (_ : Fin 1) => c 1) (fun _ => DT.var 1) hu'
  have hv1 : DT fun c : Fin 2 → V => v (c 1) :=
    Set.DefinableFun.comp (g := fun c (_ : Fin 1) => c 1) (fun _ => DT.var 1) hv'
  refine mem_induction (P := fun z => ∀ s, S s → z = u s → u s = v s)
    (.all (.imp (hS.comp₁ (.var 1)) (.imp (.eq (.var 0) hu1) (.eq hu1 hv1))))
    (fun z ih s hs hz => ext fun w => ⟨fun hw => ?_, fun hw => ?_⟩) (u s) s hs rfl
  · obtain ⟨t, ht, rfl⟩ := hu s hs w hw
    rw [ih _ (hz ▸ hw) t ht rfl]
    exact (h t s ht hs).1 hw
  · obtain ⟨t, ht, rfl⟩ := hv s hs w hw
    have h1 := (h t s ht hs).2 hw
    rwa [← ih _ (hz ▸ h1) t ht rfl]

/-- **Uniqueness of the ultrapower.** The set `N'` and the map `i` in `IsUltEmb N W k N' i` are
determined by `N`, `W` and `k`. -/
theorem IsUltEmb.unique {N W k N₁ i₁ N₂ i₂ : V} (h₁ : IsUltEmb N W k N₁ i₁)
    (h₂ : IsUltEmb N W k N₂ i₂) : N₁ = N₂ ∧ i₁ = i₂ := by
  obtain ⟨ht₁, hi₁, e₁, he₁, hs₁, hr₁, hc₁⟩ := h₁
  obtain ⟨ht₂, hi₂, e₂, he₂, hs₂, hr₂, hc₂⟩ := h₂
  have key : ∀ f, f ∈ fnsIn N k → app e₁ f = app e₂ f := fun f hf =>
    eq_of_mem_iff (S := fun f => f ∈ fnsIn N k) (u := app e₁) (v := app e₂)
      (fun f hf z hz => hs₁ z (ht₁ _ (he₁.app_mem hf) z hz))
      (fun f hf z hz => hs₂ z (ht₂ _ (he₂.app_mem hf) z hz))
      (fun f g hf hg => (hr₁ f g hf hg).1.trans (hr₂ f g hf hg).1.symm) (hs := hf)
  refine ⟨ext fun z => ⟨fun hz => ?_, fun hz => ?_⟩, hi₁.isFn.ext hi₂.isFn fun x hx => ?_⟩
  · obtain ⟨f, hf, rfl⟩ := hs₁ z hz
    exact key f hf ▸ he₂.app_mem hf
  · obtain ⟨f, hf, rfl⟩ := hs₂ z hz
    exact key f hf ▸ he₁.app_mem hf
  · obtain ⟨h1, h2⟩ := hc₁ x hx
    rw [h2, (hc₂ x hx).2, key _ (mem_fnsIn.2 ⟨h1, isFn_lam k⟩)]

/-- **Uniqueness of the iteration.** Two iterations of `M` of length `θ` by `W` have the same stages
and the same maps. -/
theorem IsIteration.unique {M W k θ N i N' i' : V} (hθ : IsOrd θ)
    (h : IsIteration M W k θ N i) (h' : IsIteration M W k θ N' i') {β : V} (hβ : β ∈ succ θ) :
    app N β = app N' β ∧
      ∀ α, α ∈ succ β → app i (opair α β) = app i' (opair α β) := by
  have hO : ∀ {β}, β ∈ succ θ → IsOrd β := fun hβ => hθ.succ.mem hβ
  have h0 : ∀ {β}, β ∈ succ θ → ∅ ∈ succ β := fun {β} hβ =>
    (isOrd_empty.mem_succ_iff (hO hβ)).2 fun z hz => (notMem_empty z hz).elim
  refine IsOrd.induction (P := fun β => β ∈ succ θ → app N β = app N' β ∧
    ∀ α, α ∈ succ β → app i (opair α β) = app i' (opair α β)) (fun β hβO ih hβ => ?_)
    (hO hβ) (by prove_def) hβ
  -- the maps of a stage to itself are the identity
  have hself : app N β = app N' β → app i (opair β β) = app i' (opair β β) := fun h1 => by
    have h2 := h'.map β β hβ (mem_succ.2 (.inr rfl))
    rw [← h1] at h2
    refine (h.map β β hβ (mem_succ.2 (.inr rfl))).isFn.ext h2.isFn fun x hx => ?_
    rw [h.refl β x hβ hx, h'.refl β x hβ (h1 ▸ hx)]
  rcases hβO.cases with rfl | ⟨η, hη, rfl⟩ | hl
  · have h1 : app N ∅ = app N' ∅ := h.zero.trans h'.zero.symm
    refine ⟨h1, fun α hα => ?_⟩
    obtain rfl := (mem_succ.1 hα).resolve_left (notMem_empty α)
    exact hself h1
  · have hηs : η ∈ succ η := mem_succ.2 (.inr rfl)
    have hηθ : η ∈ θ := by
      rcases mem_succ.1 hβ with h1 | rfl
      · exact hθ.trans hηs h1
      · exact hηs
    have hη' : η ∈ succ θ := mem_succ.2 (.inl hηθ)
    obtain ⟨h1, h2⟩ := ih η hηs hη'
    have h3 := h'.ult η hηθ
    rw [← h1, ← h2 ∅ (h0 hη')] at h3
    obtain ⟨h4, h5⟩ := (h.ult η hηθ).unique h3
    refine ⟨h4, fun α hα => ?_⟩
    rcases mem_succ.1 hα with hα' | rfl
    · have hαθ : α ∈ succ θ := hθ.succ.trans hα' hβ
      have h6 : app N α = app N' α := (ih α hα' hαθ).1
      have h7 := h'.map α _ hβ hα
      rw [← h6] at h7
      refine (h.map α _ hβ hα).isFn.ext h7.isFn fun x hx => ?_
      rw [← h.comp α η _ x hβ (mem_succ.2 (.inl hηs)) hα' hx,
        ← h'.comp α η _ x hβ (mem_succ.2 (.inl hηs)) hα' (h6 ▸ hx), h5, h2 α hα']
    · exact hself h4
  · -- the elements of the direct limit are given by the pairs of `α < β` and `x ∈ N_α`
    have hβθ : ∀ {α}, α ∈ β → α ∈ succ θ := fun hα => hθ.succ.trans hα hβ
    have hs : ∀ {α}, α ∈ β → α ∈ succ β := fun hα => mem_succ.2 (.inl hα)
    have key : ∀ α x, α ∈ β → x ∈ app N α →
        app (app i (opair α β)) x = app (app i' (opair α β)) x := fun α x hα hx => by
      have h1 := eq_of_mem_iff (S := fun p => pfst p ∈ β ∧ psnd p ∈ app N (pfst p))
        (u := fun p => app (app i (opair (pfst p) β)) (psnd p))
        (v := fun p => app (app i' (opair (pfst p) β)) (psnd p))
        (fun p hp z hz => by
          obtain ⟨α', hα', y, hy, rfl⟩ := h.lim β z hβ hl
            (h.trans β hβ _ ((h.map _ β hβ (hs hp.1)).app_mem hp.2) z hz)
          exact ⟨opair α' y, by simp [hα', hy], by simp⟩)
        (fun p hp z hz => by
          obtain ⟨α', hα', y, hy, rfl⟩ := h'.lim β z hβ hl
            (h'.trans β hβ _ ((h'.map _ β hβ (hs hp.1)).app_mem
              ((ih _ hp.1 (hβθ hp.1)).1 ▸ hp.2)) z hz)
          exact ⟨opair α' y, by simp [hα', hy, (ih α' hα' (hβθ hα')).1], by simp⟩)
        (fun p q hp hq => by
          obtain ⟨hp1, hp2⟩ := hp
          obtain ⟨hq1, hq2⟩ := hq
          generalize pfst p = α, psnd p = x, pfst q = α', psnd q = y at hp1 hp2 hq1 hq2 ⊢
          -- both elements come from the larger of the two stages
          obtain ⟨ζ, hζ, h1, h2⟩ : ∃ ζ, ζ ∈ β ∧ α ∈ succ ζ ∧ α' ∈ succ ζ := by
            have hαO := hβO.mem hp1
            have hαO' := hβO.mem hq1
            rcases hαO.mem_or_subset hαO' with h1 | h1
            · exact ⟨α', hq1, mem_succ.2 (.inl h1), mem_succ.2 (.inr rfl)⟩
            · exact ⟨α, hp1, mem_succ.2 (.inr rfl), (hαO'.mem_succ_iff hαO).2 h1⟩
          obtain ⟨h3, h4⟩ := ih ζ hζ (hβθ hζ)
          have h5 := (h.map α ζ (hβθ hζ) h1).app_mem hp2
          have h6 := (h.map α' ζ (hβθ hζ) h2).app_mem hq2
          rw [← h.comp α ζ β x hβ (hs hζ) h1 hp2, ← h.comp α' ζ β y hβ (hs hζ) h2 hq2,
            h.mem_iff ζ β _ _ hβ (hs hζ) h5 h6,
            ← h'.comp α ζ β x hβ (hs hζ) h1 ((ih α hp1 (hβθ hp1)).1 ▸ hp2),
            ← h'.comp α' ζ β y hβ (hs hζ) h2 ((ih α' hq1 (hβθ hq1)).1 ▸ hq2), ← h4 α h1,
            ← h4 α' h2, h'.mem_iff ζ β _ _ hβ (hs hζ) (h3 ▸ h5) (h3 ▸ h6)])
        (s := opair α x) (hs := by simp [hα, hx])
      simpa using h1
    have h1 : app N β = app N' β := ext fun z => ⟨fun hz => ?_, fun hz => ?_⟩
    · refine ⟨h1, fun α hα => ?_⟩
      rcases mem_succ.1 hα with hα' | rfl
      · have h2 := h'.map α β hβ hα
        rw [← (ih α hα' (hβθ hα')).1] at h2
        exact (h.map α β hβ hα).isFn.ext h2.isFn fun x hx => key α x hα' hx
      · exact hself h1
    · obtain ⟨α, hα, x, hx, rfl⟩ := h.lim β z hβ hl hz
      rw [key α x hα hx]
      exact (h'.map α β hβ (hs hα)).app_mem ((ih α hα (hβθ hα)).1 ▸ hx)
    · obtain ⟨α, hα, x, hx, rfl⟩ := h'.lim β z hβ hl hz
      have hx' : x ∈ app N α := (ih α hα (hβθ hα)).1 ▸ hx
      rw [← key α x hα hx']
      exact (h.map α β hβ (hs hα)).app_mem hx'

end SetModel
