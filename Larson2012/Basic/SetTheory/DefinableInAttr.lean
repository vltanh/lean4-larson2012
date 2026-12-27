module

public import Mathlib.Tactic.Common
public import SetModel.SetTheory.DefnAttr
public meta import SetModel.SetTheory.DefnAttr
public meta import Lean.Elab.Tactic.Basic
public meta import Lean.Meta.Tactic.Apply

/-!
# The tactic `prove_in`

`prove_in` proves goals `DefP M X P` and `DefF M X F` of
`Larson2012.Basic.SetTheory.ElementarySubmodels`: the predicate `P` or the operation `F` on the set
`M` is defined in `(M, ∈)` by a formula with a parameter in `X`. It reads the expression from the
outside in. Connectives, quantifiers bounded by `M` or by the value of an operation, equality,
membership and pairs are handled by name, any other operation or predicate by the lemmas tagged
`@[defnIn]` for its head symbol, then by the hypotheses. Goals of another kind that are not
hypotheses, such as `a ∈ X` for a parameter `a`, are left to the user.
-/

public meta section

open Lean Meta Elab Tactic

namespace SetModel.ProveIn

open SetModel.ProveDef

/-- The goals of the tactic: `(isPredicate, M, body)` for `DefP M X fun z => body` or
`DefF M X fun z => body`. -/
def targetIn? (e : Expr) : MetaM (Option (Bool × Expr × Expr)) := do
  let e := (← instantiateMVars e).consumeMData
  let isP := e.isAppOf `SetModel.DefP
  if isP || e.isAppOf `SetModel.DefF then
    let as := e.getAppArgs
    return some (isP, as[as.size - 3]!, (← etaExpand as.back!).headBeta)
  else return none

/-- The lemmas tagged `@[defnIn]`, by the head symbol of the expression that they treat. -/
initialize defnInExt : SimplePersistentEnvExtension (Name × Name) (NameMap (Array Name)) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun m (k, d) => m.insert k ((m.getD k #[]).push d)
    addImportedFn := fun as => as.foldl (init := {}) fun m a =>
      a.foldl (init := m) fun m (k, d) => m.insert k ((m.getD k #[]).push d) }

initialize registerBuiltinAttribute {
  name := `defnIn
  descr := "lemma used by `prove_in`"
  applicationTime := .afterTypeChecking
  add := fun decl _ _ => do
    let key ← MetaM.run' do
      forallTelescope (← getConstInfo decl).type fun _ concl => do
        let some (_, _, lam) ← targetIn? concl | throwError "not a lemma for `prove_in`"
        lambdaTelescope lam fun _ body => do
          let some k := (headBeta' body).getAppFn.constName? | throwError "no head symbol"
          return k
    modifyEnv fun env => defnInExt.addEntry env (key, decl) }

/-- One step of `prove_in` for a goal `DefP M X P` or `DefF M X F`. -/
def stepIn (g : MVarId) : MetaM (List MVarId) := g.withContext do
  let tgt := (← instantiateMVars (← g.getType)).consumeMData
  let some (isP, M, .lam x dom body bi) ← targetIn? tgt |
    throwError "prove_in: unexpected goal{indentExpr tgt}"
  let mk (b : Expr) : Expr := .lam x dom b bi
  let body := headBeta' body
  let g ← g.replaceTargetDefEq (mkApp tgt.appFn! (mk body))
  let withArgs (n : Name) (as : List (Name × Expr)) : MetaM (List MVarId) := do
    let c ← mkConstWithFreshMVarLevels n
    let (ms, _, _) ← forallMetaTelescopeReducing (← inferType c)
    for (a, e) in as do
      for m in ms do
        if (← m.mvarId!.getDecl).userName == a then
          unless ← isDefEq m e do throwError "prove_in: {n} does not apply"
    g.apply (mkAppN c ms) { allowSynthFailures := false }
  -- a quantifier bounded by `M` or by the value of an operation
  let quant (n n' : Name) (y : Name) (T A q : Expr) : MetaM (List MVarId) := do
    unless A.isAppOfArity ``Membership.mem 5 do throwError "prove_in: quantifier"
    let B := A.getAppArgs[3]!
    if B.hasLooseBVar 0 then throwError "prove_in: the bound of a quantifier depends on it"
    let B := B.lowerLooseBVars 1 1
    let P := mk (.lam y T q .default)
    if B == M then withArgs n [(`P, P)] else withArgs n' [(`F, mk B), (`P, P)]
  let tagged : MetaM (Option (List MVarId)) := do
    if let some k := body.getAppFn.constName? then
      for r in ((defnInExt.getState (← getEnv)).getD k #[]).reverse do
        if let some gs ← observing? (withTransparency .instances (applyConst g r)) then
          return some gs
    return none
  if !body.hasLooseBVars then
    if isP then return ← applyConst g `SetModel.DefP.const
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      let t ← instantiateMVars d.type
      if t.isAppOfArity ``Membership.mem 5 && t.appArg! == body then
        let closed ← observing? do
          for h in ← applyConst g `SetModel.DefF.const do
            unless ← h.withContext h.assumptionCore do throwError "prove_in: not in the submodel"
        if closed.isSome then return []
    if let some gs ← tagged then return gs
    return ← applyConst g `SetModel.DefF.const
  if isP then
    match body with
    | .forallE y A B _ =>
      if ← lambdaTelescope (mk A) fun _ A => isProp A then
        return ← withArgs `SetModel.DefP.imp [(`P, mk A), (`Q, mk (B.lowerLooseBVars 1 1))]
      else if let .forallE _ A' C _ := B then
        return ← quant `SetModel.DefP.all `SetModel.DefP.ball y A A' (C.lowerLooseBVars 1 1)
    | _ =>
    match body.getAppFnArgs with
    | (``Exists, #[A, .lam y _ b _]) =>
      if let (``And, #[A', q]) := b.getAppFnArgs then
        return ← quant `SetModel.DefP.ex `SetModel.DefP.bex y A A' q
    | (``And, #[p, q]) => return ← withArgs `SetModel.DefP.and [(`P, mk p), (`Q, mk q)]
    | (``Or, #[p, q]) => return ← withArgs `SetModel.DefP.or [(`P, mk p), (`Q, mk q)]
    | (``Iff, #[p, q]) => return ← withArgs `SetModel.DefP.iff [(`P, mk p), (`Q, mk q)]
    | (``Not, #[p]) => return ← withArgs `SetModel.DefP.not [(`P, mk p)]
    | (``Eq, #[_, a, b]) => return ← withArgs `SetModel.DefP.eq [(`F, mk a), (`G, mk b)]
    | (``Ne, #[_, a, b]) => return ← withArgs `SetModel.DefP.ne [(`F, mk a), (`G, mk b)]
    | (``Membership.mem, #[_, _, _, b, a]) =>
      return ← withArgs `SetModel.DefP.mem [(`F, mk a), (`G, mk b)]
    | _ => pure ()
  else
    match body.getAppFnArgs with
    | (`SetModel.opair, as) =>
      return ← withArgs `SetModel.DefF.pair [(`F, mk as[as.size - 2]!), (`G, mk as.back!)]
    | (`SetModel.pfst, as) => return ← withArgs `SetModel.DefF.fst [(`F, mk as.back!)]
    | (`SetModel.psnd, as) => return ← withArgs `SetModel.DefF.snd [(`F, mk as.back!)]
    | _ => pure ()
    if body == .bvar 0 then return ← applyConst g `SetModel.DefF.id
  if let some gs ← tagged then return gs
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    if let some gs ← observing? (withTransparency .instances (g.apply d.toExpr)) then return gs
  if body.isApp && body.appArg! != .bvar 0 && !body.appFn!.hasLooseBVars then
    if isP then return ← withArgs `SetModel.DefP.comp [(`P, body.appFn!), (`F, mk body.appArg!)]
    else return ← withArgs `SetModel.DefF.comp [(`G, body.appFn!), (`F, mk body.appArg!)]
  throwError "prove_in: no rule for{indentExpr tgt}"

/-- Proves that a predicate or an operation on a set `M` is defined in `(M, ∈)` by a formula with a
parameter in `X`. -/
elab "prove_in" : tactic => do
  let mut goals := [← getMainGoal]
  let mut left := []
  let mut fuel := 20000
  while !goals.isEmpty do
    if fuel == 0 then throwError "prove_in: too many steps"
    fuel := fuel - 1
    match goals with
    | [] => pure ()
    | g :: gs =>
      if ← g.isAssigned then goals := gs
      else if ← g.withContext g.assumptionCore then goals := gs
      else if (← g.withContext do targetIn? (← g.getType)).isSome then goals := (← stepIn g) ++ gs
      else
        left := left ++ [g]
        goals := gs
  replaceMainGoal left

end SetModel.ProveIn
