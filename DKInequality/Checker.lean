module

public meta import Lean

/-! Statement and transitive axiom checks for the formalization. -/

public meta section

open Lean Elab Command Meta

namespace DKInequality

private def requireStandardAxioms (decl : Name) : CommandElabM Unit := do
  let bad := (← collectAxioms decl).filter fun a ↦
    a != `propext && a != `Classical.choice && a != `Quot.sound
  unless bad.isEmpty do
    throwError "{decl} uses nonstandard axioms: {bad}"

/-- Reject any axiom outside Lean's standard allowlist, including transitive dependencies. -/
elab "#require_standard_axioms " ident:ident : command => do
  let decl ← liftCoreM (Lean.resolveGlobalConstNoOverload ident)
  requireStandardAxioms decl

/-- Compare the theorem's entire type with an independently supplied proposition.
The comparison allows definitional equality and universe renaming. -/
elab "#require_theorem " ident:ident " : " expected:term : command => do
  let decl ← liftCoreM (Lean.resolveGlobalConstNoOverload ident)
  liftTermElabM do
    let ref ← Term.elabTermEnsuringType expected (mkSort .zero)
    Term.synthesizeSyntheticMVarsNoPostponing
    let ref ← instantiateMVars ref
    if ref.hasExprMVar then
      throwErrorAt expected "the reference proposition contains unresolved placeholders"
    let actual ← inferType (← mkConstWithFreshMVarLevels decl)
    unless ← withTransparency .all (isDefEq actual ref) do
      throwErrorAt ident "the type of {decl} differs from the reference proposition\nactual: {actual}\nreference: {ref}"
  requireStandardAxioms decl

end DKInequality
