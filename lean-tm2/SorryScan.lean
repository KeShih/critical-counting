import CritFPTAS
open Lean

/-! Sorry-closure scan of the root environment (audit script, not a deliverable).
For every constant defined in a `CritFPTAS.*` module: does its type/value reach `sorryAx`?
Prints `DIRECT <module> <name>` when the constant itself mentions `sorryAx`, and
`INHERITED <module> <name> via <dep>` when it only reaches it through another constant. -/

def skipMod (m : Name) : Bool :=
  let r := m.getRoot
  r == `Mathlib || r == `Init || r == `Std || r == `Lean || r == `Batteries || r == `Aesop ||
  r == `Qq || r == `Plausible || r == `ProofWidgets || r == `ImportGraph || r == `LeanSearchClient

partial def reach (env : Environment) (cache : IO.Ref (Std.HashMap Name (Option Name))) (n : Name) :
    IO (Option Name) := do
  if let some r := (← cache.get)[n]? then return r
  cache.modify (·.insert n none)
  if n == ``sorryAx then
    cache.modify (·.insert n (some n)); return some n
  let some ci := env.find? n | return none
  match env.getModuleIdxFor? n with
  | some idx =>
      if skipMod (env.header.moduleNames[idx.toNat]!) then return none
  | none => pure ()
  let mut res : Option Name := none
  for c in ci.getUsedConstantsAsSet.toList do
    if (← reach env cache c).isSome then
      res := some c
      break
  cache.modify (·.insert n res)
  return res

#eval show CoreM Unit from do
  let env ← getEnv
  let cache ← IO.mkRef ({} : Std.HashMap Name (Option Name))
  let mut direct := 0
  let mut inh := 0
  let mut total := 0
  for (n, ci) in env.constants.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let m := env.header.moduleNames[idx.toNat]!
    unless m.getRoot == `CritFPTAS do continue
    total := total + 1
    match (← reach env cache n) with
    | none => pure ()
    | some dep =>
        if ci.getUsedConstantsAsSet.contains ``sorryAx then
          direct := direct + 1
          IO.println s!"DIRECT {m} {n}"
        else
          inh := inh + 1
          IO.println s!"INHERITED {m} {n} via {dep}"
  IO.println s!"SUMMARY total={total} direct={direct} inherited={inh}"
