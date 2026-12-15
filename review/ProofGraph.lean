import Lean

/-!
For the manuscript figure, find the dependencies among a selection of
declarations. As in CheckDependencies.lean, traverse compiled types and
proofs, including private helpers. Output goes from input to result.
-/
open Lean

private def inProject (n : Name) : Bool :=
  (`Maass).isPrefixOf n || n.toString.startsWith "_private.Maass." ||
  (`Spectra).isPrefixOf n || n.toString.startsWith "_private.Spectra."

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `Maass}, {module := `Maass.Unconditional}] {}
  let names := args.map String.toName
  let mut cache : Std.HashMap Name (List Name) := {}
  for n in names do
    unless env.contains n do throw <| IO.userError s!"Missing declaration {n}"
  for root in names do
    let mut seen : NameSet := {}
    let mut pending := [root]
    while !pending.isEmpty do
      let n := pending.head!
      pending := pending.tail!
      if seen.contains n then continue
      seen := seen.insert n
      if let some children := cache[n]? then
        pending := children ++ pending
      else
        let some ci := env.find? n | throw <| IO.userError s!"Unknown declaration {n}"
        let mut children := []
        for next in ci.getUsedConstantsAsSet do
          if inProject next then children := next :: children
        cache := cache.insert n children
        pending := children ++ pending
    for n in names do
      if n != root && seen.contains n then IO.println s!"{n} {root}"
