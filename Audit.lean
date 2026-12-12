import Bible
import Lean

open Lean

/- Inspect transitive dependencies, including automatically generated theorems. -/
run_cmd do
  let env ← getEnv
  let mut count := 0
  for (name, info) in env.constants do
    unless (`Bible).isPrefixOf name do continue
    unless info.isTheorem do continue
    for ax in ← collectAxioms name do
      unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    count := count + 1
  unless count ≥ 62 do throwError "Only {count} theorems loaded"
  logInfo m!"Checked {count} theorem declarations, including generated declarations."
