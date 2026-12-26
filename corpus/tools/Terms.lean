/- This command is appended to a checking copy of each module, after elaboration.
   It lists project constants in the type and the value separately. -/
open Lean in
run_cmd do
  let env ← getEnv
  let roots := [`Read, `Scope, `Recheck, `Roundtrip, `SystemChapters,
                `SystemTransitions, `SystemConstruction, `SystemPractice]
  let own := fun (n : Name) => roots.any (fun r => r.isPrefixOf n)
  for (n, info) in env.constants.map₂.toList do
    if own n then
      for (layer, t) in [("type", info.type), ("value", info.value?.getD info.type)] do
        if layer == "type" || info.value?.isSome then
          let ds := t.getUsedConstants.filter fun d => own d || (`PhilosophyLean).isPrefixOf d
          IO.println s!"AUDIT\t{n}\t{layer}\t{String.intercalate "|" (ds.toList.map toString)}"
