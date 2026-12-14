import PhilosophyLean
import Lean

open Lean

-- 输出编译后声明直接引用的项目常量。分别记录类型和证明项中的依赖。
run_cmd do
  let env ← getEnv
  for (n, info) in env.constants.toList do
    if (`PhilosophyLean).isPrefixOf n then
      for (layer, t) in [("type", info.type), ("value", info.value?.getD info.type)] do
        if layer == "type" || info.value?.isSome then
          let ds := t.getUsedConstants.filter (fun d => (`PhilosophyLean).isPrefixOf d)
          if !ds.isEmpty then
            IO.println s!"{n}\t{layer}\t{String.intercalate "|" (ds.toList.map toString)}"
