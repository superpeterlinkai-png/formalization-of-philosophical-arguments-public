import Lean

/-! tools/replay.py appends these definitions to the proof file, then calls checkLine. -/
open Lean Meta Elab Command
namespace ReplayAudit
def oldStem := `PhilosophyLean.Frege.Book.Original133
def newStem := `FregeReplay

/-- 对照代入完成的结论，在分离两支和概括下递归核对。 -/
partial def walk (e t : Expr) : MetaM String := do
  let u := (← inferType e).consumeMData
  let v := (← inferType t).consumeMData
  unless u.isAppOf (oldStem ++ `D) && v.isAppOf (newStem ++ `Proof) do
    throwError "expected two derivations, got {u} and {v}"
  unless ← isDefEq u.appArg! v.appArg! do
    throwError "premises or result differ {u.appArg!} {v.appArg!}"
  let f := e.getAppFn.constName!
  let g := t.getAppFn.constName!
  let n := f.getString!
  unless (g.getString! == n && ((f.getPrefix == oldStem && g.getPrefix == newStem &&
      n.startsWith "n" && (n.drop 1).toNat?.isSome) ||
      (f.getPrefix == oldStem ++ `D && g.getPrefix == newStem ++ `Proof))) do
    throwError "unexpected transition {f} {g}"
  if n == "mp" then
    let main ← walk e.appFn!.appArg! t.appFn!.appArg!
    let minor ← walk e.appArg! t.appArg!
    return "mp(" ++ main ++ "," ++ minor ++ ")"
  if ["g₀","g₁","g₂"].contains n then
    let left := e.appArg!
    let right := t.appArg!
    let a ← whnf (← inferType left)
    let b ← whnf (← inferType right)
    unless ← isDefEq a.bindingDomain! b.bindingDomain! do
      throwError "different ranges"
    return ← withLocalDeclD `i a.bindingDomain! fun i => do
      let bdy ← walk (left.beta #[i]) (right.beta #[i])
      return n ++ "(" ++ bdy ++ ")"
  return n

def checkLine (i : Nat) : MetaM Unit := do
  let n := "n" ++ toString i
  let old ← getConstInfo (Name.str oldStem n)
  let alt ← getConstInfo (Name.str newStem n)
  forallTelescope old.type fun xs _ => do
    let names : Array Name ← xs.mapM fun x => do return (← x.fvarId!.getDecl).userName
    let X := xs[(names.findIdx? (· == `A)).getD xs.size]?.getD (mkConst `Unit)
    let lang := mkApp (mkConst `FregeReplay.semantics) X
    let mut cursor := alt.type
    let mut args := #[]
    while cursor.isForall do
      let fld := cursor.bindingName!
      let x ← match fld with
      | `L => pure lang
      | `B => pure (mkApp (mkConst `FregeReplay.Bind.obj) lang)
      | `E => pure (mkApp (mkConst `FregeReplay.Compare.obj) lang)
      | _ => match xs[(names.findIdx? (· == fld)).getD xs.size]? with
        | some y => pure y
        | none => throwError "unexpected binder {n} {fld}"
      unless ← isDefEq (← inferType x) cursor.bindingDomain! do
        throwError "range error {n} {fld}"
      args := args.push x
      cursor := cursor.bindingBody!.instantiate1 x
    let trace ← walk (old.value!.beta xs) (alt.value!.beta args)
    IO.println s!"params {i} {names.toList}"
    IO.println s!"trace {i} {trace}"
    IO.println s!"used {i} {alt.value!.getUsedConstants.toList ++ old.value!.getUsedConstants.toList}"
end ReplayAudit
namespace ReplayAudit
/-- 取具名实例的实际指标。先在保留各缩写的位置上比较，再由 rfl 核对全展开。 -/
def checkSign (i : Nat) : MetaM Unit := do
  let actual ← getConstInfo (Name.str `Row ("line" ++ toString i))
  let expected ← getConstInfo (Name.str `Row ("shape" ++ toString i))
  let ty := actual.type.consumeMData
  unless ty.isAppOf (newStem ++ `Proof) do throwError "missing proof at {i}"
  let tagged := ty.appArg!.replace fun t =>
    if t.isConst && t.constName!.getPrefix == newStem &&
       ["H", "S", "W", "U", "C"].contains t.constName!.getString! then
      some (mkConst (Name.str (newStem ++ `Sign) t.constName!.getString!))
    else none
  let result := mkApp tagged (mkNatLit 0)
  check result
  unless ← isDefEq result expected.value! do throwError "symbol position: line {i}"
  IO.println s!"sign {i}"
end ReplayAudit
