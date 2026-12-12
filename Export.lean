import Bible.Formula
open Bible Bible.Surface

def main : IO Unit := do
  for r in allRefs do
    let f := formula r
    if render (candidate r.text) != r.text then throw (IO.userError r.label)
    IO.println (r.label ++ "\t" ++ kind f ++ "\t" ++ pretty f)
