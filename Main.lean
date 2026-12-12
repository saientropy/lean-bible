import Bible.Formula

open Bible

def audit : IO Unit := do
  let source ← IO.FS.readFile "Data/engwebp.txt"
  let mut rendered := ""
  let mut blanks := #[]
  let mut total := 0
  for b in canon do
    for c in [:b.chapters.size] do
      let vs := b.chapters[c]!
      for v in [:vs.size] do
        let some r := resolve b (c+1) (v+1) | throw (IO.userError "resolution failed")
        unless lookup b (c+1) (v+1) == some r.text do
          throw (IO.userError s!"lookup failed at {r.label}")
        rendered := rendered ++ r.label ++ " " ++ r.text ++ "\n"
        if r.text.isEmpty then blanks := blanks.push r.label
        total := total + 1
      unless (resolve b (c+1) (vs.size+1)).isNone do throw (IO.userError "invalid verse accepted")
    unless (resolve b (b.chapters.size+1) 1).isNone do throw (IO.userError "invalid chapter accepted")
  unless rendered == source do throw (IO.userError "reconstructed edition differs from input")
  unless blanks == #["LUK 17:36", "ACT 8:37", "ACT 15:34", "ACT 24:7", "ROM 16:25"] do
    throw (IO.userError "unexpected blank entries")
  IO.println s!"Verified {canon.length} books, {chapterCount} chapters, {total} entries against source."
  IO.println s!"Blank entries: {blanks}"

def main (args : List String) : IO UInt32 := do
  match args with
  | ["audit"] => audit; return 0
  | ["find", phrase] =>
    if phrase.isEmpty then return 2
    for r in concordance phrase do IO.println s!"{r.label} {r.text}"
    return 0
  | [code, coord] | ["formula", code, coord] =>
    if let some b := canon.find? (·.code == code.toUpper) then
      if let [c,v] := coord.splitOn ":" then
        if let some ch := c.toNat? then
          if let some vs := v.toNat? then
            if let some r := resolve b ch vs then
              let body := if r.text.isEmpty then "[blank in source]" else r.text
              IO.println s!"{r.label} {body}"
              if args.length == 3 then
                let f := Surface.formula r
                IO.println s!"{Surface.kind f} · {Surface.pretty f}"
              return 0
    IO.eprintln "Unknown reference. Use the edition's book code and positive chapter:verse."
    return 1
  | _ =>
    IO.eprintln "Usage: lake env lean --run Main.lean (audit | JOH 3:16 | formula GEN 1:3 | find PHRASE)"
    return 2
