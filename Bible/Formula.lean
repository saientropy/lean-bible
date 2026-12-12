import Bible.Concordance

/-! A shallow, lossless candidate reading for each reference.
The parser is deterministic. Its semantic choices are hypotheses.
In particular, a comma does not always delimit a complete proposition. -/
namespace Bible.Surface

inductive Mode where
  | reported | question | obligation | prohibition
  deriving DecidableEq, Repr

inductive Join where
  | conjunction | contrast | condition | alternative
  deriving DecidableEq, Repr

inductive Formula where
  | blank
  | atom (words : String)
  | scoped (mode : Mode) (marker : String) (body : Formula)
  | pair (kind : Join) (introText : String) (left : Formula) (sep : String) (right : Formula)
  deriving Repr

def render : Formula → String
  | .blank => ""
  | .atom s => s
  | .scoped _ marker f => marker ++ render f
  | .pair _ start l sep r => start ++ render l ++ sep ++ render r

/-- Each occurrence is interpreted relative to a verse, so equal strings
in different settings need not denote the same thing. Scoped operators
are intensional: a quoted utterance need not be endorsed by its reporter. -/
structure Interpretation where
  atom : Ref → String → Prop
  scope : Ref → Mode → String → Formula → Prop

def holds (m : Interpretation) (r : Ref) : Formula → Prop
  | .blank => True
  | .atom s => m.atom r s
  | .scoped mode marker f => m.scope r mode marker f
  | .pair k _ p _ q =>
    match k with
    | .conjunction | .contrast => holds m r p ∧ holds m r q
    | .condition => holds m r p → holds m r q
    | .alternative => holds m r p ∨ holds m r q

def splitOnce (s sep : String) : Option (String × String) :=
  match s.splitOn sep with
  | a :: b :: rest =>
    let rhs := String.intercalate sep (b :: rest)
    if a.isEmpty || rhs.isEmpty then none else some (a, rhs)
  | _ => none

def command (s : String) : Formula := Id.run do
  for marker in ["“You shall not ", "You shall not ", "you shall not ", "“‘You shall not "] do
    if s.startsWith marker then
      return .scoped .prohibition marker (.atom (s.drop marker.length))
  for marker in ["“You shall ", "You shall ", "you shall ", "“‘You shall "] do
    if s.startsWith marker then
      return .scoped .obligation marker (.atom (s.drop marker.length))
  return .atom s

def candidate (s : String) : Formula := Id.run do
  if s.isEmpty then return .blank
  for marker in [" said, “", " said to him, “", " saying, “", " answered, “"] do
    if let some (speaker, body) := splitOnce s marker then
      if let some (speech, rest) := splitOnce body "” and " then
        return .pair .conjunction "" (.scoped .reported (speaker ++ marker) (.atom speech))
          "” and " (.atom rest)
      if let some (speech, rest) := splitOnce body "” " then
        return .pair .conjunction "" (.scoped .reported (speaker ++ marker) (.atom speech))
          "” " (.atom rest)
      return .scoped .reported (speaker ++ marker) (.atom body)
  if (s.splitOn "?").length > 1 then return .scoped .question "" (.atom s)
  for marker in ["If ", "“If ", "if ", "“‘If ", "But if ", "For if "] do
    if s.startsWith marker then
      let body := s.drop marker.length
      for sep in [", then ", ", "] do
        if let some (l, r) := splitOnce body sep then
          return .pair .condition marker (.atom l) sep (command r)
      return .atom s
  -- Keep quantifier scope opaque rather than asserting parts unconditionally.
  for word in ["whoever ", "Whoever ", "he who ", "He who ", " if ", " unless "] do
    if (s.splitOn word).length > 1 then return .atom s
  -- Avoid splitting the contents of embedded quotations.
  if (s.splitOn "“").length > 1 || (s.splitOn "”").length > 1 then return command s
  for (sep, k) in [(". ", Join.conjunction), (", but ", Join.contrast), (", or ", .alternative),
      (", and ", .conjunction), ("; and ", .conjunction)] do
    if let some (l, r) := splitOnce s sep then
      return .pair k "" (command l) sep (command r)
  return command s

/-- Guard the source by construction, including future parser changes. -/
def parse (s : String) : Formula :=
  let f := candidate s
  if render f = s then f else .atom s

def formula (r : Ref) : Formula := parse r.text

theorem lossless (s : String) : render (parse s) = s := by
  simp only [parse]
  split
  · assumption
  · rfl

theorem source_preserved (r : Ref) : render (formula r) = r.text := lossless _

theorem blank_iff (r : Ref) : formula r = .blank ↔ r.text = "" := by
  constructor
  · intro h
    rw [← source_preserved r, h]
    rfl
  · intro h
    rw [formula, h]
    rfl

def theory (m : Interpretation) : Prop := ∀ r, holds m r (formula r)

theorem modus_ponens {m : Interpretation} {r : Ref} {l q : Formula} {i s : String}
    (h : theory m) (e : formula r = .pair .condition i l s q)
    (a : holds m r l) : holds m r q := by
  have hr := h r
  rw [e, holds] at hr
  exact hr a

theorem both {m : Interpretation} {r : Ref} {l q : Formula} {i s : String}
    (h : theory m) (e : formula r = .pair .conjunction i l s q) :
    holds m r l ∧ holds m r q := by
  have hr := h r
  rw [e, holds] at hr
  exact hr

def permissive : Interpretation := ⟨fun _ _ => True, fun _ _ _ _ => True⟩

theorem satisfiable : ∃ m, theory m := by
  refine ⟨permissive, ?_⟩
  intro r
  generalize formula r = f
  induction f with
  | blank => trivial
  | atom => trivial
  | «scoped» => trivial
  | pair k i l sep q hl hq => cases k <;> simp [holds, hl, hq]

theorem scope_does_not_assert (r : Ref) (s marker : String) (mode : Mode) :
    ∃ m, holds m r (.scoped mode marker (.atom s)) ∧ ¬holds m r (.atom s) :=
  ⟨⟨fun _ _ => False, fun _ _ _ _ => True⟩, trivial, id⟩

def kind : Formula → String
  | .blank => "Blank"
  | .atom _ => "Atom"
  | .scoped .reported _ _ => "Reported"
  | .scoped .question _ _ => "Question"
  | .scoped .obligation _ _ => "Obligation"
  | .scoped .prohibition _ _ => "Prohibition"
  | .pair .conjunction .. => "Conjunction"
  | .pair .contrast .. => "Contrast"
  | .pair .condition .. => "Conditional"
  | .pair .alternative .. => "Alternative"

def pretty : Formula → String
  | .blank => "⊤ (empty entry)"
  | .atom s => "⟦" ++ s ++ "⟧"
  | .scoped m marker f =>
    let op := match m with
      | .reported => "Report[" ++ marker.trim ++ "]"
      | .question => "Question"
      | .obligation => "O"
      | .prohibition => "Forbidden"
    op ++ "(" ++ pretty f ++ ")"
  | .pair k _ l _ r =>
    let op := match k with
      | .conjunction | .contrast => " ∧ "
      | .condition => " → "
      | .alternative => " ∨ "
    "(" ++ pretty l ++ op ++ pretty r ++ ")"

/-- A concrete application of the generated implication. -/
def paul : Ref := ⟨.b1CO, ⟨14, by decide⟩, ⟨12, by decide⟩⟩

def paulReading : Formula :=
  .pair .condition "But if " (.atom "there is no resurrection of the dead")
    ", " (.atom "neither has Christ been raised.")

theorem paul_source : render paulReading = paul.text := by decide

theorem paul_inference (m : Interpretation) (h : holds m paul paulReading)
    (a : m.atom paul "there is no resurrection of the dead") :
    m.atom paul "neither has Christ been raised." := h a

end Bible.Surface
