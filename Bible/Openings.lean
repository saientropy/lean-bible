import Bible.Reference

/-! Partial readings of the opening verse of each book. Relation labels are
shared across books. Arguments name discourse referents, so "speaker" is
scoped to a passage. These are hypotheses about a reading, never axioms. -/
namespace Bible.Openings

structure Model where
  rel : String → String → String → Prop
  before : String → String → Prop
  count : String → Nat
  blessed : String → Prop

/-- A selection of claims from 1:1, including titles and letter salutations.
"son" denotes immediate parentage here. "descendant" allows longer lines. -/
def reading (m : Model) : Book → Prop
  | .GEN => m.rel "created" "God" "heavens" ∧ m.rel "created" "God" "earth"
  | .EXO => m.rel "entered" "sons of Israel" "Egypt"
  | .LEV => m.rel "called" "LORD" "Moses" ∧ m.rel "spoke to" "LORD" "Moses"
  | .NUM => m.rel "spoke to" "LORD" "Moses" ∧ m.rel "located in" "Moses" "Sinai wilderness"
  | .DEU => m.rel "spoke to" "Moses" "all Israel"
  | .JOS => m.before "death of Moses" "commission of Joshua" ∧
            m.rel "spoke to" "LORD" "Joshua" ∧ m.rel "son" "Joshua" "Nun"
  | .JDG => m.before "death of Joshua" "Israel's inquiry" ∧ m.rel "asked" "Israel" "LORD"
  | .RUT => m.rel "during" "famine" "days of the judges"
  | .b1SA => m.rel "son" "Elkanah" "Jeroham" ∧ m.rel "son" "Jeroham" "Elihu"
  | .b2SA => m.count "David's days in Ziklag on return" = 2
  | .b1KI => m.rel "condition" "David" "old" ∧ ¬ m.rel "could get" "David" "warmth"
  | .b2KI => m.before "death of Ahab" "Moab's rebellion" ∧ m.rel "rebelled against" "Moab" "Israel"
  | .b1CH => m.before "listing of Adam" "listing of Seth" ∧ m.before "listing of Seth" "listing of Enosh"
  | .b2CH => m.rel "son" "Solomon" "David" ∧ m.rel "with" "LORD" "Solomon"
  | .EZR => m.rel "king of" "Cyrus" "Persia" ∧ m.rel "issued" "Cyrus" "written proclamation"
  | .NEH => m.rel "son" "Nehemiah" "Hacaliah"
  | .EST => m.count "provinces of Ahasuerus" = 127
  | .JOB => m.rel "lived in" "Job" "Uz" ∧ m.rel "feared" "Job" "God" ∧ m.rel "shunned" "Job" "evil"
  | .PSA => ∀ x, ¬ m.rel "walks in" x "wicked counsel" →
      ¬ m.rel "stands on" x "sinners' path" → ¬ m.rel "sits in" x "scoffers' seat" → m.blessed x
  | .PRO => m.rel "son" "Solomon" "David" ∧ m.rel "attributed to" "Proverbs" "Solomon"
  | .ECC => m.rel "son" "Preacher" "David" ∧ m.rel "king in" "Preacher" "Jerusalem"
  | .SOL => m.rel "attributed to" "Song of songs" "Solomon"
  | .ISA => m.rel "son" "Isaiah" "Amoz" ∧ m.rel "vision concerning" "Isaiah" "Judah and Jerusalem"
  | .JER => m.rel "son" "Jeremiah" "Hilkiah"
  | .LAM => m.before "city full" "city solitary"
  | .EZE => m.rel "saw" "Ezekiel speaker" "visions of God"
  | .DAN => m.rel "king of" "Nebuchadnezzar" "Babylon" ∧ m.rel "besieged" "Nebuchadnezzar" "Jerusalem"
  | .HOS => m.rel "son" "Hosea" "Beeri" ∧ m.rel "word to" "LORD" "Hosea"
  | .JOE => m.rel "son" "Joel" "Pethuel" ∧ m.rel "word to" "LORD" "Joel"
  | .AMO => m.rel "among" "Amos" "herdsmen of Tekoa" ∧ m.rel "vision concerning" "Amos" "Israel"
  | .OBA => m.rel "spoke concerning" "Lord GOD" "Edom"
  | .JON => m.rel "son" "Jonah" "Amittai" ∧ m.rel "word to" "LORD" "Jonah"
  | .MIC => m.rel "word to" "LORD" "Micah" ∧ m.rel "from" "Micah" "Morasheth"
  | .NAH => m.rel "vision concerning" "Nahum" "Nineveh"
  | .HAB => m.rel "office" "Habakkuk" "prophet" ∧ m.rel "saw" "Habakkuk" "revelation"
  | .ZEP => m.rel "son" "Zephaniah" "Cushi" ∧ m.rel "son" "Cushi" "Gedaliah"
  | .HAG => m.count "month of Haggai opening in Darius year two" = 6 ∧ m.rel "office" "Haggai" "prophet"
  | .ZEC => m.count "month of Zechariah opening in Darius year two" = 8 ∧ m.rel "office" "Zechariah" "prophet"
  | .MAL => m.rel "word to" "LORD" "Israel" ∧ m.rel "word through" "LORD" "Malachi"
  | .MAT => m.rel "descendant" "Jesus" "David" ∧ m.rel "descendant" "Jesus" "Abraham"
  | .MAR => m.rel "Son of God title" "Jesus" "God"
  | .LUK => m.rel "undertook" "many" "ordered narrative"
  | .JOH => m.rel "with" "Word" "God" ∧ m.rel "predicated of" "God" "Word"
  | .ACT => m.rel "concerns" "first book" "Jesus' deeds" ∧ m.rel "concerns" "first book" "Jesus' teaching"
  | .ROM => m.rel "servant" "Paul" "Jesus" ∧ m.rel "called as" "Paul" "apostle"
  | .b1CO => m.rel "called as" "Paul" "apostle" ∧ m.rel "co-sender" "Sosthenes" "1 Corinthians"
  | .b2CO => m.rel "apostle of" "Paul" "Jesus" ∧ m.rel "co-sender" "Timothy" "2 Corinthians"
  | .GAL => m.rel "office" "Paul" "apostle" ∧ ¬ m.rel "commissioned by" "Paul" "men"
  | .EPH => m.rel "apostle of" "Paul" "Jesus" ∧ m.rel "addressed to" "Ephesians" "saints at Ephesus"
  | .PHI => m.rel "servant" "Paul" "Jesus" ∧ m.rel "servant" "Timothy" "Jesus"
  | .COL => m.rel "apostle of" "Paul" "Jesus" ∧ m.rel "co-sender" "Timothy" "Colossians"
  | .b1TH | .b2TH => ∀ x, x = "Paul" ∨ x = "Silvanus" ∨ x = "Timothy" →
      m.rel "addresses" x "assembly of the Thessalonians"
  | .b1TI => m.rel "apostle of" "Paul" "Jesus"
  | .b2TI => m.rel "apostle of" "Paul" "Jesus" ∧ m.rel "according to" "Paul's apostleship" "promise of life"
  | .TIT => m.rel "servant" "Paul" "God" ∧ m.rel "apostle of" "Paul" "Jesus"
  | .PHM => m.rel "prisoner of" "Paul" "Jesus" ∧ m.rel "co-sender" "Timothy" "Philemon"
  | .HEB => m.rel "spoke through" "God" "prophets" ∧ m.rel "spoke to" "God" "fathers"
  | .JAM => m.rel "servant" "James" "God" ∧ m.rel "servant" "James" "Jesus"
  | .b1PE => m.rel "apostle of" "Peter" "Jesus"
  | .b2PE => m.rel "servant" "Peter" "Jesus" ∧ m.rel "apostle of" "Peter" "Jesus"
  | .b1JO => m.rel "heard" "1 John witnesses" "that which was from the beginning" ∧
      m.rel "saw" "1 John witnesses" "that which was from the beginning"
  | .b2JO => m.rel "loves in truth" "2 John elder" "chosen lady" ∧
      m.rel "loves in truth" "2 John elder" "her children"
  | .b3JO => m.rel "loves in truth" "3 John elder" "Gaius"
  | .JUD => m.rel "servant" "Jude" "Jesus" ∧ m.rel "brother" "Jude" "James"
  | .REV => m.rel "gave revelation to" "God" "Jesus" ∧ m.rel "servant" "John" "Jesus"

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem opening_present (b : Book) : (lookup b 1 1).isSome = true ∧ lookup b 1 1 ≠ some "" := by
  cases b <;> decide

variable {m : Model}

theorem prophetic_order (h : reading m .HAG) (z : reading m .ZEC) :
    m.count "month of Haggai opening in Darius year two" + 2 =
    m.count "month of Zechariah opening in Darius year two" := by
  rw [show m.count _ = 6 from h.1, show m.count _ = 8 from z.1]

theorem shared_lineage (h : reading m .b2CH) (j : reading m .MAT)
    (child : ∀ x y, m.rel "son" x y → m.rel "descendant" x y) :
    ∃ ancestor, m.rel "descendant" "Solomon" ancestor ∧ m.rel "descendant" "Jesus" ancestor :=
  ⟨"David", child _ _ h.1, j.1⟩

theorem common_service (p : reading m .PHI) (j : reading m .JAM) (u : reading m .JUD) :
    ∀ x ∈ ["Paul", "Timothy", "James", "Jude"], m.rel "servant" x "Jesus" := by
  intro x hx
  simp at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact p.1
  · exact p.2
  · exact j.2
  · exact u.1

/-- A witness of joint satisfiability. This coarse interpretation has no
historical force. In particular no ordering laws are imposed on "before". -/
def witness : Model where
  rel := fun r _ _ => r ≠ "could get" ∧ r ≠ "commissioned by"
  before := fun _ _ => True
  blessed := fun _ => True
  count := fun label =>
    if label = "provinces of Ahasuerus" then 127
    else if label = "month of Haggai opening in Darius year two" then 6
    else if label = "month of Zechariah opening in Darius year two" then 8
    else 2

set_option maxHeartbeats 2000000 in
theorem compatible : ∃ m, ∀ b, reading m b := by
  refine ⟨witness, ?_⟩
  intro b
  cases b <;> simp [reading, witness]

end Bible.Openings
