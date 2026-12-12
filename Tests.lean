import Bible
open Bible
set_option maxRecDepth 8192

example : resolve .GEN 0 1 = none := rfl
example : resolve .GEN 1 0 = none := rfl
example : resolve .REV 22 22 = none := by rfl
example : lookup .ACT 8 37 = some "" := by decide
example : lookup .JOH 11 35 = some "Jesus wept." := by decide
example : lookup .PSA 119 176 ≠ none := by decide
example : lookup .PSA 119 177 = none := by decide
example : lookup .b2JO 2 1 = none := by decide

#print axioms Bible.slot_count
#print axioms Bible.unique_location
#print axioms Bible.concordance_spec
#print axioms Bible.Openings.compatible
#print axioms Bible.Chronology.intervals
#print axioms Bible.Ethics.same_constraints
#print axioms Bible.Resurrection.consequences
#print axioms Bible.Nineveh.coherent
#print axioms Bible.SecondJohn.covers
#print axioms Bible.SecondJohn.loved_child
#print axioms Bible.nonblank_total
#print axioms Bible.Surface.source_preserved
#print axioms Bible.Gospel.judgment_iff
#print axioms Bible.Gospel.shared_promise
#guard Bible.Surface.pretty (Bible.Surface.formula Bible.Surface.paul) ==
  Bible.Surface.pretty Bible.Surface.paulReading
