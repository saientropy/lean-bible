import Bible.Reference
namespace Bible

def blankCount (b : Book) : Nat :=
  (b.chapters.toList.map fun vs => vs.toList.countP (· == "")).sum

def expectedBlanks : Book → Nat
  | .LUK | .ROM => 1
  | .ACT => 3
  | _ => 0

set_option maxRecDepth 16384 in
set_option maxHeartbeats 160000000 in
theorem blank_profile (b : Book) : blankCount b = expectedBlanks b := by
  cases b <;> decide

theorem blank_total : (canon.map blankCount).sum = 5 := by
  rw [funext blank_profile]
  decide

theorem nonblank_total : slotCount - (canon.map blankCount).sum = 31098 := by
  rw [slot_count, blank_total]

theorem blank_locations :
    lookup .LUK 17 36 = some "" ∧ lookup .ACT 8 37 = some "" ∧
    lookup .ACT 15 34 = some "" ∧ lookup .ACT 24 7 = some "" ∧
    lookup .ROM 16 25 = some "" := by decide

end Bible
