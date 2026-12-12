import Bible.Corpus

namespace Bible

/-- Coordinates as printed, possibly invalid. Blank rows count as present. -/
def lookup : Book → Nat → Nat → Option String
  | b, c+1, v+1 => b.chapters[c]?.bind (·[v]?)
  | _, _, _ => none

/-- Bounds are dependent on both the book and the chapter. Internally zero-based. -/
structure Ref where
  book : Book
  chapter : Fin book.chapters.size
  verse : Fin book.chapters[chapter.val].size

def Ref.text (r : Ref) : String := r.book.chapters[r.chapter.val][r.verse.val]

def Ref.label (r : Ref) : String :=
  s!"{r.book.code} {r.chapter.val + 1}:{r.verse.val + 1}"

def resolve : Book → Nat → Nat → Option Ref
  | b, c+1, v+1 =>
    if h : c < b.chapters.size then
      if k : v < b.chapters[c].size then some ⟨b, ⟨c,h⟩, ⟨v,k⟩⟩
      else none
    else none
  | _, _, _ => none

theorem roundTrip (r : Ref) :
    resolve r.book (r.chapter.val + 1) (r.verse.val + 1) = some r := by
  simp [resolve, r.chapter.isLt, r.verse.isLt]

theorem lookup_correct (b : Book) (c v : Nat) :
    (resolve b c v).map Ref.text = lookup b c v := by
  cases c <;> cases v <;> simp [resolve, lookup]
  split
  · rename_i c v h
    rw [getElem?_pos b.chapters c h]
    split
    · rename_i k
      simp [Ref.text, getElem?_pos b.chapters[c] v k]
    · rename_i k
      simp [getElem?_neg b.chapters[c] v k]
  · rename_i c v h
    simp [getElem?_neg b.chapters c h]

theorem unique_location (r s : Ref) (hb : r.book = s.book)
    (hc : r.chapter.val = s.chapter.val) (hv : r.verse.val = s.verse.val) : r = s := by
  apply Option.some.inj
  rw [← roundTrip r, ← roundTrip s]
  exact congrArg (fun t : Book × Nat × Nat => resolve t.1 (t.2.1+1) (t.2.2+1))
    (Prod.ext hb (Prod.ext hc hv) :
      (r.book, r.chapter.val, r.verse.val) = (s.book, s.chapter.val, s.verse.val))

theorem book_count : canon.length = 66 := by decide

def chapterCount : Nat := (canon.map fun b => b.chapters.size).sum
def slotCount : Nat :=
  (canon.map fun b => (b.chapters.toList.map Array.size).sum).sum

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem chapter_count : chapterCount = 1189 := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem slot_count : slotCount = 31103 := by decide

theorem first : lookup .GEN 1 1 =
    some "In the beginning, God created the heavens and the earth." := by decide

theorem last : lookup .REV 22 21 =
    some "The grace of the Lord Jesus Christ be with all the saints. Amen." := by decide

end Bible
