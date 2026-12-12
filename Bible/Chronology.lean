import Bible.Argument

namespace Bible.Chronology

inductive Person where
  | adam | seth | enosh | kenan | mahalalel | jared | enoch | methuselah | lamech | noah
  deriving DecidableEq, Repr

open Person

/-- Integer years on an arbitrary common scale. A date denotes the chosen
year of an event, not a conversion to any historical calendar. -/
structure Timeline where
  birth : Person → Int
  death : Person → Int
  flood : Int

def readings (t : Timeline) : List Reading := [
  atVerse .GEN 5 3 gives t.birth seth = t.birth adam + 130,
  atVerse .GEN 5 6 gives t.birth enosh = t.birth seth + 105,
  atVerse .GEN 5 9 gives t.birth kenan = t.birth enosh + 90,
  atVerse .GEN 5 12 gives t.birth mahalalel = t.birth kenan + 70,
  atVerse .GEN 5 15 gives t.birth jared = t.birth mahalalel + 65,
  atVerse .GEN 5 18 gives t.birth enoch = t.birth jared + 162,
  atVerse .GEN 5 21 gives t.birth methuselah = t.birth enoch + 65,
  atVerse .GEN 5 25 gives t.birth lamech = t.birth methuselah + 187,
  atVerse .GEN 5 27 gives t.death methuselah = t.birth methuselah + 969,
  atVerse .GEN 5 28 gives t.birth noah = t.birth lamech + 182,
  atVerse .GEN 5 31 gives t.death lamech = t.birth lamech + 777,
  atVerse .GEN 7 6 gives t.flood = t.birth noah + 600]

/-- Genesis 5:29 identifies the son in 5:28 as Noah. Under exact year
addition the dates coincide. No cause of death follows from that equality. -/
theorem intervals (t : Timeline) : Entails (readings t)
    (t.birth noah - t.birth adam = 1056 ∧
     t.flood - t.birth adam = 1656 ∧
     t.death methuselah = t.flood ∧
     t.death lamech + 5 = t.flood) := by
  intro a
  simp only [readings, accept_cons, accept_nil, and_true, cite] at a
  omega

/-- Unspecified death dates are arbitrary in this witness. -/
def exampleTimeline (epoch : Int) : Timeline where
  birth p := epoch + match p with
    | adam => 0 | seth => 130 | enosh => 235 | kenan => 325 | mahalalel => 395
    | jared => 460 | enoch => 622 | methuselah => 687 | lamech => 874 | noah => 1056
  death p := epoch + if p = lamech then 1651 else 1656
  flood := epoch + 1656

theorem any_epoch (epoch : Int) : ∃ t, Accepts (readings t) ∧ t.birth adam = epoch := by
  refine ⟨exampleTimeline epoch, ?_⟩
  simp [readings, cite, exampleTimeline, Int.add_assoc]

end Bible.Chronology
