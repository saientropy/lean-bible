import Bible.Argument

namespace Bible.Ethics

/-- A simplified model of compliance. These predicates describe conduct,
and the norm is a separate condition on conduct. -/
structure Conduct where
  otherGods : Prop
  makesIdol : Prop
  worshipsIdol : Prop
  misusesName : Prop
  keepsSabbathHoly : Prop
  householdWorksOnSabbath : Prop
  honorsFather : Prop
  honorsMother : Prop
  murders : Prop
  commitsAdultery : Prop
  steals : Prop
  bearsFalseWitness : Prop
  covets : Prop

def exodus (a : Conduct) : List Reading := [
  atVerse .EXO 20 3 gives ¬a.otherGods,
  atVerse .EXO 20 4 gives ¬a.makesIdol,
  atVerse .EXO 20 5 gives ¬a.worshipsIdol,
  atVerse .EXO 20 7 gives ¬a.misusesName,
  atVerse .EXO 20 8 gives a.keepsSabbathHoly,
  atVerse .EXO 20 10 gives ¬a.householdWorksOnSabbath,
  atVerse .EXO 20 12 gives (a.honorsFather ∧ a.honorsMother),
  atVerse .EXO 20 13 gives ¬a.murders,
  atVerse .EXO 20 14 gives ¬a.commitsAdultery,
  atVerse .EXO 20 15 gives ¬a.steals,
  atVerse .EXO 20 16 gives ¬a.bearsFalseWitness,
  atVerse .EXO 20 17 gives ¬a.covets]

def deuteronomy (a : Conduct) : List Reading := [
  atVerse .DEU 5 7 gives ¬a.otherGods,
  atVerse .DEU 5 8 gives ¬a.makesIdol,
  atVerse .DEU 5 9 gives ¬a.worshipsIdol,
  atVerse .DEU 5 11 gives ¬a.misusesName,
  atVerse .DEU 5 12 gives a.keepsSabbathHoly,
  atVerse .DEU 5 14 gives ¬a.householdWorksOnSabbath,
  atVerse .DEU 5 16 gives (a.honorsFather ∧ a.honorsMother),
  atVerse .DEU 5 17 gives ¬a.murders,
  atVerse .DEU 5 18 gives ¬a.commitsAdultery,
  atVerse .DEU 5 19 gives ¬a.steals,
  atVerse .DEU 5 20 gives ¬a.bearsFalseWitness,
  atVerse .DEU 5 21 gives ¬a.covets]

/-- Literal agreement for four prohibitions, including punctuation. -/
theorem shared_wording : ∀ i ∈ [0,1,2,3],
    lookup .EXO 20 (13+i) = lookup .DEU 5 (17+i) := by
  intro i h
  simp at h
  rcases h with rfl | rfl | rfl | rfl <;> decide

theorem different_wording : lookup .EXO 20 17 ≠ lookup .DEU 5 21 := by decide

/-- Equivalence only at the granularity of the chosen conduct predicates. -/
theorem same_constraints (a : Conduct) :
    Accepts (exodus a) ↔ Accepts (deuteronomy a) := by
  simp only [exodus, deuteronomy, accept_cons, cite]

/-- Romans 13:9 explicitly names four prohibitions. -/
def namedFour (a : Conduct) :=
  ¬a.commitsAdultery ∧ ¬a.murders ∧ ¬a.steals ∧ ¬a.covets

theorem projection (a : Conduct) : Entails (exodus a) (namedFour a) := by
  simp only [Entails, exodus, accept_cons, cite, namedFour]
  rintro ⟨_, _, _, _, _, _, _, hm, ha, hs, _, hc, _⟩
  exact ⟨ha, hm, hs, hc⟩

theorem strict_projection : ∃ a, namedFour a ∧ ¬Accepts (exodus a) := by
  refine ⟨⟨False, False, False, False, True, False, True, True,
    False, False, False, True, False⟩, ?_⟩
  simp [namedFour, exodus, cite]

/-- Matthew 7:12 and Luke 6:31. The desired and actual directions of
action are reversed. The rule is a standard of conduct, not a prediction. -/
structure Interaction (Person Act : Type) where
  wantsFrom : Person → Person → Act → Prop
  doesTo : Person → Person → Act → Prop

def goldenRule {P A : Type} (i : Interaction P A) :=
  ∀ x y a, i.wantsFrom x y a → i.doesTo x y a

theorem mutual_action {P A : Type} (i : Interaction P A) (h : goldenRule i)
    (x y : P) (a : A) (hx : i.wantsFrom x y a) (hy : i.wantsFrom y x a) :
    i.doesTo x y a ∧ i.doesTo y x a := ⟨h _ _ _ hx, h _ _ _ hy⟩

theorem reciprocity_not_guaranteed : ∃ i : Interaction Bool Unit,
    goldenRule i ∧ i.wantsFrom true false () ∧ ¬i.doesTo false true () := by
  refine ⟨⟨fun x _ _ => x = true, fun x _ _ => x = true⟩, ?_⟩
  simp [goldenRule]

end Bible.Ethics
