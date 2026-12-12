import Bible.Argument
import Bible.Concordance

namespace Bible.SecondJohn

/-- The addressee can be an individual or a community. "asked" and
"hopes" take propositions as arguments without implying their truth. -/
structure Context (P : Type) where
  elder : P
  lady : P
  child : P → Prop
  sisterChild : P → Prop
  knowsTruth : P → Prop
  loves : P → P → Prop
  truthRemains : Nat → Prop
  grace : Prop
  mercy : Prop
  peace : Prop
  walksInTruth : P → Prop
  rejoices : Prop
  asked : Prop → Prop
  mutualLove : Prop
  walksInCommands : Prop
  confessesIncarnation : P → Prop
  deceiver : P → Prop
  watchful : Prop
  transgresses : P → Prop
  remains : P → Prop
  hasGod : P → Prop
  hasFather : P → Prop
  hasSon : P → Prop
  comes : P → Prop
  bringsTeaching : P → Prop
  receives : P → Prop
  welcomes : P → Prop
  participates : P → Prop
  hopes : Prop → Prop
  faceToFace : Prop
  greets : P → P → Prop

variable {P : Type}

/-- One reading per verse. For verse 7 we take "many" to imply at least
two without trying to characterize its full meaning. Verse 11 is scoped
to the class of visitors specified in verse 10. -/
def letter (c : Context P) : List Reading := [
  atVerse .b2JO 1 1 gives (∀ x, x = c.elder ∨ c.knowsTruth x →
    c.loves x c.lady ∧ ∀ y, c.child y → c.loves x y),
  atVerse .b2JO 1 2 gives (∀ t, c.truthRemains t),
  atVerse .b2JO 1 3 gives (c.grace ∧ c.mercy ∧ c.peace),
  atVerse .b2JO 1 4 gives (c.rejoices ∧ ∃ y, c.child y ∧ c.walksInTruth y),
  atVerse .b2JO 1 5 gives c.asked c.mutualLove,
  atVerse .b2JO 1 6 gives (c.mutualLove ↔ c.walksInCommands),
  atVerse .b2JO 1 7 gives ((∃ x y, x ≠ y ∧ c.deceiver x ∧ c.deceiver y) ∧
    ∀ x, ¬c.confessesIncarnation x → c.deceiver x),
  atVerse .b2JO 1 8 gives c.asked c.watchful,
  atVerse .b2JO 1 9 gives (∀ x, (c.transgresses x ∧ ¬c.remains x → ¬c.hasGod x) ∧
    (c.remains x → c.hasFather x ∧ c.hasSon x)),
  atVerse .b2JO 1 10 gives (∀ x, c.comes x → ¬c.bringsTeaching x →
    c.asked (¬c.receives x ∧ ¬c.welcomes x)),
  atVerse .b2JO 1 11 gives (∀ x, c.comes x → ¬c.bringsTeaching x →
    c.welcomes x → c.participates x),
  atVerse .b2JO 1 12 gives c.hopes c.faceToFace,
  atVerse .b2JO 1 13 gives (∀ x, c.sisterChild x → c.greets x c.lady)]

/-- Mechanical coverage of all references in the book, in order. -/
theorem covers (c : Context P) : (letter c).map Reading.source = refsIn .b2JO := by
  rfl

theorem loved_child (c : Context P) : Entails (letter c)
    (∃ y, c.child y ∧ c.walksInTruth y ∧ c.loves c.elder y ∧
      ∀ x, c.knowsTruth x → c.loves x y) := by
  intro h
  simp only [letter, accept_cons, cite] at h
  obtain ⟨y, hy, hw⟩ := h.2.2.2.1.2
  exact ⟨y, hy, hw, (h.1 _ (.inl rfl)).2 _ hy, fun x hx => (h.1 x (.inr hx)).2 _ hy⟩

theorem welcome_consequence (c : Context P) (x : P) (visit : c.comes x)
    (without : ¬c.bringsTeaching x) (welcome : c.welcomes x) :
    Entails (letter c) (c.asked (¬c.receives x ∧ ¬c.welcomes x) ∧ c.participates x) := by
  intro h
  simp only [letter, accept_cons, cite] at h
  obtain ⟨_, _, _, _, _, _, _, _, _, rule, effect, _⟩ := h
  exact ⟨rule x visit without, effect x visit without welcome⟩

/-- A finite counterexample to treating every request as compliance or
every hope as an event. The two predicates are intentionally permissive. -/
def sample : Context Bool where
  elder := true
  lady := false
  child := fun x => x = true
  sisterChild := fun x => x = true
  knowsTruth := fun x => x = true
  loves := fun _ _ => True
  truthRemains := fun _ => True
  grace := True
  mercy := True
  peace := True
  walksInTruth := fun x => x = true
  rejoices := True
  asked := fun _ => True
  mutualLove := False
  walksInCommands := False
  confessesIncarnation := fun _ => False
  deceiver := fun _ => True
  watchful := False
  transgresses := fun _ => False
  remains := fun _ => False
  hasGod := fun _ => False
  hasFather := fun _ => False
  hasSon := fun _ => False
  comes := fun _ => True
  bringsTeaching := fun _ => False
  receives := fun _ => True
  welcomes := fun _ => True
  participates := fun _ => True
  hopes := fun _ => True
  faceToFace := False
  greets := fun _ _ => True

theorem counterexample : Accepts (letter sample) ∧ ¬sample.watchful ∧ ¬sample.faceToFace := by
  simp [letter, cite, sample]

end Bible.SecondJohn
