import Bible.Argument

namespace Bible.Gospel

/-! Readings of John 3:16–18 and Matthew 5:3–10.
The predicates in the two settings are independent. We use one predicate
for believing in the Son across these three verses of John. -/
structure John (P : Type) where
  lovedWorld : Prop
  gaveSon : Prop
  savingPurpose : Prop
  judgingPurpose : Prop
  believes : P → Prop
  perishes : P → Prop
  eternalLife : P → Prop
  judged : P → Prop

variable {P : Type}

def john3 (j : John P) : List Reading := [
  atVerse .JOH 3 16 gives (j.lovedWorld ∧ j.gaveSon ∧
    ∀ p, j.believes p → ¬j.perishes p ∧ j.eternalLife p),
  atVerse .JOH 3 17 gives (¬j.judgingPurpose ∧ j.savingPurpose),
  atVerse .JOH 3 18 gives (∀ p, (j.believes p → ¬j.judged p) ∧ (¬j.believes p → j.judged p))]

theorem believer (j : John P) (p : P) :
    Entails (john3 j) (j.believes p → j.eternalLife p ∧ ¬j.perishes p ∧ ¬j.judged p) := by
  intro a h
  simp only [john3, accept_cons, cite] at a
  have result := a.1.2.2 p h
  exact ⟨result.2, result.1, (a.2.2.1 p).1 h⟩

theorem judgment_iff (j : John P) (p : P) :
    Entails (john3 j) (j.judged p ↔ ¬j.believes p) := by
  intro a
  simp only [john3, accept_cons, cite] at a
  obtain ⟨yes, no⟩ := a.2.2.1 p
  exact ⟨fun h b => yes b h, no⟩

/-- A statement of purpose does not itself settle each individual outcome.
This countermodel also witnesses that the conditional in 3:16 alone cannot
be reversed by pure logic. -/
theorem unlicensed_converse : ∃ j : John Bool, Accepts (john3 j) ∧
    (∃ p, j.eternalLife p ∧ ¬j.believes p) ∧ (∃ p, j.perishes p) := by
  refine ⟨⟨True, True, True, False, fun _ => False, fun p => p = false,
    fun p => p = true, fun _ => True⟩, ?_⟩
  simp [john3, cite]

inductive Trait where
  | poorInSpirit | mourns | gentle | seeksRighteousness
  | merciful | pureInHeart | peacemaker | persecutedForRighteousness
  deriving DecidableEq, Repr

inductive Promise where
  | kingdom | comfort | inheritance | filled | mercy | seeGod | calledChildren
  deriving DecidableEq, Repr

open Trait Promise

def gift : Trait → Promise
  | poorInSpirit | persecutedForRighteousness => kingdom
  | mourns => comfort
  | gentle => inheritance
  | seeksRighteousness => filled
  | merciful => mercy
  | pureInHeart => seeGod
  | peacemaker => calledChildren

structure Matthew (P : Type) where
  has : P → Trait → Prop
  blessed : P → Prop
  promised : P → Promise → Prop

def blessing (m : Matthew P) (t : Trait) : Prop :=
  ∀ p, m.has p t → m.blessed p ∧ m.promised p (gift t)

def beatitudes (m : Matthew P) : List Reading := [
  atVerse .MAT 5 3 gives blessing m poorInSpirit,
  atVerse .MAT 5 4 gives blessing m mourns,
  atVerse .MAT 5 5 gives blessing m gentle,
  atVerse .MAT 5 6 gives blessing m seeksRighteousness,
  atVerse .MAT 5 7 gives blessing m merciful,
  atVerse .MAT 5 8 gives blessing m pureInHeart,
  atVerse .MAT 5 9 gives blessing m peacemaker,
  atVerse .MAT 5 10 gives blessing m persecutedForRighteousness]

theorem uniform (m : Matthew P) : Accepts (beatitudes m) ↔ ∀ t, blessing m t := by
  simp only [beatitudes, accept_cons, accept_nil, and_true, cite]
  constructor
  · rintro ⟨a,b,c,d,e,f,g,h⟩ t
    cases t <;> assumption
  · intro h
    exact ⟨h _, h _, h _, h _, h _, h _, h _, h _⟩

theorem shared_promise (x y : Trait) (ne : x ≠ y) :
    gift x = gift y ↔ (x = poorInSpirit ∧ y = persecutedForRighteousness) ∨
      (y = poorInSpirit ∧ x = persecutedForRighteousness) := by
  cases x <;> cases y <;> simp_all [gift]

theorem kingdom_promise (m : Matthew P) (p : P) :
    Entails (beatitudes m) (m.has p poorInSpirit ∨ m.has p persecutedForRighteousness →
      m.blessed p ∧ m.promised p kingdom) := by
  intro a h
  rcases h with h | h
  · exact (uniform m).mp a poorInSpirit p h
  · exact (uniform m).mp a persecutedForRighteousness p h

end Bible.Gospel
