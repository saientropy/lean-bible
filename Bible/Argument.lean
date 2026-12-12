import Bible.Reference

namespace Bible

/-- A reading pairs a checked, nonblank reference with a proposed proposition.
The human interpretation is explicit and is not inferred from the string. -/
structure Reading where
  source : Ref
  present : source.text ≠ ""
  claim : Prop

def cite (b : Book) (c v : Nat)
    (hc : c - 1 < b.chapters.size) (hv : v - 1 < b.chapters[c-1].size)
    (_ : 0 < c ∧ 0 < v) (ht : b.chapters[c-1][v-1] ≠ "") (p : Prop) : Reading :=
  ⟨⟨b, ⟨c-1,hc⟩, ⟨v-1,hv⟩⟩, ht, p⟩

macro "atVerse " b:term:max c:num v:num " gives " p:term : term =>
  `(cite $b $c $v (by decide) (by decide) (by decide) (by decide) $p)

def Accepts (Γ : List Reading) : Prop := ∀ r ∈ Γ, r.claim

def Entails (Γ : List Reading) (p : Prop) : Prop := Accepts Γ → p

theorem weaken {Γ Δ : List Reading} {p : Prop} (h : Entails Γ p)
    (sub : ∀ r ∈ Γ, r ∈ Δ) : Entails Δ p :=
  fun a => h (fun r hr => a r (sub r hr))

theorem cut {Γ : List Reading} {r : Reading} {p : Prop}
    (step : Entails Γ r.claim) (useStep : Entails (r :: Γ) p) : Entails Γ p := by
  intro a
  apply useStep
  intro s hs
  rcases List.mem_cons.mp hs with e | tail
  · exact e.symm ▸ step a
  · exact a s tail

@[simp] theorem accept_cons (r : Reading) (rs : List Reading) :
    Accepts (r :: rs) ↔ r.claim ∧ Accepts rs := by
  simp [Accepts]

@[simp] theorem accept_nil : Accepts [] := by simp [Accepts]

namespace Resurrection

/-- In 1 Corinthians 15, "the dead are raised" and "Christ has been raised"
are different propositions. "Vain" is also distinct from "false". -/
structure Terms where
  resurrection : Prop
  christRaised : Prop
  vainPreaching : Prop
  vainFaith : Prop
  stillInSins : Prop

def premises (t : Terms) : List Reading := [
  atVerse .b1CO 15 13 gives (¬t.resurrection → ¬t.christRaised),
  atVerse .b1CO 15 14 gives (¬t.christRaised → t.vainPreaching ∧ t.vainFaith),
  atVerse .b1CO 15 17 gives (¬t.christRaised → t.vainFaith ∧ t.stillInSins)]

theorem consequences (t : Terms) :
    Entails (premises t) (¬t.resurrection → t.vainPreaching ∧ t.vainFaith ∧ t.stillInSins) := by
  intro a no
  simp only [premises, accept_cons, accept_nil, and_true] at a
  have n : ¬t.christRaised := a.1 no
  exact ⟨(a.2.1 n).1, a.2.2 n⟩

def withAffirmation (t : Terms) : List Reading :=
  (atVerse .b1CO 15 20 gives t.christRaised) :: premises t

theorem double_negation (t : Terms) : Entails (withAffirmation t) (¬¬t.resurrection) := by
  intro a no
  simp only [withAffirmation, premises, accept_cons] at a
  exact a.2.1 no a.1

theorem conclusion (t : Terms) [Decidable t.resurrection] :
    Entails (withAffirmation t) t.resurrection :=
  fun a => Decidable.byContradiction (double_negation t a)

/-- The conditional chain alone does not assert the resurrection. -/
theorem countermodel : ∃ t, Accepts (premises t) ∧ ¬t.resurrection := by
  refine ⟨⟨False, False, True, True, True⟩, ?_⟩
  simp [premises, cite]

end Resurrection

namespace Nineveh

structure Account where
  announces : Nat → Prop → Prop
  overthrown : Prop
  turned : Prop
  relented : Prop

/-- Read the threatened overthrow as the disaster in verse 10. -/
def report (n : Account) : List Reading := [
  atVerse .JON 3 4 gives n.announces 40 n.overthrown,
  atVerse .JON 3 10 gives (n.turned ∧ n.relented ∧ ¬ n.overthrown)]

theorem coherent : ∃ n, Accepts (report n) := by
  refine ⟨⟨fun days _ => days = 40, False, True, True⟩, ?_⟩
  simp [report, cite]

theorem no_unconditional_fulfillment (n : Account) :
    Entails (report n) (¬ ∀ d p, n.announces d p → p) := by
  intro a h
  simp only [report, accept_cons, accept_nil, and_true] at a
  exact a.2.2.2 (h 40 n.overthrown a.1)

end Nineveh
end Bible
