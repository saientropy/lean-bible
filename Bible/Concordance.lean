import Bible.Reference

namespace Bible

def refsIn (b : Book) : List Ref :=
  (List.ofFn (fun c : Fin b.chapters.size =>
    List.ofFn (fun v : Fin b.chapters[c.val].size => Ref.mk b c v))).flatten

def allRefs : List Ref := canon.flatMap refsIn

theorem enumerated (r : Ref) : r ∈ allRefs := by
  apply List.mem_flatMap.mpr
  refine ⟨r.book, complete _, ?_⟩
  apply List.mem_flatten.mpr
  exact ⟨_, List.mem_ofFn.mpr ⟨r.chapter, rfl⟩, List.mem_ofFn.mpr ⟨r.verse, rfl⟩⟩

/-- A Boolean verse query always excludes the edition's empty slots. -/
def search (q : Ref → Bool) : List Ref :=
  allRefs.filter fun r => !r.text.isEmpty && q r

theorem search_spec (r : Ref) (q : Ref → Bool) :
    r ∈ search q ↔ r.text.isEmpty = false ∧ q r = true := by
  simp [search, enumerated]

/-- Coverage of arbitrary verse-indexed propositions can be reduced to
checking the enumeration, independently of the interpretation chosen. -/
theorem universal (P : Ref → Prop) :
    (∀ r ∈ allRefs, P r) ↔ ∀ r, P r :=
  ⟨fun h r => h r (enumerated r), fun h r _ => h r⟩

def occurs {α : Type} [BEq α] (needle : List α) : List α → Bool
  | [] => needle.isEmpty
  | x :: xs => needle.isPrefixOf (x :: xs) || occurs needle xs

theorem occurs_iff {α : Type} [BEq α] [LawfulBEq α] (needle xs : List α) :
    occurs needle xs = true ↔ ∃ left right, xs = left ++ needle ++ right := by
  induction xs with
  | nil => simp [occurs]
  | cons x xs ih =>
    rw [occurs, Bool.or_eq_true, ih, List.isPrefixOf_iff_prefix]
    constructor
    · rintro (⟨ys, e⟩ | ⟨l, r, e⟩)
      · exact ⟨[], ys, e.symm⟩
      · exact ⟨x :: l, r, congrArg (x :: ·) e⟩
    · rintro ⟨_ | ⟨y,l⟩, r, h⟩
      · exact Or.inl ⟨r, h.symm⟩
      · exact Or.inr ⟨l, r, (List.cons.inj h).2⟩

def concordance (phrase : String) : List Ref :=
  search fun r => occurs phrase.toList r.text.toList

theorem concordance_spec (phrase : String) (r : Ref) :
    r ∈ concordance phrase ↔ r.text.isEmpty = false ∧
      ∃ left right, r.text.toList = left ++ phrase.toList ++ right := by
  rw [concordance, search_spec, occurs_iff]

end Bible
