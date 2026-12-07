module

public import BinStretching.StartingReady

/-! # Matching and transfers preserve physical and content invariants -/

@[expose] public section

namespace BinStretching.Starting

def CompletionRelabel (before after : Tag) : Prop :=
  before = after ∨ after = .complete ∧
    (before = .quarterBig ∨ before = .quarterOneFive ∨ before = .quarterTwoFive)

theorem CompletionRelabel.trans {a b c : Tag} (first : CompletionRelabel a b) (second : CompletionRelabel b c) :
    CompletionRelabel a c := by
  rcases first with rfl | ⟨rfl, origin⟩
  · exact second
  · rcases second with eq | ⟨eq, _⟩
    · exact Or.inr ⟨eq.symm, origin⟩
    · exact Or.inr ⟨eq, origin⟩

theorem CompletionRelabel.frozen {a b : Tag} (change : CompletionRelabel a b) (frozen : a = .frozen) : b = .frozen := by
  rcases change with eq | ⟨_, bad⟩
  · exact eq.symm.trans frozen
  · rcases bad with bad | bad | bad <;> simp [frozen] at bad

theorem CompletionRelabel.contents {ε : ℝ} {a b : Tag} {xs : List ℝ}
    (change : CompletionRelabel a b) (hε : Admissible ε) (contents : Contents ε a xs) : Contents ε b xs := by
  rcases change with rfl | ⟨rfl, old | old | old⟩
  · exact contents
  · subst a; exact contents.quarterBig_complete hε
  · subst a
    obtain ⟨q, _, five⟩ := contents
    exact five.complete hε
  · subst a
    obtain ⟨q, r, _, _, five⟩ := contents
    exact five.complete hε

theorem Ready.relabel {m : ℕ} {ε : ℝ} {xs : List ℝ} {s : State m} (before : Ready ε xs s)
    (hε : Admissible ε) (tags : Partition m) (changes : ∀ b, CompletionRelabel (s.tag b) (tags b)) :
    Ready ε xs (Starting.relabel s tags) := by
  refine ⟨before.physicalBounds, relabel_account before.account tags (fun b => (changes b).frozen),
    before.items, before.order, ?_, ?_⟩
  · intro b; exact (changes b).contents hε (before.contents b)
  · intro b live
    exact before.upper b (fun frozen => live ((changes b).frozen frozen))

theorem Match.relabels {m : ℕ} {s : Partition m} {a b c : Fin m} (h : Match s a b c) (i : Fin m) :
    CompletionRelabel (s i) (matchBins s a b c i) := by
  by_cases third : i = c
  · subst i; simp [matchBins, CompletionRelabel, h.pair]
  by_cases second : i = b
  · subst i; simp [matchBins, CompletionRelabel, third, h.second]
  by_cases first : i = a
  · subst i; simp [matchBins, CompletionRelabel, third, second, h.first]
  · simp [matchBins, CompletionRelabel, third, second, first]

theorem transfer_relabels {m : ℕ} (s : Partition m) (b : Fin m) (member : s b = .quarterOneFive) (i : Fin m) :
    CompletionRelabel (s i) (Function.update s b .complete i) := by
  by_cases same : i = b
  · subst i; simp [CompletionRelabel, member]
  · simp [CompletionRelabel, same]

theorem Normalization.relabels {m : ℕ} {s t : Partition m} (run : Normalization s t) :
    ∀ b, CompletionRelabel (s b) (t b) := by
  induction run with
  | refl => intro b; exact Or.inl rfl
  | matching a b c matched eq later ih =>
    subst eq
    exact fun i => (matched.relabels i).trans (ih i)
  | transfer noMatch b member excess later ih =>
    exact fun i => (transfer_relabels _ b member i).trans (ih i)


noncomputable def admitQuarter {m : ℕ} (s : State m) (b : Fin m) : State m := by
  classical
  exact if s.tag b = .quarterOneFive ∧ 2 * (quarterCounts s.tag).q2 + 12 < (quarterCounts s.tag).q1 + (quarterCounts s.tag).halfQ
    then relabel s (Function.update s.tag b .complete) else s

theorem admitQuarter_run {m : ℕ} (s : State m) (b : Fin m) : QuarterRun s.tag (admitQuarter s b).tag := by
  classical
  unfold admitQuarter
  split_ifs with guard
  · exact .step (.refl _) (.transfer _ b guard.1 guard.2)
  · exact .refl _

theorem Ready.admitQuarter {m : ℕ} {ε : ℝ} {xs : List ℝ} {s : State m} (before : Ready ε xs s)
    (hε : Admissible ε) (b : Fin m) : Ready ε xs (admitQuarter s b) := by
  classical
  unfold Starting.admitQuarter
  split_ifs with guard
  · exact before.relabel hε _ (transfer_relabels s.tag b guard.1)
  · exact before

end BinStretching.Starting
