module

public import BinStretching.StartingPriorityFacts

/-! # The incompatible quarter classes never coexist -/

@[expose] public section

namespace BinStretching.Starting

def QuarterPriority {m : ℕ} (s : Partition m) : Prop :=
  tagCount s .quarterTwo = 0 ∨ tagCount s .quarterBig = 0

theorem QuarterPriority.update {m : ℕ} {s : Partition m} (before : QuarterPriority s)
    (b : Fin m) (tag : Tag) (pair : tag = .quarterTwo → tagCount s .quarterBig = 0)
    (big : tag = .quarterBig → tagCount s .quarterTwo = 0) : QuarterPriority (Function.update s b tag) := by
  have pairs := count_update s (· == Tag.quarterTwo) b tag
  have bigs := count_update s (· == Tag.quarterBig) b tag
  unfold QuarterPriority tagCount at *
  by_cases isPair : tag = .quarterTwo
  · have zero := pair isPair
    subst tag
    simp at bigs
    right; omega
  by_cases isBig : tag = .quarterBig
  · have zero := big isBig
    subst tag
    simp at pairs
    left; omega
  simp [isPair] at pairs
  simp [isBig] at bigs
  rcases before with before | before
  · left; omega
  · right; omega

theorem stepOne_not_pair {m : ℕ} {ε x : ℝ} {s : State m} {kind : ItemKind}
    (choice : Choice m) (found : runQueries ε s x (stepOneQueries ε s kind x) = some choice) :
    choice.target ≠ .quarterTwo := by
  intro target
  obtain ⟨query, member, selected⟩ := runQueries_member ε s x _ choice found
  have spec := runQuery_spec ε s x query choice selected
  have out := spec.2.2.1.symm.trans target
  simp only [stepOneQueries, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl
  · contradiction
  · have active := spec.2.1
    dsimp only at out active
    rw [out] at active
    contradiction
  · contradiction
  · dsimp only at out
    cases kind <;> cases tag : s.tag choice.bin <;> simp_all [completionTarget]
  · contradiction
  · dsimp only at out
    cases kind <;> cases tag : s.tag choice.bin <;> simp_all [completionTarget]

theorem stepTwo_quarter_targets {m : ℕ} {ε x : ℝ} {s : State m} {kind : ItemKind}
    (choice : Choice m) (found : runQueries ε s x (stepTwoQueries ε s x kind) = some choice) :
    (choice.target = .quarterTwo → kind = .quarter) ∧ choice.target ≠ .quarterBig := by
  obtain ⟨query, member, selected⟩ := runQueries_member ε s x _ choice found
  have spec := runQuery_spec ε s x query choice selected
  have out := spec.2.2.1
  cases kind <;> simp only [stepTwoQueries] at member
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · dsimp only at out; split_ifs at out <;> simp_all
    · simp_all
    · simp_all
  · split_ifs at member <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    · subst query; simp_all
    · rcases member with rfl | rfl <;> simp_all
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl <;> simp_all
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · dsimp only at out; split_ifs at out <;> simp_all
    · simp_all
    · simp_all
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    subst query; simp_all
  · simp at member
  · simp at member

theorem dispatch_priority {m : ℕ} {ε x : ℝ} {xs : List ℝ} {s : State m} (ready : Ready ε xs s)
    (hε : Admissible ε) (before : QuarterPriority s.tag) (choice : Choice m)
    (found : dispatch ε s x = some choice) : QuarterPriority (put s choice.bin x choice.target).tag := by
  have size := classify_range ε x
  unfold dispatch at found
  rw [runQueries_append] at found
  cases first : runQueries ε s x (stepOneQueries ε s (classify ε x) x) with
  | some c =>
    simp only [first, Option.orElse_some, Option.some.injEq] at found
    subst c
    refine before.update choice.bin choice.target (fun pair => False.elim (stepOne_not_pair choice first pair)) ?_
    intro big
    have kind := stepOne_big_kind choice first big
    rw [kind] at first size
    exact stepOne_newBig_noPair ready hε choice first big size
  | none =>
    simp only [first, Option.orElse_none] at found
    have targets := stepTwo_quarter_targets choice found
    refine before.update choice.bin choice.target ?_ (fun big => False.elim (targets.2 big))
    intro pair
    have kind := targets.1 pair
    rw [kind] at first size
    exact stepOne_no_quarterBig ready size first

end BinStretching.Starting
