module

public import BinStretching.StartingLargeCreation

/-! # Large-weight guarantees are preserved by actual dispatch choices -/

@[expose] public section

namespace BinStretching.Starting

def LargeWeightInvariant {m : ℕ} (ε : ℝ) (s : State m) : Prop :=
  ∀ b, s.tag b = .complete ∨ s.tag b = .frozen → 4 ≤ ((s.virtual b).map (largeWeight ε)).sum

theorem initial_largeWeight (ε : ℝ) (m : ℕ) : LargeWeightInvariant ε (initial m) := by
  intro b complete; simp [initial] at complete

theorem stepOne_largeWeight {m : ℕ} {ε x : ℝ} {s : State m} {kind : ItemKind}
    (hε : Admissible ε) (size : kind.Range ε x) (contents : ContentsInvariant ε s)
    (before : LargeWeightInvariant ε s) (query : Query m) (member : query ∈ stepOneQueries ε s kind x)
    (choice : Choice m) (found : runQuery ε s x query = some choice)
    (completed : choice.target = .complete ∨ choice.target = .frozen) :
    4 ≤ ((x :: s.virtual choice.bin).map (largeWeight ε)).sum := by
  obtain ⟨_, eligible, target, _⟩ := runQuery_spec ε s x query choice found
  simp only [stepOneQueries, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals dsimp only at eligible target
  · rw [target] at completed; simp at completed
  · rw [target] at completed
    exact weight_sum_insert (before choice.bin completed) x
  · exact canComplete_large_weight hε size choice.bin (contents choice.bin) eligible.2
  · exact canComplete_large_weight hε size choice.bin (contents choice.bin) eligible.2
  · exact canComplete_large_weight hε size choice.bin (contents choice.bin) eligible.2
  · exact canComplete_large_weight hε size choice.bin (contents choice.bin) eligible.1

theorem stepTwo_largeWeight {m : ℕ} {ε x : ℝ} {s : State m} {kind : ItemKind}
    (hε : Admissible ε) (contents : ContentsInvariant ε s)
    (query : Query m) (member : query ∈ stepTwoQueries ε s x kind)
    (choice : Choice m) (found : runQuery ε s x query = some choice)
    (completed : choice.target = .complete ∨ choice.target = .frozen) :
    4 ≤ ((x :: s.virtual choice.bin).map (largeWeight ε)).sum := by
  obtain ⟨_, eligible, target, _⟩ := runQuery_spec ε s x query choice found
  cases kind <;> simp only [stepTwoQueries] at member
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · dsimp only at target; split_ifs at target <;> simp_all
    · simp_all
    · simp_all
  · split_ifs at member <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    · subst query; simp_all
    · rcases member with rfl | rfl <;> simp_all
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl <;> simp_all
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · dsimp only at target; split_ifs at target <;> simp_all
    · dsimp only at eligible
      have old := contents choice.bin
      rw [eligible] at old
      obtain ⟨y, large, eq⟩ := old
      rw [eq]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, largeWeight_large hε large.1]
      omega
    · simp_all
  · simp only [List.mem_singleton] at member
    subst query; simp_all
  · simp at member
  · simp at member

theorem dispatch_largeWeight {m : ℕ} {ε x : ℝ} {s : State m} (hε : Admissible ε)
    (contents : ContentsInvariant ε s) (before : LargeWeightInvariant ε s)
    (choice : Choice m) (found : dispatch ε s x = some choice) :
    LargeWeightInvariant ε (put s choice.bin x choice.target) := by
  have new : choice.target = .complete ∨ choice.target = .frozen →
      4 ≤ ((x :: s.virtual choice.bin).map (largeWeight ε)).sum := by
    obtain ⟨query, member, selected⟩ := runQueries_member ε s x _ choice found
    rcases List.mem_append.mp member with first | second
    · exact stepOne_largeWeight hε (classify_range ε x) contents before query first choice selected
    · exact stepTwo_largeWeight hε contents query second choice selected
  intro b completed
  by_cases same : b = choice.bin
  · subst b
    simp only [put, Function.update_self] at completed ⊢
    exact new completed
  · simp only [put, Function.update_of_ne same] at completed ⊢
    exact before b completed

end BinStretching.Starting
