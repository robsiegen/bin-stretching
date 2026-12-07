module

public import BinStretching.StartingMiddleFacts
public import BinStretching.StartingPostprocess

/-! # At most one half bin and one large bin -/

@[expose] public section

namespace BinStretching.Starting

open scoped BigOperators

def MiddleInvariant {m : ℕ} (s : Partition m) : Prop :=
  count s Tag.half ≤ 1 ∧ tagCount s .large ≤ 1

theorem count_update_le {m : ℕ} (s : Partition m) (p : Tag → Bool) (b : Fin m) (tag : Tag)
    (noNew : p tag = true → p (s b) = true) : count (Function.update s b tag) p ≤ count s p := by
  have eq := count_update s p b tag
  cases old : p (s b) <;> cases new : p tag <;> simp_all; omega

theorem count_update_atMostOne {m : ℕ} (s : Partition m) (p : Tag → Bool) (b : Fin m) (tag : Tag)
    (zero : count s p = 0) : count (Function.update s b tag) p ≤ 1 := by
  have eq := count_update s p b tag
  cases old : p (s b) <;> cases new : p tag <;> simp_all

theorem initial_middle (m : ℕ) : MiddleInvariant (initial m).tag := by
  simp [MiddleInvariant, initial, count, tagCount, Tag.half]

theorem completionTarget_noMiddle (kind : ItemKind) (tag : Tag) :
    (completionTarget kind tag).half = false ∧ completionTarget kind tag ≠ .large := by
  cases tag <;> simp [completionTarget, Tag.half]
  split_ifs <;> simp

theorem stepOne_middle {m : ℕ} {ε x : ℝ} {s : State m} (before : MiddleInvariant s.tag)
    (kind : ItemKind) (query : Query m) (member : query ∈ stepOneQueries ε s kind x)
    (choice : Choice m) (found : runQuery ε s x query = some choice) :
    MiddleInvariant (put s choice.bin x choice.target).tag := by
  have spec := runQuery_spec ε s x query choice found
  have localChange : (choice.target.half = true → (s.tag choice.bin).half = true) ∧
      (choice.target = .large → s.tag choice.bin = .large) := by
    simp only [stepOneQueries, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [spec.2.2.1]; simp [Tag.half]
    · rw [spec.2.2.1]; exact ⟨id, id⟩
    · rw [spec.2.2.1]; simp [Tag.half]
    · rw [spec.2.2.1]; simp [(completionTarget_noMiddle kind _).1, (completionTarget_noMiddle kind _).2]
    · rw [spec.2.2.1]; simp [Tag.half]
    · rw [spec.2.2.1]; simp [(completionTarget_noMiddle kind _).1, (completionTarget_noMiddle kind _).2]
  exact ⟨(count_update_le s.tag Tag.half choice.bin choice.target localChange.1).trans before.1,
    (count_update_le s.tag (· == Tag.large) choice.bin choice.target (by simpa using localChange.2)).trans before.2⟩

theorem stepTwo_middle {m : ℕ} {ε x : ℝ} {s : State m} (before : MiddleInvariant s.tag)
    (kind : ItemKind) (noHalf : kind = .half → count s.tag Tag.half = 0)
    (noLarge : kind = .large → tagCount s.tag .large = 0)
    (query : Query m) (member : query ∈ stepTwoQueries ε s x kind)
    (choice : Choice m) (found : runQuery ε s x query = some choice) :
    MiddleInvariant (put s choice.bin x choice.target).tag := by
  have spec := runQuery_spec ε s x query choice found
  have old := spec.2.1
  have target := spec.2.2.1
  have halfBound : count (Function.update s.tag choice.bin choice.target) Tag.half ≤ 1 := by
    by_cases half : kind = .half
    · exact count_update_atMostOne _ _ _ _ (noHalf half)
    apply (count_update_le s.tag Tag.half choice.bin choice.target ?_).trans before.1
    intro new
    cases kind <;> simp only [stepTwoQueries] at member
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl
      · simp only at old target
        split_ifs at target with hs
        · simp [hs, Tag.half]
        · rw [target] at new; contradiction
      · simp only at old target; simp [old, Tag.half]
      · rw [target] at new; contradiction
    · split_ifs at member
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at member
        subst query; rw [target] at new; contradiction
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at member
        rcases member with rfl | rfl
        · simp only at old target; simp [old, Tag.half]
        · rw [target] at new; contradiction
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl <;> rw [target] at new <;> contradiction
    · contradiction
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      subst query; rw [target] at new; contradiction
    · simp at member
    · simp at member
  refine ⟨halfBound, ?_⟩
  by_cases large : kind = .large
  · exact count_update_atMostOne _ _ _ _ (noLarge large)
  apply (count_update_le s.tag (· == Tag.large) choice.bin choice.target ?_).trans before.2
  intro new
  have newLarge : choice.target = .large := by simpa using new
  cases kind <;> simp only [stepTwoQueries] at member
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · simp only at target; split_ifs at target <;> simp_all
    · simp_all
    · simp_all
  · split_ifs at member <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    · subst query; simp_all
    · rcases member with rfl | rfl <;> simp_all
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl <;> simp_all
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · simp only at target; split_ifs at target <;> simp_all
    · simp_all
    · simp_all
  · contradiction
  · simp at member
  · simp at member

theorem dispatch_middle {m : ℕ} {ε x : ℝ} {xs : List ℝ} {s : State m} (ready : Ready ε xs s)
    (hε : Admissible ε) (before : MiddleInvariant s.tag) (choice : Choice m)
    (found : dispatch ε s x = some choice) : MiddleInvariant (put s choice.bin x choice.target).tag := by
  have size := classify_range ε x
  unfold dispatch at found
  rw [runQueries_append] at found
  cases first : runQueries ε s x (stepOneQueries ε s (classify ε x) x) with
  | some c =>
    simp only [first, Option.orElse_some, Option.some.injEq] at found
    subst c
    obtain ⟨query, member, selected⟩ := runQueries_member ε s x _ choice first
    exact stepOne_middle before _ query member choice selected
  | none =>
    simp only [first, Option.orElse_none] at found
    obtain ⟨query, member, selected⟩ := runQueries_member ε s x _ choice found
    refine stepTwo_middle before _ ?_ ?_ query member choice selected
    · intro kind; rw [kind] at size first; exact stepOne_no_half ready hε size first
    · intro kind; rw [kind] at size first; exact stepOne_no_large ready hε size first

end BinStretching.Starting
