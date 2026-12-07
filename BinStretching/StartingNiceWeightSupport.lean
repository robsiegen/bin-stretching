module

public import BinStretching.StartingNiceWeightRoutes

/-! # A pair of nice items retains its companion or a surplus witness -/

@[expose] public section

namespace BinStretching.Starting

def NiceWeightSupport {m : ℕ} (ε : ℝ) (s : State m) : Prop :=
  0 < tagCount s.tag .niceOne ∨ (∃ b, 6 ≤ ((s.virtual b).map (bigWeight ε)).sum) ∨ tagCount s.tag .niceTwo = 0

theorem put_surplus {m : ℕ} {ε x : ℝ} {s : State m} (b : Fin m) (tag : Tag)
    (before : ∃ i, 6 ≤ ((s.virtual i).map (bigWeight ε)).sum) :
    ∃ i, 6 ≤ (((put s b x tag).virtual i).map (bigWeight ε)).sum := by
  obtain ⟨i, bound⟩ := before
  refine ⟨i, ?_⟩
  by_cases same : i = b
  · subst i; simp only [put, Function.update_self]; exact weight_sum_insert bound x
  · simpa only [put, Function.update_of_ne same] using bound

theorem dispatch_niceWeightSupport {m : ℕ} {ε x : ℝ} {s : State m}
    (hε : Admissible ε) (contents : ContentsInvariant ε s) (before : NiceWeightSupport ε s)
    (choice : Choice m) (found : dispatch ε s x = some choice) :
    NiceWeightSupport ε (put s choice.bin x choice.target) := by
  classical
  by_cases one : 0 < tagCount (put s choice.bin x choice.target).tag .niceOne
  · exact Or.inl one
  have none : tagCount (put s choice.bin x choice.target).tag .niceOne = 0 := by omega
  have updateOne := count_update s.tag (· == Tag.niceOne) choice.bin choice.target
  have updateTwo := count_update s.tag (· == Tag.niceTwo) choice.bin choice.target
  change count (Function.update s.tag choice.bin choice.target) (· == Tag.niceOne) = 0 at none
  have newSurplus (bound : 6 ≤ ((x :: s.virtual choice.bin).map (bigWeight ε)).sum) :
      NiceWeightSupport ε (put s choice.bin x choice.target) := by
    right; left; exact ⟨choice.bin, by simpa only [put, Function.update_self] using bound⟩
  rcases before with oldOne | surplus | oldTwo
  · by_cases old : s.tag choice.bin = .niceOne
    · rcases dispatch_nice_departure hε contents choice found old with two | bound
      · simp only [old, beq_self_eq_true, ite_true] at updateOne
        change count s.tag (· == Tag.niceOne) = 2 at two
        omega
      · exact newSurplus bound
    · simp [old] at updateOne
      change 0 < count s.tag (· == Tag.niceOne) at oldOne
      omega
  · exact Or.inr (Or.inl (put_surplus choice.bin choice.target surplus))
  · right; right
    by_cases target : choice.target = .niceTwo
    · have two := dispatch_creates_niceTwo choice found target
      change count s.tag (· == Tag.niceOne) = 2 at two
      split_ifs at updateOne <;> omega
    · change count s.tag (· == Tag.niceTwo) = 0 at oldTwo
      change count (Function.update s.tag choice.bin choice.target) (· == Tag.niceTwo) = 0
      simp [target] at updateTwo
      omega

theorem relabel_niceWeightSupport {m : ℕ} {ε : ℝ} {s : State m}
    (before : NiceWeightSupport ε s) (tags : Partition m)
    (changes : ∀ b, CompletionRelabel (s.tag b) (tags b)) : NiceWeightSupport ε (relabel s tags) := by
  have one : tagCount s.tag .niceOne = tagCount tags .niceOne := by
    apply count_congr
    intro b
    rcases changes b with eq | ⟨after, origin⟩
    · rw [eq]
    · rw [after]
      rcases origin with eq | eq | eq <;> rw [eq] <;> rfl
  have two : tagCount s.tag .niceTwo = tagCount tags .niceTwo :=
    count_congr _ _ _ (fun b => (changes b).nice.2)
  rcases before with first | surplus | none
  · left; change 0 < tagCount tags .niceOne; omega
  · exact Or.inr (Or.inl surplus)
  · right; right; change tagCount tags .niceTwo = 0; omega

theorem bigWeight_zero_of_top_zero {ε x : ℝ} (hε : Admissible ε) (zero : topWeight ε x = 0) :
    bigWeight ε x = 0 := by
  have small : x ≤ 3 - 3 * ε := by
    by_contra above
    have bound := topWeight_positive (lt_of_not_ge above)
    omega
  exact small_bigWeight hε (Or.inl small)

theorem swapped_surplus {m : ℕ} {ε : ℝ} {s : State m} {a b : Fin m}
    (hε : Admissible ε) (data : SwapData ε s a b)
    (before : ∃ i, 6 ≤ ((s.virtual i).map (bigWeight ε)).sum) :
    ∃ i, 6 ≤ (((swapped data).virtual i).map (bigWeight ε)).sum := by
  obtain ⟨i, bound⟩ := before
  have first : i ≠ a := by
    intro same; subst i
    simp only [data.firstContents, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      quarter_bigWeight hε data.quarterSize] at bound
    omega
  have second : i ≠ b := by
    intro same; subst i
    rw [(data.secondContents.map (bigWeight ε)).sum_eq] at bound
    have zero : ((data.chosen ++ data.rest).map (bigWeight ε)).sum = 0 := by
      apply List.sum_eq_zero
      intro n member
      obtain ⟨x, inList, value⟩ := List.mem_map.mp member
      rw [← value]
      exact bigWeight_zero_of_top_zero hε (data.zeroWeight x inList)
    simp only [List.map_cons, List.sum_cons, bigWeight_dominant hε data.bigSize.1, zero] at bound
    omega
  exact ⟨i, by simpa only [swapped, Function.update_of_ne first, Function.update_of_ne second] using bound⟩

theorem swapped_niceWeightSupport {m : ℕ} {ε : ℝ} {s : State m} {a b : Fin m}
    (hε : Admissible ε) (before : NiceWeightSupport ε s) (data : SwapData ε s a b) :
    NiceWeightSupport ε (swapped data) := by
  rcases before with one | surplus | two
  · left; change 0 < count (swapped data).tag (· == Tag.niceOne)
    rw [swapped_count data _ rfl rfl]; exact one
  · exact Or.inr (Or.inl (swapped_surplus hε data surplus))
  · right; right; change count (swapped data).tag (· == Tag.niceTwo) = 0
    rw [swapped_count data _ rfl rfl]; exact two

end BinStretching.Starting
