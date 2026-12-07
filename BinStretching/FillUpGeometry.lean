module

public import BinStretching.FillUpDispatch

/-! # Physical availability and capacity of the selected fresh bins

These are initial class facts to be supplied by the starting phase.
The selection conclusions are derived from them and the live reserve.
-/

@[expose] public section

namespace BinStretching.FillUpPolicy

structure Geometry {m : ℕ} (ε : ℝ) (initial ignored : Fin m → ℝ)
    (unused : Finset (Fin m)) (classes : Classes m) : Prop where
  nonneg : ∀ b, 0 ≤ initial b
  ignoredNonneg : ∀ b, 0 ≤ ignored b
  initialBound : ∀ b ∈ unused, initial b ≤ 8 - 8 * ε
  countedBound : ∀ b ∈ unused, initial b - ignored b ≤ 6 - 6 * ε
  otherBound : ∀ b ∈ unused, b ∉ classes.pairs → initial b ≤ 6 - 6 * ε
  emptyZero : ∀ b ∈ classes.empty, initial b = 0
  emptyNotPair : Disjoint classes.empty classes.pairs
  lowBound : ∀ b ∈ classes.lowKinds, initial b ≤ classes.accounting b
  betaBound : classes.betaInitial ≤ 6 - 6 * ε
  clippedOrder : ∀ a ∈ unused, ∀ b ∈ unused, a ≤ b →
    max (initial b) (6 - 6 * ε) ≤ max (initial a) (6 - 6 * ε)
  emptySuffix : ∀ a ∈ unused, a ∈ classes.empty → ∀ b ∈ unused, a ≤ b → b ∈ classes.empty

theorem Geometry.empty_outside {m : ℕ} {ε : ℝ} {initial ignored : Fin m → ℝ}
    {unused : Finset (Fin m)} {classes : Classes m}
    (g : Geometry ε initial ignored unused classes) (pool : BinPool.State m)
    (subset : pool.unused ⊆ unused) (ordered : BinPool.Ordered pool)
    (reserve : (outside pool).Nonempty) (remaining : (fresh pool ∩ classes.empty).Nonempty) :
    (classes.emptyOutside pool).Nonempty := by
  obtain ⟨e, he⟩ := remaining
  obtain ⟨hef, hee⟩ := Finset.mem_inter.mp he
  obtain ⟨heu, het⟩ := Finset.mem_sdiff.mp hef
  by_cases hes : e ∈ pool.special
  · obtain ⟨b, hb⟩ := reserve
    obtain ⟨hbf, hbs⟩ := Finset.mem_sdiff.mp hb
    obtain ⟨hbu, hbt⟩ := Finset.mem_sdiff.mp hbf
    have order : e ≤ b := by
      by_contra hn
      exact hbs (ordered b hbu hbt e hes het (lt_of_not_ge hn))
    exact ⟨b, Finset.mem_inter.mpr ⟨hb, g.emptySuffix e (subset heu) hee b (subset hbu) order⟩⟩
  · exact ⟨e, Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨hef, hes⟩, hee⟩⟩

theorem Classes.chooseEasy_exists {m : ℕ} (classes : Classes m) (pool : BinPool.State m)
    (remaining : (classes.emptyOutside pool).Nonempty) : ∃ b, classes.chooseEasy pool = some b := by
  classical
  unfold Classes.chooseEasy
  cases h1 : first (classes.easySpecial pool) with
  | some b => exact ⟨b, rfl⟩
  | none =>
    cases h2 : first (classes.easyOutside pool) with
    | some b => exact ⟨b, rfl⟩
    | none =>
      cases h3 : first (classes.emptyOutside pool) with
      | some b => exact ⟨b, rfl⟩
      | none => exact False.elim (remaining.ne_empty ((first_none _).mp h3))

theorem Classes.chooseEasy_member {m : ℕ} (classes : Classes m) (pool : BinPool.State m)
    (specialSubset : pool.special ⊆ pool.unused) (disjoint : Disjoint classes.empty classes.pairs)
    (b : Fin m) (chosen : classes.chooseEasy pool = some b) :
    b ∈ pool.unused ∧ b ∉ pool.touched ∧ b ∉ classes.pairs := by
  have choice := (classes.chooseEasy_spec pool b).mp chosen
  rcases choice with inside | ⟨_, nonempty | ⟨_, empty, _⟩⟩
  · obtain ⟨hs, hp⟩ := Finset.mem_sdiff.mp inside.1
    obtain ⟨hs, ht⟩ := Finset.mem_sdiff.mp hs
    exact ⟨specialSubset hs, ht, hp⟩
  · obtain ⟨ho, hp⟩ := Finset.mem_sdiff.mp nonempty.1
    obtain ⟨hf, _⟩ := Finset.mem_sdiff.mp ho
    obtain ⟨hu, ht⟩ := Finset.mem_sdiff.mp hf
    exact ⟨hu, ht, fun hp' => hp (Finset.mem_union_left _ hp')⟩
  · obtain ⟨ho, he⟩ := Finset.mem_inter.mp empty
    obtain ⟨hf, _⟩ := Finset.mem_sdiff.mp ho
    obtain ⟨hu, ht⟩ := Finset.mem_sdiff.mp hf
    exact ⟨hu, ht, fun hp => Finset.disjoint_left.mp disjoint he hp⟩

theorem Geometry.low_level {m : ℕ} {ε : ℝ} {initial ignored : Fin m → ℝ}
    {unused : Finset (Fin m)} {classes : Classes m}
    (g : Geometry ε initial ignored unused classes) (pool : BinPool.State m)
    (stage : FillUpStages.Stage) (b : Fin m) (chosen : b ∈ classes.low ε stage pool) :
    initial b ≤ beta ε classes.betaInitial stage := by
  have h := (classes.low_spec ε stage pool b).mp chosen
  exact (g.lowBound b h.2.2.2.1).trans h.2.2.2.2.1

theorem Geometry.capped_capacity_order {m : ℕ} {ε : ℝ} {initial ignored : Fin m → ℝ}
    {unused : Finset (Fin m)} {classes : Classes m}
    (g : Geometry ε initial ignored unused classes) (a b : Fin m)
    (ha : a ∈ unused) (hb : b ∈ unused) (order : a ≤ b) :
    min (18 - 2 * ε - initial a) (12 + 4 * ε) ≤
      min (18 - 2 * ε - initial b) (12 + 4 * ε) := by
  have h := g.clippedOrder a ha b hb order
  have eq (x : ℝ) : min (18 - 2 * ε - x) (12 + 4 * ε) =
      18 - 2 * ε - max x (6 - 6 * ε) := by
    by_cases hx : x ≤ 6 - 6 * ε
    · rw [max_eq_right hx, min_eq_right (by linarith)]
      ring
    · rw [max_eq_left (le_of_not_ge hx), min_eq_left (by linarith)]
  rw [eq, eq]
  linarith

theorem fresh_special_fits {ε level x : ℝ} (levelBound : level ≤ 8 - 8 * ε)
    (size : x ≤ 10 + 6 * ε) : level + x ≤ 18 - 2 * ε := by linarith

theorem fresh_easy_fits {ε level x : ℝ} (hε : Admissible ε)
    (levelBound : level ≤ 6 - 6 * ε) (size : x ≤ 12) : level + x ≤ 18 - 2 * ε := by
  linarith [hε.1]



end BinStretching.FillUpPolicy
