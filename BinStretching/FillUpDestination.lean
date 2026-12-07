module

public import BinStretching.FillUpGeometry

/-! # Specifications of the dispatcher's fresh-bin decisions -/

@[expose] public section

namespace BinStretching.FillUpPolicy

open RuleOne RuleOne.Controller

theorem chooseSpecial_spec {m : ℕ} (pool : BinPool.State m) (accept : Fin m → Action m)
    (injective : Function.Injective accept) (bad : ∀ b, Action.missingSpecial ≠ accept b)
    (b : Fin m) (chosen : chooseSpecial pool accept = accept b) : first (special pool) = some b := by
  unfold chooseSpecial at chosen
  cases he : first (special pool) with
  | none => rw [he] at chosen; exact False.elim (bad b chosen)
  | some a =>
    rw [he] at chosen
    have eq := injective chosen
    exact congrArg some eq

theorem chooseOutside_spec {m : ℕ} (classes : Classes m) (ε : ℝ)
    (stage : FillUpStages.Stage) (pool : BinPool.State m) (low : Bool) (accept : Fin m → Action m)
    (injective : Function.Injective accept) (badStage : ∀ b, nextStage stage ≠ accept b)
    (badExhausted : ∀ b, Action.exhausted ≠ accept b)
    (b : Fin m) (chosen : chooseOutside classes ε stage pool low accept = accept b) :
    (low = true ∧ stage ≠ .four ∧ last (classes.low ε stage pool) = some b) ∨
      (¬(low = true ∧ stage ≠ .four) ∧ first (classes.emptyOutside pool) = some b) := by
  unfold chooseOutside at chosen
  split_ifs at chosen with hl
  · cases he : last (classes.low ε stage pool) with
    | none => rw [he] at chosen; exact False.elim (badStage b chosen)
    | some a =>
      rw [he] at chosen
      exact Or.inl ⟨hl.1, hl.2, congrArg some (injective chosen)⟩
  · cases he : first (classes.emptyOutside pool) with
    | none => rw [he] at chosen; exact False.elim (badExhausted b chosen)
    | some a =>
      rw [he] at chosen
      exact Or.inr ⟨hl, congrArg some (injective chosen)⟩

theorem Classes.outside_choice {m : ℕ} {ε : ℝ} {initial ignored : Fin m → ℝ}
    {unused : Finset (Fin m)} (classes : Classes m) (geometry : Geometry ε initial ignored unused classes)
    (hε : Admissible ε) (stage : FillUpStages.Stage) (pool : BinPool.State m)
    (accept : Fin m → Action m) (injective : Function.Injective accept)
    (badStage : ∀ b, nextStage stage ≠ accept b) (badExhausted : ∀ b, Action.exhausted ≠ accept b)
    (b : Fin m) (chosen : chooseOutside classes ε stage pool true accept = accept b) :
    b ∈ pool.unused ∧ b ∉ pool.touched ∧ b ∉ pool.special ∧ initial b ≤ beta ε classes.betaInitial stage := by
  rcases chooseOutside_spec classes ε stage pool true accept injective badStage badExhausted b chosen with low | empty
  · have member := ((last_spec _ _).mp low.2.2).1
    have location := (classes.low_spec ε stage pool b).mp member
    exact ⟨location.1, location.2.1, location.2.2.1, geometry.low_level pool stage b member⟩
  · have member := ((first_spec _ _).mp empty.2).1
    obtain ⟨outside, he⟩ := Finset.mem_inter.mp member
    obtain ⟨fresh, hs⟩ := Finset.mem_sdiff.mp outside
    obtain ⟨hu, ht⟩ := Finset.mem_sdiff.mp fresh
    refine ⟨hu, ht, hs, ?_⟩
    rw [geometry.emptyZero b he]
    have hb := (beta_bounds hε geometry.betaBound stage).1
    linarith [hε.2]

structure FFDestination {m : ℕ} {ε : ℝ} {ignored : Fin m → ℝ}
    (initial : Fin m → ℝ) (classes : Classes m) (s : State m ε ignored) (kind : FFKind) (b : Fin m) : Prop where
  unused : b ∈ s.base.physical.pool.unused
  untouched : b ∉ s.base.physical.pool.touched
  inside : kind.tableKind ∉ FillUpStages.outsideKinds → b ∈ s.base.physical.pool.special
  easy : kind = .easy → initial b ≤ 6 - 6 * ε
  fourth : kind = .quarterMinus → (s.layout.methods.ff kind).state.opened % 4 = 3 →
    initial b ≤ beta ε classes.betaInitial s.base.table.stage
  role : kind = .quarterMinus → b ∉ s.base.physical.pool.special → (s.layout.methods.ff kind).state.opened % 4 = 3
  leftmost : kind = .firstSmall ∨ kind = .quarter → ∀ c ∈ fresh s.base.physical.pool, b ≤ c

theorem special_destination {m : ℕ} {ε : ℝ} {initial ignored : Fin m → ℝ}
    (classes : Classes m) (s : State m ε ignored) (kind : FFKind) (b : Fin m)
    (subset : s.base.physical.pool.special ⊆ s.base.physical.pool.unused)
    (ordered : BinPool.Ordered s.base.physical.pool)
    (notEasy : kind ≠ .easy)
    (notFourth : kind = .quarterMinus → (s.layout.methods.ff kind).state.opened % 4 ≠ 3)
    (chosen : first (special s.base.physical.pool) = some b) : FFDestination initial classes s kind b := by
  obtain ⟨member, least⟩ := (first_spec _ _).mp chosen
  obtain ⟨inside, untouched⟩ := Finset.mem_sdiff.mp member
  refine ⟨subset inside, untouched, fun _ => inside, fun h => False.elim (notEasy h),
    fun h bad => False.elim (notFourth h bad), fun _ outside => False.elim (outside inside), ?_⟩
  intro _ c hc
  have h := Finset.mem_sdiff.mp hc
  exact ordered.leftmost_special_le b inside untouched
    (fun c hs ht => least c (Finset.mem_sdiff.mpr ⟨hs, ht⟩)) c h.1 h.2

theorem openFF_destination {m : ℕ} {ε : ℝ} {initial ignored : Fin m → ℝ}
    {unused : Finset (Fin m)} (classes : Classes m) (s : State m ε ignored)
    (geometry : Geometry ε initial ignored unused classes) (hε : Admissible ε)
    (subset : s.base.physical.pool.unused ⊆ unused)
    (specialSubset : s.base.physical.pool.special ⊆ s.base.physical.pool.unused)
    (ordered : BinPool.Ordered s.base.physical.pool)
    (kind : FFKind) (b : Fin m) (chosen : openFF classes s kind = .ffOpen kind b) :
    FFDestination initial classes s kind b := by
  cases kind with
  | easy =>
    change (match classes.chooseEasy s.base.physical.pool with
      | some b => Action.ffOpen .easy b | none => .missingEligible) = _ at chosen
    cases he : classes.chooseEasy s.base.physical.pool with
    | none => rw [he] at chosen; cases chosen
    | some a =>
      rw [he] at chosen
      cases chosen
      obtain ⟨hu, ht, hp⟩ := classes.chooseEasy_member s.base.physical.pool specialSubset geometry.emptyNotPair b he
      exact ⟨hu, ht, by simp [FFKind.tableKind, FillUpStages.outsideKinds],
        fun _ => geometry.otherBound b (subset hu) hp, by simp, by simp, by simp⟩
  | quarterMinus =>
    unfold openFF at chosen
    split_ifs at chosen with fourth
    · have h := classes.outside_choice geometry hε s.base.table.stage s.base.physical.pool
        (Action.ffOpen .quarterMinus) (by intro a b h; cases h; rfl)
        (by intro b h; cases hs : s.base.table.stage <;> simp [nextStage, hs] at h) (by intro b h; cases h) b chosen
      exact ⟨h.1, h.2.1, by simp [FFKind.tableKind, FillUpStages.outsideKinds],
        by simp, fun _ _ => h.2.2.2, fun _ _ => fourth, by simp⟩
    · apply special_destination classes s .quarterMinus b specialSubset ordered (by decide) (fun _ => fourth)
      exact chooseSpecial_spec _ _ (by intro a b h; cases h; rfl) (by intro b h; cases h) b chosen
  | firstSmall | secondSmall | quarter | large =>
    apply special_destination classes s _ b specialSubset ordered (by decide) (by intro h; cases h)
    exact chooseSpecial_spec _ _ (by intro a b h; cases h; rfl) (by intro b h; cases h) b chosen

end BinStretching.FillUpPolicy
