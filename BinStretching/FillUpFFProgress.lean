module

public import BinStretching.FillUpProgress

/-! # First Fit dispatch packs or advances a stage before exhaustion -/

@[expose] public section

namespace BinStretching.FillUpPolicy

open RuleOne RuleOne.Controller

theorem Prepared.ff_progress {m : ℕ} {ε initialΦ : ℝ} {initial ignored : Fin m → ℝ}
    {unused special sources : Finset (Fin m)} {xs : List ℝ}
    (classes : Classes m)
    (r : Prepared initial (fun _ => 18 - 2 * ε) ignored initialΦ ε classes.betaInitial unused special sources xs)
    (geometry : Geometry ε initial ignored unused classes) (hε : Admissible ε)
    (initialSubset : special ⊆ unused) (initialOrder : BinPool.Ordered (BinPool.initial unused special))
    (specialReserve : (FillUpPolicy.special r.state.base.physical.pool).Nonempty)
    (emptyReserve : (classes.emptyOutside r.state.base.physical.pool).Nonempty)
    (funding : r.state.base.table.stage = .one → r.state.funding.available.Nonempty)
    (kind : FFKind) (x : ℝ) (nonneg : 0 ≤ x) (within : x ≤ r.state.base.physical.packing.Φ)
    (sizeBound : x ≤ 12)
    (selected : (classify ε (beta ε classes.betaInitial r.state.base.table.stage) r.state.base.table.stage x).ff = some kind)
    (missing : ffSearch initial (fun _ => 18 - 2 * ε) r.state kind x = none) :
    Progress r x (openFF classes r.state kind) := by
  have props := ItemKind.ff_properties _ (classify_range _ _ _ x nonneg sizeBound) kind selected
  have quarter : kind = .quarter → r.state.funding.available.Nonempty := fun same => funding (props.2.2.1.2 same)
  have opening : ∀ b, openFF classes r.state kind = Action.ffOpen kind b → Progress r x (.ffOpen kind b) := by
    intro b chosen
    exact r.open_from_dispatch classes geometry hε initialSubset initialOrder kind x nonneg within selected sizeBound
      missing b chosen (fun same => r.sources_running classes hε (quarter same)) quarter
  cases kind with
  | easy =>
    obtain ⟨b, chosen⟩ := classes.chooseEasy_exists r.state.base.physical.pool emptyReserve
    have actual : openFF classes r.state .easy = .ffOpen .easy b := by simp [openFF, chosen]
    rw [actual]
    exact opening b actual
  | quarterMinus =>
    have notOne : r.state.base.table.stage ≠ .one := by
      intro same
      have enabled := props.2.2.2
      rw [same] at enabled
      contradiction
    by_cases fourth : (r.state.layout.methods.ff .quarterMinus).state.opened % 4 = 3
    · change Progress r x (if _ then _ else _)
      rw [ite_eq_left fourth]
      apply chooseOutside_property classes ε r.state.base.table.stage r.state.base.physical.pool true _
        (Progress r x) emptyReserve (fun notFour => nextStage_progress r notOne notFour)
      intro b chosen
      exact opening b (by simpa only [openFF, fourth, ↓reduceIte] using chosen)
    · change Progress r x (if _ then _ else _)
      rw [ite_eq_right fourth]
      apply chooseSpecial_property _ _ (Progress r x) specialReserve
      intro b chosen
      exact opening b (by simpa only [openFF, fourth, ↓reduceIte] using chosen)
  | firstSmall | secondSmall | quarter | large =>
    apply chooseSpecial_property _ _ (Progress r x) specialReserve
    intro b chosen
    exact opening b chosen

end BinStretching.FillUpPolicy
