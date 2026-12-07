module

public import BinStretching.StartingFallbackReserve

/-! # Repeated prescribed-or-Best-Fit fallback always completes feasible input -/

@[expose] public section

namespace BinStretching.Starting.Fallback

structure Certificate {m : ℕ} (ε : ℝ) (past : List ℝ) (s : State m) : Prop where
  core : Core ε past s
  supported : Supported ε past s
  reserve : Reserve ε past s

theorem Certificate.advance {m : ℕ} {ε x : ℝ} {past : List ℝ} {s t : State m}
    (before : Certificate ε past s) (hε : Admissible ε) (nonneg : 0 ≤ x)
    (notFirstFit : ¬FirstFitGood ε s.raw) (step : Fallback.advance ε s x = some t) : Certificate ε (past ++ [x]) t :=
  ⟨before.core.advance hε nonneg notFirstFit step,
    before.supported.advance before.core hε nonneg notFirstFit step,
    before.reserve.advance before.core hε notFirstFit step⟩

/-- The selected online continuation: prescribed rules first, then Best Fit;
First Fit may finish when its good situation is reached. -/
inductive Completion {m : ℕ} (ε : ℝ) : State m → List ℝ → (Fin m → List ℝ) → Prop
  | done (s : State m) : Completion ε s [] s.raw.physical
  | firstFit {s : State m} {input : List ℝ} {final : Fin m → List ℝ}
      (good : FirstFitGood ε s.raw)
      (added : Fin (firstFitEligible ε s.raw).card → List ℝ)
      (execution : FirstFitRun (fun i => 18 - 2 * ε - firstFitInitial ε s.raw i) (fun _ => []) input added)
      (physical : PackingRun (fun _ => 18 - 2 * ε) s.raw.physical input final)
      (frozen : ∀ b, s.raw.tag b = .frozen → final b = s.raw.physical b) : Completion ε s input final
  | step {s next : State m} {x : ℝ} {rest : List ℝ} {final : Fin m → List ℝ}
      (notFirstFit : ¬FirstFitGood ε s.raw) (placed : Fallback.advance ε s x = some next)
      (later : Completion ε next rest final) : Completion ε s (x :: rest) final

theorem Certificate.complete {m : ℕ} {ε : ℝ} {past : List ℝ} {s : State m}
    (certificate : Certificate ε past s) (hε : Admissible ε) (positive : 0 < m)
    (future : List ℝ) (feasible : ListFeasible m (past ++ future)) :
    ∃ final, Completion ε s future final := by
  classical
  induction future generalizing past s with
  | nil => exact ⟨s.raw.physical, .done s⟩
  | cons x rest ih =>
    by_cases good : FirstFitGood ε s.raw
    · obtain ⟨added, final, firstFit, physical, frozen⟩ := certificate.core.firstFitGood_frozen hε certificate.supported feasible good
      exact ⟨final, .firstFit good added firstFit physical frozen⟩
    · have prefixState : ListFeasible m (past ++ [x]) := by
        have full : ListFeasible m ((past ++ [x]) ++ rest) := by simpa only [List.append_assoc, List.singleton_append] using feasible
        exact full.prefix
      obtain ⟨next, step⟩ := certificate.core.advance_exists hε positive certificate.supported certificate.reserve prefixState
      have nonneg := (feasible.item_bounds x (by simp)).1
      obtain ⟨final, later⟩ := ih (certificate.advance hε nonneg good step)
        (by simpa only [List.append_assoc, List.singleton_append] using feasible)
      exact ⟨final, .step good step later⟩

theorem Completion.physical {m : ℕ} {ε : ℝ} {past input : List ℝ} {s : State m} {final : Fin m → List ℝ}
    (completion : Completion ε s input final) (ledger : Ledger ε past s)
    (nonneg : ∀ x ∈ input, 0 ≤ x) : PackingRun (fun _ => 18 - 2 * ε) s.raw.physical input final := by
  induction completion generalizing past with
  | done => exact .nil _
  | firstFit good added execution physical frozen => exact physical
  | @step s next x rest final notFirstFit placed later ih =>
    have first := advance_physical_run ledger.account (nonneg x (by simp)) placed
    exact first.append (ih (ledger.advance (nonneg x (by simp)) placed)
      (fun y member => nonneg y (List.mem_cons_of_mem _ member)))

theorem Completion.frozen {m : ℕ} {ε : ℝ} {input : List ℝ} {s : State m} {final : Fin m → List ℝ}
    (completion : Completion ε s input final) (occupied : Occupied s) :
    ∀ b, s.raw.tag b = .frozen → final b = s.raw.physical b := by
  induction completion with
  | done => intro b _; rfl
  | firstFit good added execution physical frozen => exact frozen
  | step notFirstFit placed later ih =>
    intro b frozen
    have preserved := advance_frozen_preserved occupied placed b frozen
    exact (ih (advance_occupied occupied placed) b preserved.1).trans preserved.2.1

theorem Certificate.finish_frozen {m : ℕ} {ε : ℝ} {past future : List ℝ} {s : State m}
    (certificate : Certificate ε past s) (hε : Admissible ε) (positive : 0 < m)
    (feasible : ListFeasible m (past ++ future)) :
    ∃ final, Completion ε s future final ∧
      PackingRun (fun _ => 18 - 2 * ε) s.raw.physical future final ∧
      (∀ b, s.raw.tag b = .frozen → final b = s.raw.physical b) := by
  obtain ⟨final, completion⟩ := certificate.complete hε positive future feasible
  exact ⟨final, completion, completion.physical certificate.core.ledger
    (fun x member => (feasible.item_bounds x (List.mem_append_right _ member)).1),
    completion.frozen certificate.core.ledger.occupied⟩

end BinStretching.Starting.Fallback
