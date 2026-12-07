module

public import BinStretching.RuleOneMethodSteps
public import BinStretching.FirstFitReplanning

/-! # Dispatch steps for the collection of method traces -/

@[expose] public section

namespace BinStretching.RuleOne

def Methods.withFF {ε : ℝ} (a : Methods ε) (k : FFKind) (next : FFMethod ε k) : Methods ε :=
  {a with ff := Function.update a.ff k next}

def Methods.withHard {ε : ℝ} (a : Methods ε) (k : HardKind) (next : HardMethod ε k) : Methods ε :=
  {a with hard := Function.update a.hard k next}

def Methods.withImmediate {ε : ℝ} (a : Methods ε) (x : ℝ) (hx : 9 - ε ≤ x) : Methods ε :=
  {a with
    immediate := x :: a.immediate
    immediate_size := by
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hx
      · exact a.immediate_size y hy}

/-- Every change of a live method is an actual insertion or quota step.
The retain constructor permits extra physical volume after a method has
retired; it cannot increase its ordinary removal count. -/
inductive Evolution {ε : ℝ} : Methods ε → List ℝ → Methods ε → Prop
  | replan (a : Methods ε) (k : FFKind) (plan : (a.ff k).Replan) :
      Evolution a [] (a.withFF k plan.method)
  | administrative (a : Methods ε) : Evolution a [] a
  | retain (a : Methods ε) (x : ℝ) : Evolution a [x] a
  | ffPack (a : Methods ε) (k : FFKind) (j : Fin (a.ff k).n) (x : ℝ)
      (opened : j.val < (a.ff k).state.opened) (nonneg : 0 ≤ x)
      (size : ∀ i, i ≤ j → x ≤ (a.ff k).upper i) (lower : k.itemLower ε x)
      (fits : ((a.ff k).state.bins j).sum + x ≤ (a.ff k).capacity j)
      (first : ∀ i, i < j → (a.ff k).capacity i < ((a.ff k).state.bins i).sum + x) :
      Evolution a [x] (a.withFF k ((a.ff k).pack j x opened nonneg size lower fits first))
  | ffOpen (a : Methods ε) (k : FFKind) (j : Fin (a.ff k).n) (x : ℝ)
      (next : j.val = (a.ff k).state.opened) (nonneg : 0 ≤ x)
      (size : ∀ i, i ≤ j → x ≤ (a.ff k).upper i) (lower : k.itemLower ε x)
      (fits : ((a.ff k).state.bins j).sum + x ≤ (a.ff k).capacity j)
      (first : ∀ i, i < j → (a.ff k).capacity i < ((a.ff k).state.bins i).sum + x) :
      Evolution a [x] (a.withFF k ((a.ff k).openBin j x next nonneg size lower fits first))
  | ffExtra (a : Methods ε) (k : FFKind) (j : Fin (a.ff k).n) (x : ℝ)
      (closed : j.val + k.keep < (a.ff k).state.opened) (nonneg : 0 ≤ x)
      (fits : ((a.ff k).state.bins j).sum + x ≤ (a.ff k).capacity j) :
      Evolution a [x] (a.withFF k ((a.ff k).extra j x closed nonneg fits))
  | hardPack (a : Methods ε) (k : HardKind) (x : ℝ)
      (lower : k.lower ε (a.hard k).β ≤ x) (nonneg : 0 ≤ x)
      (room : (a.hard k).state.active.length < k.quota (a.hard k).state.schedule.phase) :
      Evolution a [x] (a.withHard k ((a.hard k).pack x lower nonneg room))
  | hardAdvance (a : Methods ε) (k : HardKind) (next : GroupSchedule.State)
      (order : GroupSchedule.Step (k.ratio ε (a.hard k).β) (a.hard k).state.schedule next)
      (full : (a.hard k).state.active.length = k.quota (a.hard k).state.schedule.phase)
      (x : ℝ) (lower : k.lower ε (a.hard k).β ≤ x) (nonneg : 0 ≤ x) :
      Evolution a [x] (a.withHard k ((a.hard k).advance next order full x lower nonneg))
  | immediate (a : Methods ε) (x : ℝ) (lower : 9 - ε ≤ x) :
      Evolution a [x] (a.withImmediate x lower)

end BinStretching.RuleOne
