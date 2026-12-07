module

public import BinStretching.OnlineFeasibleStrategy

/-! # A sequential fold that may stop before consuming the next arrival

The transition sees only the current state and arrival. Left results stop;
right results consume one item. The append equation precisely describes
what happens when an unseen suffix arrives.
-/

@[expose] public section

namespace BinStretching.CausalFold

def run {α β : Type*} (step : α → β → Sum α α) (state : α) : List β → α × List β
  | [] => (state, [])
  | x :: tail => match step state x with
    | .inl next => (next, x :: tail)
    | .inr next => run step next tail

end BinStretching.CausalFold
