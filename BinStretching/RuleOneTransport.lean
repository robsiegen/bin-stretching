module

public import BinStretching.RuleOnePrefix

/-!
# Preservation of Rule-1 bindings under physical and stage operations

Retired methods may keep their final trace: later insertions into their
forced-closed bins extend the bound physical lists. First-use ownership
does not change during promotions or stage clearing.
-/

@[expose] public section

namespace BinStretching.RuleOne

def FFBinding.after_steps {m n keep : ℕ} {capacity upper released : Fin n → ℝ}
    {s : OrderedFirstFit.State n} {run : OrderedFirstFit.Run keep capacity upper s}
    {initial physicalCapacity ignored : Fin m → ℝ} {physical next : CreditedPacking.State m}
    (b : FFBinding run released ignored physical)
    (steps : CreditedPacking.Steps initial physicalCapacity physical next) :
    FFBinding run released ignored next where
  address := b.address
  contents i := (b.contents i).trans (steps.contents_sublist _)
  credit := b.credit

def ItemBinding.after_steps {m : ℕ} {items : List ℝ} {owned : Finset (Fin m)}
    {initial capacity : Fin m → ℝ} {physical next : CreditedPacking.State m}
    (b : ItemBinding items owned physical)
    (steps : CreditedPacking.Steps initial capacity physical next) :
    ItemBinding items owned next where
  own := b.own
  contents i hi := (b.contents i hi).trans (steps.contents_sublist i)
  inputs := b.inputs
  used := b.used

/-- A physical insertion into an existing local position updates both
lists together. This applies to tracked and mixed insertion constructors. -/
def FFBinding.after_insert {m n keep : ℕ} {capacity upper released : Fin n → ℝ}
    {s : OrderedFirstFit.State n} {run : OrderedFirstFit.Run keep capacity upper s}
    {ignored : Fin m → ℝ} {physical : CreditedPacking.State m}
    (b : FFBinding run released ignored physical) (j : Fin n) (hj : j.val < s.opened) (x : ℝ)
    (own : Fin n → List ℝ)
    (nextRun : OrderedFirstFit.Run keep capacity upper
      ⟨s.opened, Function.update s.bins j (x :: s.bins j), own⟩) :
    FFBinding nextRun released ignored
      (CreditedPacking.put physical (b.address ⟨j.val, hj⟩) x) where
  address := b.address
  contents i := by
    by_cases he : i.val = j.val
    · have hindex : (⟨i.val, i.isLt.trans_le run.shape.1⟩ : Fin n) = j := Fin.ext he
      have haddress : i = ⟨j.val, hj⟩ := Fin.ext he
      simpa only [CreditedPacking.put, haddress, Function.update_self, hindex] using
        (b.contents i).cons_cons x
    · have hindex : (⟨i.val, i.isLt.trans_le run.shape.1⟩ : Fin n) ≠ j := fun hh => he (congrArg Fin.val hh)
      have haddress : b.address i ≠ b.address ⟨j.val, hj⟩ := by
        intro hh
        exact he (congrArg (fun q : Fin s.opened => q.val) (b.address.injective hh))
      simpa only [CreditedPacking.put, Function.update_of_ne haddress, Function.update_of_ne hindex] using b.contents i
  credit := b.credit

def Prefix.transport {m : ℕ} {ε : ℝ} {ignored initial capacity : Fin m → ℝ}
    {physical next : PhysicalPool.State m} {table nextTable : FillUpStages.State (Fin m)}
    {funding nextFunding : StageOneFunding.State m}
    (p : Prefix ε ignored physical table funding)
    (steps : CreditedPacking.Steps initial capacity physical.packing next.packing)
    (forced : table.forced ⊆ nextTable.forced)
    (histories : next.pool.closedSpecial ∪ next.pool.closedOutside ⊆
      (physical.pool.closedSpecial ∪ physical.pool.closedOutside) ∪ nextTable.forced)
    (quarters : nextFunding.quarterBins = funding.quarterBins)
    (larges : nextFunding.largeBins = funding.largeBins) :
    Prefix ε ignored next nextTable nextFunding where
  methods := p.methods
  ffBinding k := (p.ffBinding k).after_steps steps
  hardOwned := p.hardOwned
  hardBinding k := (p.hardBinding k).after_steps steps
  hardClosed := p.hardClosed
  hardClosed_owned := p.hardClosed_owned
  immediateAddress := p.immediateAddress
  immediateBinding := p.immediateBinding.after_steps steps
  fundedQuarter := quarters.trans p.fundedQuarter
  fundedLarge := larges.trans p.fundedLarge
  separate := p.separate
  coverage := by
    intro i hi
    rcases Finset.mem_union.mp (histories hi) with old | new
    · rcases Finset.mem_union.mp (p.coverage old) with hf | hm
      · exact Finset.mem_union_left _ (forced hf)
      · exact Finset.mem_union_right _ hm
    · exact Finset.mem_union_left _ new

theorem close_histories {m : ℕ} (s : BinPool.State m) (b : Fin m) :
    (BinPool.close s b).closedSpecial ∪ (BinPool.close s b).closedOutside =
      insert b (s.closedSpecial ∪ s.closedOutside) := by
  unfold BinPool.close
  split_ifs <;> ext i <;> simp [BinPool.removeSpecial, BinPool.removeOutside]

theorem batch_histories {m : ℕ} {removed : Finset (Fin m)} {s t : BinPool.State m}
    (h : BinPool.RemovalBatch removed s t) :
    t.closedSpecial ∪ t.closedOutside = (s.closedSpecial ∪ s.closedOutside) ∪ removed := by
  induction h with
  | nil => simp
  | cons b fresh unused touched rest ih =>
    rw [ih, close_histories]
    ext i
    simp

/-- Stage removals are charged only to the actual forced-removal set.
No new per-bin volume requirement is imposed when a stage ends. -/
def Prefix.after_forced_removal {m : ℕ} {ε : ℝ} {ignored : Fin m → ℝ}
    {physical : PhysicalPool.State m} {table nextTable : FillUpStages.State (Fin m)}
    {funding : StageOneFunding.State m} {removed : Finset (Fin m)} {pool : BinPool.State m}
    (p : Prefix ε ignored physical table funding)
    (batch : BinPool.RemovalBatch removed physical.pool pool)
    (forced : table.forced ⊆ nextTable.forced) (newForced : removed ⊆ nextTable.forced) :
    Prefix ε ignored ⟨physical.packing, pool⟩ nextTable funding :=
  p.transport (CreditedPacking.Steps.refl (initial := fun _ => 0) (capacity := fun _ => 0) _)
    forced (by
      rw [batch_histories batch]
      exact Finset.union_subset_union (Finset.Subset.refl _) newForced) rfl rfl

end BinStretching.RuleOne
