module

public import BinStretching.FillUpUseOrder

/-! # Observable dispatcher actions of concrete physical operations

Profile preparation has no physical effect. Packing, source completion,
stage transitions and promotion updates are recorded separately.
-/

@[expose] public section

namespace BinStretching.RuleOne.Controller

open FillUpPolicy

def FFKind.openAction {m : ℕ} (kind : FFKind) (b : Fin m) : Action m :=
  if kind = .large then .large b else .ffOpen kind b

def Operation.events {m : ℕ} {ε : ℝ} {initial capacity ignored : Fin m → ℝ}
    {s t : State m ε ignored} {items : List ℝ}
    (op : Operation initial capacity ignored ε s items t) : List (Action m) :=
  match op with
  | .ffPack (kind := k) a => [.ffPack k a.j.val ((s.layout.ffBinding k).address ⟨a.j.val, a.opened⟩)]
  | .ffOpen (kind := k) a _ _ _ => [FFKind.openAction k a.bin]
  | .mixed a => [.removed a.bin]
  | .retained _ b _ _ _ _ _ => [.removed b]
  | .hardPack (kind := k) a => [.hardPack k a.current]
  | .hardStart (kind := k) a => [.hardStart k a.bin]
  | .hardAdvance (kind := k) a _ _ => [.hardAdvance k a.next a.bin]
  | .immediate a _ _ => [.immediate a.bin]
  | .stageTwo _ _ _ _ => [.stageTwo]
  | .stageThree _ _ _ _ => [.stageThree]
  | .stageFour _ _ => [.stageFour]
  | .promote _ _ _ => [.update]
  | .finishFunding _ _ _ => [.finishFunding]
  | _ => []

inductive ActionTrace {m : ℕ} (initial capacity ignored : Fin m → ℝ) (ε : ℝ) :
    State m ε ignored → List (Fin m) → List ℝ → List (Action m) → State m ε ignored → List (Fin m) → Prop
  | refl (s order) : ActionTrace initial capacity ignored ε s order [] [] s order
  | next {s t u order order' actions prior items}
      (previous : ActionTrace initial capacity ignored ε s order prior actions t order')
      (op : Operation initial capacity ignored ε t items u) (physical : op.PhysicalChoices) :
      ActionTrace initial capacity ignored ε s order (items ++ prior) (actions ++ op.events) u (recordUse order' op.packedBin)

theorem Operation.trace {m : ℕ} {ε : ℝ} {initial capacity ignored : Fin m → ℝ}
    {s t : State m ε ignored} {items : List ℝ}
    (op : Operation initial capacity ignored ε s items t) (physical : op.PhysicalChoices) (order : List (Fin m)) :
    ActionTrace initial capacity ignored ε s order items op.events t (recordUse order op.packedBin) := by
  simpa only [List.nil_append, List.append_nil] using ActionTrace.next (.refl s order) op physical

theorem ActionTrace.trans {m : ℕ} {ε : ℝ} {initial capacity ignored : Fin m → ℝ}
    {s t u : State m ε ignored} {order middle last : List (Fin m)} {xs ys : List ℝ} {first second : List (Action m)}
    (a : ActionTrace initial capacity ignored ε s order xs first t middle)
    (b : ActionTrace initial capacity ignored ε t middle ys second u last) :
    ActionTrace initial capacity ignored ε s order (ys ++ xs) (first ++ second) u last := by
  induction b with
  | refl => simpa only [List.append_nil, List.nil_append] using a
  | next previous op physical ih => simpa only [List.append_assoc] using ActionTrace.next (ih a) op physical

end BinStretching.RuleOne.Controller
