import Period43.Census

namespace Period43

-- These are finite computations, using Lean's native evaluator.
theorem coverage : allBelow (checkOne bytes) bound = true := by native_decide

theorem counts : count fast = 9920 ∧ count (fun w => fast w && minimal w) = 244 ∧
    count minimal = 49940 := by native_decide

theorem sharpWitness : Solution (witness bytes 81284) ∧ Has (witness bytes 81284) 81284 ∧
    outside (witness bytes 81284) = 7 := by native_decide

def tight (w : Nat) : Bool :=
  if fast w && minimal w then decide (outside (witness bytes w) = 7) else false

theorem tight_check : allBelow (fun w => !tight w || decide (w = 81284)) bound = true :=
  by native_decide

end Period43
