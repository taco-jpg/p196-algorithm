private theorem zero_backward_output_cases
    (digit low nextLow back nextBack : Nat)
    (hDigit : digit≤9) (hLow : low≤1) (hNextBack : nextBack≤1)
    (hBalance : digit+10*nextLow+nextBack=10*back+low) :
    digit=0 ∨ digit=1 ∨ digit=9 := by
  omega

private theorem backward_output_near_small
    (digit backward low nextLow back nextBack : Nat)
    (hDigit : digit≤2) (hBackward : backward≤9)
    (hLow : low≤1) (hNextBack : nextBack≤1)
    (hBalance : backward+10*back+low=digit+10*nextLow+nextBack) :
    backward≤3 ∨ backward=9 := by
  omega

private theorem middle_output_exclusions
    (digit backward middle : Nat)
    (hDigit : digit=0 ∨ digit=1 ∨ digit=9)
    (hBackward : backward≤3 ∨ backward=9)
    (hMiddle : middle=digit+backward) :
    middle≠8 ∧ middle≠17 := by
  rcases hDigit with hZero | hOne | hNine <;>
    rcases hBackward with hSmall | hNineBack <;> omega
