import P196.Actual196C2BOneLowSeventhTerminalScalar

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example : ∀ (c7 b6 b7 d5 d6 r5 r6 s5 rc7 rc8 rb6 rb7 rb8 rd6 rd7 rr5 rr6 : Nat),
    (c7=12 ∨ c7=13) →
    rc7≤1 → rc8≤1 → rb8≤1 →
    rd7≤1 → rr6≤1 →
    SevenColumn.carry 9 rc7=1 →
    b6=SevenColumn.lowDigit 9 0+SevenColumn.lowDigit 9 rc7 →
    b7=SevenColumn.lowDigit c7 0+SevenColumn.lowDigit c7 rc8 →
    SevenColumn.carry b6 rb7=rb6 →
    SevenColumn.carry b7 rb8=rb7 →
    d5=SevenColumn.lowDigit 15 1+SevenColumn.lowDigit 15 rb6 →
    d6=SevenColumn.lowDigit b6 1+SevenColumn.lowDigit b6 rb7 →
    SevenColumn.carry d6 rd7=rd6 →
    r5=SevenColumn.lowDigit d5 0+SevenColumn.lowDigit d5 rd6 →
    r6=SevenColumn.lowDigit d6 (SevenColumn.carry d5 0)+
      SevenColumn.lowDigit d6 rd7 →
    SevenColumn.carry r5 rr6=rr5 →
    s5=SevenColumn.lowDigit r5 0+SevenColumn.lowDigit 4 rr5 →
    (s5=7 ∨ s5=8) →
    r5=3 ∧ r6=0 ∧ s5=7 ∧ rb6=0 ∧ rb7=0 ∧ rd6=1 ∧ rd7=1 ∧
      b6=9 ∧ b7≤7 ∧ d5=11 ∧ d6=9 :=
  @Actual196C2BOneLowSeventhTerminalScalar.nine_low_seventh_terminal_fields

#check @Actual196C2BOneLowSeventhTerminalScalar.nine_low_seventh_terminal_fields
#print axioms Actual196C2BOneLowSeventhTerminalScalar.nine_low_seventh_terminal_fields

#check @Actual196C2BOneLowSeventhTerminalScalar.nine_low_seventh_terminal_fields
