import P196.Foundations.LychrelDigitSums
namespace Direct196Overflow.COneAOneG47LastHeadNatDraft
set_option autoImplicit false
private theorem flat_zero_one_emits_one
    (x b : Nat) (bound : x≤18) (bit : b≤1)
    (reverse : (x+b)/10=1)
    (emitted : 1=x%10+(x+b)%10) : x=10 ∧ b=1 := by
  by_cases nine : x=9
  · subst x
    omega
  · have lower : 10≤x := by omega
    omega

private theorem flat_one_one_emits_nine
    (x b : Nat) (bound : x≤18) (bit : b≤1)
    (reverse : (x+b)/10=1)
    (emitted : 9=(x+1)%10+(x+b)%10) : x=14 ∧ b=0 := by
  by_cases nine : x=9
  · subst x
    omega
  · have lower : 10≤x := by omega
    omega

private theorem flat_one_zero_emits_ten
    (x b : Nat) (bit : b≤1) (reverse : (x+b)/10=0)
    (emitted : 10=(x+1)%10+(x+b)%10) : x=4 ∧ b=1 := by
  have upper : x≤9 := by omega
  by_cases nine : x=9
  · subst x
    omega
  · have strict : x≤8 := by omega
    omega

private theorem flat_zero_one_emits_fourteen
    (x b : Nat) (bound : x≤18) (bit : b≤1)
    (reverse : (x+b)/10=1)
    (emitted : 14=x%10+(x+b)%10) : x=17 ∧ b=0 := by
  by_cases nine : x=9
  · subst x
    omega
  · have lower : 10≤x := by omega
    omega

private theorem growing_four_limits_next
    (x h b z u : Nat) (bound : x≤18) (bitH : h≤1) (bitB : b≤1)
    (reverse : h=(x+b)/10)
    (here : 4=x%10+(1+h)%10)
    (emittedNext : u=(z+x/10)%10+(x+b)%10) : u≤13 := by
  have alternatives : x=3 ∨ x=12 := by omega
  have digitBound : (z+x/10)%10<10 := Nat.mod_lt _ (by decide)
  rcases alternatives with three | twelve <;> subst x <;> omega

end Direct196Overflow.COneAOneG47LastHeadNatDraft
