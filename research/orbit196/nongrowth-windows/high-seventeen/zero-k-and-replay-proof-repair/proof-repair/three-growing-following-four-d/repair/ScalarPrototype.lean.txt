private theorem repair_first_ae
    (A E D an ab ax en eb ex : Nat)
    (hA : A≤18 ∧ an≤1 ∧ ab≤1 ∧ ax≤1 ∧
      10*an≤A ∧ A≤10*an+9 ∧ 10*ab≤A+ax ∧ A+ax≤10*ab+9)
    (hE : E≤18 ∧ en≤1 ∧ eb≤1 ∧ ex≤1 ∧
      10*en≤E+1 ∧ E+1≤10*en+9 ∧ 10*eb≤E+ex ∧ E+ex≤10*eb+9)
    (hD : 4≤D ∧ D≤9)
    (hAE : E+10*an=A+8+ab)
    (hED : D+10*(en+1)=E+12+eb) :
    en=1 ∧ eb=1 ∧ E=D+7 ∧ an=ab ∧ A+1=D+9*ab := by
  omega

private theorem repair_second_ae
    (A E D an ax en eb ex : Nat)
    (hA : A≤18 ∧ an≤1 ∧ ax≤1 ∧
      10*an≤A+1 ∧ A+1≤10*an+9 ∧ A+ax≤9)
    (hE : E≤18 ∧ en≤1 ∧ eb≤1 ∧ ex≤1 ∧
      10*en≤E ∧ E≤10*en+9 ∧ 10*eb≤E+ex ∧ E+ex≤10*eb+9)
    (hD : 4≤D ∧ D≤9)
    (hAE : E+10*an=A+10)
    (hED : D+10*en=E+2+eb) :
    an=0 ∧ en=1 ∧ eb=1 ∧ E=D+7 ∧ A+3=D := by
  omega

private theorem repair_first_f_balance
    (F P l pb b A n : Nat)
    (hPhase : (P=5 ∧ l=0 ∧ pb=0) ∨ (P=14 ∧ l=1 ∧ pb=1))
    (hEq : A+10*(n+pb)=F+P+l+b) :
    A+10*n=F+5+b := by
  rcases hPhase with h | h <;> omega

private theorem repair_second_f_balance
    (F P l pb b A n : Nat)
    (hPhase : (P=6 ∧ l=0 ∧ pb=0) ∨ (P=15 ∧ l=1 ∧ pb=1))
    (hEq : A+10*(n+pb)=F+P+l+b) :
    A+10*n=F+6+b := by
  rcases hPhase with h | h <;> omega
