import P196.Actual196NongrowthAdjacency.FourteenTwoFiveNongrowingRows
open SevenColumn SevenColumnProjection
open P196.Actual196NongrowthAdjacency.FourteenTwoFiveNongrowingRows
set_option autoImplicit false
set_option Elab.async false

example (a b c : Nat) : firstFourth a b c=10*(1-b)+(if c=0 then 2-a else 6) := rfl

example
    (a b c : Nat) (abit : a≤1) (bbit : b≤1) (cbit : c≤1)
    (s : List Nat) (history : NoOverflow [14,2+9*a,5+9*b,4+9*c] s 0 0) :
    s=[7,1+4*a,2+5*b+10*a,firstFourth a b c] :=
  fourteen_two_five_four_source a b c abit bbit cbit s history

example
    (a b c : Nat) (abit : a≤1) (bbit : b≤1) (cbit : c≤1)
    (s : List Nat) (history : NoOverflow [7,1+4*a,2+5*b+10*a,firstFourth a b c] s 0 0) :
    s=[3,10+2*a,10+5*a+3*b,15*(1-b)+2*c] :=
  seven_one_four_source a b c abit bbit cbit s history

example
    (u v : Nat) (ubit : u≤1) (vbit : v≤1)
    (s : List Nat) (history : NoOverflow [14,11,5,4,7+9*u,2+9*v] s 0 0) :
    s=[7,5,12,11,13+4*u,10*u+5*v] :=
  fourteen_eleven_five_four_six_source u v ubit vbit s history

example
    (u : Nat) (ubit : u≤1)
    (s : List Nat) (history : NoOverflow [7,5,12,11,13+4*u] s 0 0) :
    s=[3,12,15,15,6+2*u] :=
  seven_five_twelve_eleven_five_source u ubit s history

example
    (v : Nat) (vbit : v≤1)
    (s : List Nat) (history : NoOverflow [7,5,12,11,17,10+5*v] s 0 0) :
    s=[3,12,15,15,8,5+2*v] :=
  seven_five_twelve_eleven_seventeen_six_source v vbit s history

#print axioms fourteen_two_five_four_source
#print axioms seven_one_four_source
#print axioms fourteen_eleven_five_four_six_source
#print axioms seven_five_twelve_eleven_five_source
#print axioms seven_five_twelve_eleven_seventeen_six_source
