def OddFourTerminalPoint (u : Nat → Nat) (L j : Nat) : Prop :=
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  ThreeNextRows (u j) (T j) (R j) (Q j)
    (carry u (L-(j+1))) (carry T (L-(j+1))) (carry R (L-(j+1))) ∧
  carry u (j+1)=u j/10 ∧ carry T (j+1)=T j/10 ∧
  carry R (j+1)=(R j+1)/10

def OddFiveTerminalRows (x t r q eta theta phi : Nat) : Prop :=
  (x=10 ∧ t=1 ∧ r=4 ∧ q=9 ∧ eta=1 ∧ theta=1 ∧ phi=1) ∨
  (x=11 ∧ t=2 ∧ r=5 ∧ q=10 ∧ eta=0 ∧ theta=0 ∧ phi=0) ∨
  (x=11 ∧ t=2 ∧ r=5 ∧ q=11 ∧ eta=0 ∧ theta=0 ∧ phi=1) ∨
  (x=11 ∧ t=3 ∧ r=7 ∧ q=14 ∧ eta=1 ∧ theta=0 ∧ phi=0)

def OddFiveTerminalPoint (u : Nat → Nat) (L j : Nat) : Prop :=
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  OddFiveTerminalRows (u j) (T j) (R j) (Q j)
    (carry u (L-(j+1))) (carry T (L-(j+1))) (carry R (L-(j+1))) ∧
  carry u (j+1)=u j/10 ∧ carry T (j+1)=(T j+1)/10 ∧
  carry R (j+1)=R j/10

def OddSixTerminalRows (x t r q eta theta phi : Nat) : Prop :=
  (x=15 ∧ t=11 ∧ r=4 ∧ q=9 ∧ eta=1 ∧ theta=1 ∧ phi=0) ∨
  (x=15 ∧ t=11 ∧ r=4 ∧ q=10 ∧ eta=1 ∧ theta=1 ∧ phi=1)

def OddSixTerminalPoint (u : Nat → Nat) (L j : Nat) : Prop :=
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  OddSixTerminalRows (u j) (T j) (R j) (Q j)
    (carry u (L-(j+1))) (carry T (L-(j+1))) (carry R (L-(j+1))) ∧
  carry u (j+1)=u j/10 ∧ carry T (j+1)=(T j+1)/10 ∧
  carry R (j+1)=(R j+1)/10

def OddFourTerminalFollowing (e u : Nat → Nat) (E L p selected : Nat) : Prop :=
  let j := p+1
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  u p=4 ∧ T p=9 ∧ R p=9 ∧ Q p=9 ∧
  e p=3+9*carry e (E-p) ∧ carry e j=carry e (E-p) ∧
  carry u j=0 ∧ carry T j=0 ∧ carry R j=1 ∧
  carry u (L-j)=0 ∧ carry T (L-j)=1 ∧ carry R (L-j)=0 ∧
  OddFourTerminalPoint u L j ∧
  e j=(u j-3)+9*carry e (E-j) ∧ carry e (j+1)=carry e (E-j) ∧
  OddMatchedCases (e j) (carry e (E-j)) (carry e (j+1)) (u j-3) ∧
  ((j<selected ∧ Q j=9 ∧
      ThreeStrictRows (u j) (T j) (R j)
        (carry u (L-(j+1))) (carry T (L-(j+1))) (carry R (L-(j+1)))) ∨
   (j=selected ∧
      ThreeExitRows (u j) (T j) (R j) (Q j)
        (carry u (L-(j+1))) (carry T (L-(j+1))) (carry R (L-(j+1)))))

def OddFiveTerminalFollowing (e u : Nat → Nat) (E L p selected : Nat) : Prop :=
  let j := p+1
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  u p=5 ∧ T p=12 ∧ R p=4 ∧ Q p=9 ∧
  e p=4+9*carry e (E-p) ∧ carry e j=carry e (E-p) ∧
  carry u j=0 ∧ carry T j=1 ∧ carry R j=0 ∧
  carry u (L-j)=1 ∧ carry T (L-j)=0 ∧ carry R (L-j)=0 ∧
  OddFiveTerminalPoint u L j ∧
  e j=(u j-4)+9*carry e (E-j) ∧ carry e (j+1)=carry e (E-j) ∧
  OddMatchedCases (e j) (carry e (E-j)) (carry e (j+1)) (u j-4) ∧
  ((j<selected ∧ Q j=9 ∧ u j=10) ∨
   (j=selected ∧ u j=11 ∧ (Q j=10 ∨ Q j=11 ∨ Q j=14)))

def OddSixTerminalExit (e u : Nat → Nat) (E L p selected : Nat) : Prop :=
  let j := p+1
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  u p=6 ∧ T p=14 ∧ R p=9 ∧ Q p=9 ∧
  e p=5+9*carry e (E-p) ∧ carry e j=carry e (E-p) ∧
  carry u j=0 ∧ carry T j=1 ∧ carry R j=1 ∧
  carry u (L-j)=1 ∧ carry T (L-j)=1 ∧ carry R (L-j)=0 ∧
  OddSixTerminalPoint u L j ∧ j=selected ∧ Q j=10 ∧
  u j=15 ∧ T j=11 ∧ R j=4 ∧
  carry u (L-(j+1))=1 ∧ carry T (L-(j+1))=1 ∧ carry R (L-(j+1))=1 ∧
  carry u (j+1)=1 ∧ carry T (j+1)=1 ∧ carry R (j+1)=0 ∧
  e p=5 ∧ carry e (E-p)=0 ∧ carry e j=0 ∧
  e j=9 ∧ output e j=9 ∧ carry e (E-j)=1 ∧
  carry e (E-(j+1))=1 ∧ carry e (j+1)=0

def OddTerminalSuccessor (e u : Nat → Nat) (E L p selected : Nat) : Prop :=
  OddOneTenIncoming e u E L p ∧ p<selected ∧ p+1≤selected ∧ p+1<E ∧
  selected-(p+1)<selected-p ∧
  (OddFourTerminalFollowing e u E L p selected ∨
   OddFiveTerminalFollowing e u E L p selected ∨
   OddSixTerminalExit e u E L p selected)
