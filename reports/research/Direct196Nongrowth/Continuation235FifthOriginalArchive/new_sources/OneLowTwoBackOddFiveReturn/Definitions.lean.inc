def OddFiveReturnPoint (u : Nat → Nat) (L k : Nat) : Prop :=
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  R k=9 ∧ Q k=9 ∧
  carry T (L-(k+1))=1 ∧ carry R (L-(k+1))=1 ∧
  carry u (k+1)=1 ∧ carry R (k+1)=0 ∧
  ((u k=14 ∧ T k=9 ∧ carry u (L-(k+1))=0 ∧ carry T (k+1)=0) ∨
   (u k=16 ∧ T k=14 ∧ carry u (L-(k+1))=1 ∧ carry T (k+1)=1))

def OddFiveStrictReturn (e u : Nat → Nat) (E L p selected : Nat) : Prop :=
  let j := p+1
  let k := j+1
  let n := k+1
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  OddFiveTerminalFollowing e u E L p selected ∧ j<selected ∧
  u j=10 ∧ T j=1 ∧ R j=4 ∧ Q j=9 ∧
  e j=6+9*carry e (E-j) ∧ carry e k=carry e (E-j) ∧
  carry u k=1 ∧ carry T k=0 ∧ carry R k=0 ∧
  carry u (L-k)=1 ∧ carry T (L-k)=1 ∧ carry R (L-k)=1 ∧
  k≤selected ∧ k<E ∧ OddFiveReturnPoint u L k ∧
  u k=14 ∧ T k=9 ∧ R k=9 ∧ Q k=9 ∧
  carry u (L-(k+1))=0 ∧ carry T (L-(k+1))=1 ∧ carry R (L-(k+1))=1 ∧
  e k=8+9*carry e (E-k) ∧ carry e n=carry e (E-k) ∧
  OddMatchedCases (e k) (carry e (E-k)) (carry e n) 8 ∧
  k<selected ∧ n≤selected ∧ n<E ∧ selected-n<selected-p ∧
  Frame e u E L n 8 ∧ OddFiveReturnFrontier e u E L n selected

def OddFiveTerminalProgress (e u : Nat → Nat) (E L p selected : Nat) : Prop :=
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  OddFiveTerminalFollowing e u E L p selected ∧
  (((p+1)=selected ∧ u (p+1)=11 ∧
      (Q (p+1)=10 ∨ Q (p+1)=11 ∨ Q (p+1)=14)) ∨
   OddFiveStrictReturn e u E L p selected)
