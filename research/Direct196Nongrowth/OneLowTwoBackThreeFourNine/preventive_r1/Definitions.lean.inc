def OneTenOneOneZeroNineProfile (e u : Nat → Nat) (E L j : Nat) : Prop :=
  let k := j+1
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  k<E ∧ u k≤11 ∧ u k=9 ∧ T k=9 ∧ R k=9 ∧ Q k=9 ∧
  carry u (L-(k+1))=1 ∧ carry T (L-(k+1))=1 ∧ carry R (L-(k+1))=0 ∧
  carry u (k+1)=0 ∧ carry T (k+1)=0 ∧ carry R (k+1)=1 ∧
  e j=1+9*carry e (E-j) ∧ carry e k=carry e (E-j) ∧
  e k=8+9*carry e (E-k) ∧ carry e (k+1)=carry e (E-k)

def ThreeFourNineSelectedProgress
    (e u : Nat → Nat) (E L start i selected : Nat) : Prop :=
  ThreeSelectedProgress e u E L start i selected ∧
  (i+2<selected → u (i+2)=4 →
    let j := i+2
    let k := j+1
    OneTenOneOneZeroNineProfile e u E L j ∧
    k<selected ∧ selected-k<selected-j)

