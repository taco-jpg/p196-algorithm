def ThreeNextRows (x y z q eta theta phi : Nat) : Prop :=
  (x=4 ∧ y=9 ∧ z=9 ∧ q=9 ∧ eta=1 ∧ theta=1 ∧ phi=0) ∨
  (x=6 ∧ y=12 ∧ z=4 ∧ q=9 ∧ eta=0 ∧ theta=0 ∧ phi=0) ∨
  (x=7 ∧ y=14 ∧ z=9 ∧ q=9 ∧ eta=0 ∧ theta=1 ∧ phi=0) ∨
  (x=6 ∧ y=12 ∧ z=4 ∧ q=10 ∧ eta=0 ∧ theta=0 ∧ phi=1) ∨
  (x=6 ∧ y=12 ∧ z=5 ∧ q=11 ∧ eta=0 ∧ theta=1 ∧ phi=0) ∨
  (x=6 ∧ y=13 ∧ z=6 ∧ q=14 ∧ eta=1 ∧ theta=0 ∧ phi=1)

def ThreeStrictRows (x y z eta theta phi : Nat) : Prop :=
  (x=4 ∧ y=9 ∧ z=9 ∧ eta=1 ∧ theta=1 ∧ phi=0) ∨
  (x=6 ∧ y=12 ∧ z=4 ∧ eta=0 ∧ theta=0 ∧ phi=0) ∨
  (x=7 ∧ y=14 ∧ z=9 ∧ eta=0 ∧ theta=1 ∧ phi=0)

def ThreeExitRows (x y z q eta theta phi : Nat) : Prop :=
  (x=6 ∧ y=12 ∧ z=4 ∧ q=10 ∧ eta=0 ∧ theta=0 ∧ phi=1) ∨
  (x=6 ∧ y=12 ∧ z=5 ∧ q=11 ∧ eta=0 ∧ theta=1 ∧ phi=0) ∨
  (x=6 ∧ y=13 ∧ z=6 ∧ q=14 ∧ eta=1 ∧ theta=0 ∧ phi=1)

def ThreeAdvanceProfile (e u : Nat → Nat) (E L p : Nat) : Prop :=
  let j := p+1
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  u p=3 ∧ T p=6 ∧ R p=14 ∧ Q p=9 ∧ j<E ∧
  e p=3+9*carry e (E-p) ∧ carry e j=carry e (E-p) ∧
  carry u j=0 ∧ carry T j=0 ∧ carry R j=1 ∧
  carry u (L-j)=0 ∧ carry T (L-j)=1 ∧ carry R (L-j)=0 ∧
  ThreeNextRows (u j) (T j) (R j) (Q j)
    (carry u (L-(j+1))) (carry T (L-(j+1))) (carry R (L-(j+1))) ∧
  e j=(u j-3)+9*carry e (E-j) ∧ carry e (j+1)=carry e (E-j) ∧
  carry u (j+1)=u j/10 ∧ carry T (j+1)=T j/10 ∧
  carry R (j+1)=(R j+1)/10

def ThreeSelectedProgress
    (e u : Nat → Nat) (E L start i selected : Nat) : Prop :=
  EightSelectedProgress e u E L start i selected ∧
  (i+1<selected →
    let p := i+1
    let j := p+1
    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    ThreeAdvanceProfile e u E L p ∧ j≤selected ∧ selected-j<selected-p ∧
    ((j<selected ∧ Q j=9 ∧
        ThreeStrictRows (u j) (T j) (R j)
          (carry u (L-(j+1))) (carry T (L-(j+1))) (carry R (L-(j+1))) ∧
        (u j=6 → j+1=selected ∧ selected=E ∧
          u (j+1)=1 ∧ T (j+1)=2 ∧ R (j+1)=5 ∧ Q (j+1)=10) ∧
        (u 1=7 → u j≠6)) ∨
     (j=selected ∧ ThreeExitRows (u j) (T j) (R j) (Q j)
        (carry u (L-(j+1))) (carry T (L-(j+1))) (carry R (L-(j+1))))))
