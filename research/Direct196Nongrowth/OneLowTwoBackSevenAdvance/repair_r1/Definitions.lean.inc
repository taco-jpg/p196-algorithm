def SevenNextRows (x y z q eta theta phi : Nat) : Prop :=
  (x=5 ∧ y=11 ∧ z=4 ∧ q=9 ∧ eta=1 ∧ theta=1 ∧ phi=0) ∨
  (x=7 ∧ y=14 ∧ z=9 ∧ q=9 ∧ eta=0 ∧ theta=0 ∧ phi=0) ∨
  (x=5 ∧ y=11 ∧ z=4 ∧ q=10 ∧ eta=1 ∧ theta=1 ∧ phi=1) ∨
  (x=6 ∧ y=12 ∧ z=5 ∧ q=11 ∧ eta=0 ∧ theta=0 ∧ phi=0) ∨
  (x=6 ∧ y=12 ∧ z=6 ∧ q=14 ∧ eta=0 ∧ theta=1 ∧ phi=1)

def SevenExitRows (x y z q eta theta phi : Nat) : Prop :=
  (x=5 ∧ y=11 ∧ z=4 ∧ q=10 ∧ eta=1 ∧ theta=1 ∧ phi=1) ∨
  (x=6 ∧ y=12 ∧ z=5 ∧ q=11 ∧ eta=0 ∧ theta=0 ∧ phi=0) ∨
  (x=6 ∧ y=12 ∧ z=6 ∧ q=14 ∧ eta=0 ∧ theta=1 ∧ phi=1)

def SevenAdvanceProfile (e u : Nat → Nat) (E L j : Nat) : Prop :=
  let k := j+1
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  u j=7 ∧ T j=14 ∧ R j=9 ∧ Q j=9 ∧ k<E ∧
  e j=4+9*carry e (E-j) ∧ carry e k=carry e (E-j) ∧
  carry u k=0 ∧ carry T k=1 ∧ carry R k=1 ∧
  carry u (L-k)=0 ∧ carry T (L-k)=1 ∧ carry R (L-k)=0 ∧
  SevenNextRows (u k) (T k) (R k) (Q k)
    (carry u (L-(k+1))) (carry T (L-(k+1))) (carry R (L-(k+1))) ∧
  e k=(u k-4)+9*carry e (E-k) ∧ carry e (k+1)=carry e (E-k) ∧
  carry u (k+1)=u k/10 ∧ carry T (k+1)=(T k+1)/10 ∧
  carry R (k+1)=(R k+1)/10

def SevenSelectedProgress
    (e u : Nat → Nat) (E L start i selected : Nat) : Prop :=
  ThreeFourNineSelectedProgress e u E L start i selected ∧
  (i+2<selected → u (i+2)=7 →
    let j := i+2
    let k := j+1
    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    SevenAdvanceProfile e u E L j ∧ k≤selected ∧ selected-k<selected-j ∧
    ((k<selected ∧ u k=7 ∧ T k=14 ∧ R k=9 ∧ Q k=9 ∧
        carry u (L-(k+1))=0 ∧ carry T (L-(k+1))=0 ∧ carry R (L-(k+1))=0 ∧
        carry u (k+1)=0 ∧ carry T (k+1)=1 ∧ carry R (k+1)=1 ∧
        e k=3+9*carry e (E-k) ∧ carry e (k+1)=carry e (E-k)) ∨
     (k=selected ∧ SevenExitRows (u k) (T k) (R k) (Q k)
        (carry u (L-(k+1))) (carry T (L-(k+1))) (carry R (L-(k+1))))))

