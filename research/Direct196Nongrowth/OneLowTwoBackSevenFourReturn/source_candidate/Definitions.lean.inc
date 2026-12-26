def SevenFourReturnProfile (e u : Nat → Nat) (E L k : Nat) : Prop :=
  let ell := k+1
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  e 0=10 ∧ ell<E ∧ 2≤u ell ∧
  u ell=4 ∧ T ell=9 ∧ R ell=9 ∧ Q ell=9 ∧
  carry u (L-(ell+1))=1 ∧ carry T (L-(ell+1))=0 ∧ carry R (L-(ell+1))=0 ∧
  carry u (ell+1)=0 ∧ carry T (ell+1)=1 ∧ carry R (ell+1)=1 ∧
  e k=3+9*carry e (E-k) ∧ carry e ell=carry e (E-k) ∧
  e ell=1+9*carry e (E-ell) ∧ carry e (ell+1)=carry e (E-ell)

def SevenFourReturnSelectedProgress
    (e u : Nat → Nat) (E L start i selected : Nat) : Prop :=
  SevenSelectedProgress e u E L start i selected ∧
  (i+3<selected → u (i+2)=7 →
    let k := i+3
    let ell := k+1
    SevenFourReturnProfile e u E L k ∧
    ell<selected ∧ selected-ell<selected-k)

