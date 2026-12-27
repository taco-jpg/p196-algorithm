def OppositeNinePairAncestorProfile
    (a e : Nat → Nat) (A E v : Nat) : Prop :=
  let p := v+1
  let q := p+1
  e p=10 ∧ carry e (E-p)=1 ∧ carry e (p+1)=1 ∧
  a p=0 ∧ carry a (A-p)=0 ∧ carry a (p+1)=0 ∧
  e q=8 ∧ carry e (E-q)=0 ∧ carry e (q+1)=0 ∧
  a q=8+9*carry a (A-q) ∧
  carry a (q+1)=carry a (A-q) ∧ carry a (A-q)≤1 ∧
  a p+carry a p+a v+carry a (A-p)=
    e p+10*carry a (A-v)+10*carry a (p+1) ∧
  a q+carry a q+a p+carry a (A-q)=
    e q+10*carry a (A-p)+10*carry a (q+1)

