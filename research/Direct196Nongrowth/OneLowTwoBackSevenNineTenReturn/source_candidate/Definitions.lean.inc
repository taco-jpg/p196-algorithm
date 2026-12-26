def SevenFourNextPosition (u : Nat → Nat) (L m selected : Nat) : Prop :=
  let Q := MirroredThirdRow u L
  (m<selected ∧ (u m=9 ∨ u m=10)) ∨
  (m=selected ∧
    ((u m=10 ∧ Q m=10) ∨ (u m=11 ∧ Q m=11) ∨ (u m=11 ∧ Q m=14)))

def SevenStrictFifteenProfile (e u : Nat → Nat) (E L s selected : Nat) : Prop :=
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  s<E ∧ u s=15 ∧ T s=12 ∧ R s=4 ∧ Q s=9 ∧
  carry u (L-(s+1))=1 ∧ carry T (L-(s+1))=0 ∧ carry R (L-(s+1))=1 ∧
  carry u (s+1)=1 ∧ carry T (s+1)=1 ∧ carry R (s+1)=0 ∧
  e s=6+9*carry e (E-s) ∧ carry e (s+1)=carry e (E-s) ∧
  ((e s=6 ∧ carry e (E-s)=0 ∧ carry e (s+1)=0) ∨
    (e s=15 ∧ carry e (E-s)=1 ∧ carry e (s+1)=1)) ∧
  s+1≤selected ∧
  ((s+1=E ∧ carry u 2=1) ∨ s+1<E) ∧
  s+1<E ∧
  (carry T 2=1 → s+2<E) ∧
  (u 1=7 → carry u 2=0 ∧ carry T 2=1 ∧ s+2<E)

def SevenNineBranch (e u : Nat → Nat) (E L m selected : Nat) : Prop :=
  let s := m+1
  let T := nextColumns u L
  SevenFourNinePoint u L m ∧ m<selected ∧
  e m=8+9*carry e (E-m) ∧ carry e (m+1)=carry e (E-m) ∧
  ((e m=8 ∧ carry e (E-m)=0 ∧ carry e (m+1)=0) ∨
    (e m=17 ∧ carry e (E-m)=1 ∧ carry e (m+1)=1)) ∧
  s<E ∧ s≤selected ∧ selected-s<selected-m ∧
  (carry T 2=1 → SevenKnownNineContinuation e u E L s selected) ∧
  (u 1=7 → SevenKnownNineContinuation e u E L s selected)

def SevenTenBranch (e u : Nat → Nat) (E L m selected : Nat) : Prop :=
  let s := m+1
  let Q := MirroredThirdRow u L
  e m=9+9*carry e (E-m) ∧ carry e (m+1)=carry e (E-m) ∧
  ((e m=9 ∧ carry e (E-m)=0 ∧ carry e (m+1)=0) ∨
    (e m=18 ∧ carry e (E-m)=1 ∧ carry e (m+1)=1)) ∧
  ((m=selected ∧ Q m=10) ∨
    (m<selected ∧ SevenFourStrictTenPoint u L m ∧ s<E ∧ s≤selected ∧
      selected-s<selected-m ∧
      ((s=selected ∧ (Q s=10 ∨ Q s=11 ∨ Q s=14)) ∨
        (s<selected ∧ SevenStrictFifteenProfile e u E L s selected))))

def SevenNineTenLinks (e u : Nat → Nat) (E L k selected : Nat) : Prop :=
  let ell := k+1
  let m := ell+1
  let T := nextColumns u L
  m<E ∧ m≤selected ∧ selected-m<selected-ell ∧
  9≤u m ∧ u m≤11 ∧ SevenFourNextRows u L m ∧
  SevenFourNextPosition u L m selected ∧
  (u 1=7 → carry u 2=0 ∧ carry T 2=1) ∧
  (u m=9 → SevenNineBranch e u E L m selected) ∧
  (u m=10 → SevenTenBranch e u E L m selected)

def SevenNineTenSelectedProgress
    (e u : Nat → Nat) (E L start i selected : Nat) : Prop :=
  SevenFourReturnSelectedProgress e u E L start i selected ∧
  (i+3<selected → u (i+2)=7 →
    SevenFourReturnProfile e u E L (i+3) ∧
    SevenNineTenLinks e u E L (i+3) selected)

