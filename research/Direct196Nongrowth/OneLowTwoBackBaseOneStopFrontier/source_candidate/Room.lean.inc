theorem one_or_successor_back_is_interior
    (u : Nat → Nat) (E L cursor : Nat)
    (hu : Admissible L u) (hEL : L=E+1)
    (hU0 : carry u L=0) (hFirst : u 0=1)
    (hLe : cursor≤E)
    (hBack : carry u (L-cursor)=1 ∨
      carry (nextColumns u L) (L-cursor)=1) :
    cursor<E := by
  have hULow : carry u 1=0 := by
    change (u 0+0)/10=0
    rw [hFirst]
  have hTLow : carry (nextColumns u L) 1=0 :=
    OneLowTwoBackNineEndpointFrame.first_digit_successor_low_one
      u L hu (by omega) hU0 hFirst
  have hNot : cursor≠E := by
    intro hEqual
    have hIndex : L-cursor=1 := by omega
    rw [hIndex] at hBack
    rcases hBack with hUBack | hTBack
    · exact (by decide : (0:Nat)≠1) (hULow.symm.trans hUBack)
    · exact (by decide : (0:Nat)≠1) (hTLow.symm.trans hTBack)
  omega

