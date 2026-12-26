theorem physical_three_advance
    (e u : Nat → Nat) (E L p : Nat)
    (he : Admissible E e) (hu : Admissible L u)
    (hEL : L=E+1) (heg : carry e E=1)
    (heu : ∀ j, j<L → nextColumns e E j=u j)
    (hp : p<E)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hUL : carry u p=0) (hUB : carry u (L-p)=0)
    (hTL : carry (nextColumns u L) p=1)
    (hTB : carry (nextColumns u L) (L-p)=0)
    (hRL : carry (nextColumns (nextColumns u L) L) p=1)
    (hRB : carry (nextColumns (nextColumns u L) L) (L-p)=1)
    (hECurrent : e p=3+9*carry e (E-p))
    (hEMatched : carry e (p+1)=carry e (E-p))
    (hNine : nextColumns (nextColumns (nextColumns u L) L) L p=9)
    (hNextCover : let Q := nextColumns (nextColumns (nextColumns u L) L) L
      Q (p+1)=9 ∨ Q (p+1)=10 ∨ Q (p+1)=11 ∨ Q (p+1)=14) :
    ThreeAdvanceProfile e u E L p := by
  let j := p+1
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  have hpL : p<L := by omega
  have hjL : j<L := by omega
  have hCover : Q p=9 ∨ Q p=10 ∨ Q p=11 ∨ Q p=14 := Or.inl hNine
  obtain ⟨hRows,hU3,hULJ,hTLJ,hRLJ⟩ :=
    actual_low_zero_one_one_back_zero_zero_one u L p hu hpL
      hU0 hT0 hR0 hUL hUB hTL hTB hRL hRB hCover
  obtain ⟨_hX,hT6,hR14,_hQ,hUBJ,hTBJ,hRBJ⟩ :=
    departure_strict (u p) (T p) (R p) (Q p)
      (carry u (L-(p+1))) (carry T (L-(p+1))) (carry R (L-(p+1))) hRows hNine
  have hWU : nextWidth u L=L := by
    unfold nextWidth
    exact if_pos (show carry u L=0 from hU0)
  have hTAdm : Admissible L T := by
    simpa only [hWU] using NormalizationBridge.admissible_next u L hu
  have hNextRoom := room_from_zero_low_one_back T L j hTAdm hjL hT0 hTLJ hTBJ
  have hjE : j<E := by omega
  obtain ⟨hNextRows,hNextU,hNextT,hNextR⟩ :=
    actual_low_zero_zero_one_back_zero_one_zero u L j hu hjL
      hU0 hT0 hR0 hULJ hUBJ hTLJ hTBJ hRLJ hRBJ hNextCover
  have hRange := three_range (u j) (T j) (R j) (Q j)
    (carry u (L-(j+1))) (carry T (L-(j+1))) (carry R (L-(j+1))) hNextRows
  obtain ⟨hC1,hC8,hSum⟩ := three_offset (u j) hRange.1 hRange.2
  have hPred : j-1=p := by omega
  have hPrevious : e (j-1)=3+9*carry e (E-(j-1)) := by
    rw [hPred]
    exact hECurrent
  have hLow : carry e j=carry e (E-(j-1)) := by
    rw [hPred]
    exact hEMatched
  have hNext : nextColumns e E j=3+(u j-3) := (heu j hjL).trans hSum
  have hNextE := matched_e_step e E j 3 (u j-3) he (Nat.zero_lt_succ p) hjE heg
    hC1 hC8 hPrevious hLow hNext
  exact ⟨hU3,hT6,hR14,hNine,hjE,hECurrent,hEMatched,hULJ,hTLJ,hRLJ,
    hUBJ,hTBJ,hRBJ,hNextRows,hNextE.1,hNextE.2,hNextU,hNextT,hNextR⟩
