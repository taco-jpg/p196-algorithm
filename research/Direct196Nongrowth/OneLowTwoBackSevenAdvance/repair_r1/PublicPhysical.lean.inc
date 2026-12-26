theorem physical_seven_advance
    (e u : Nat → Nat) (E L j : Nat)
    (he : Admissible E e) (hu : Admissible L u)
    (hEL : L=E+1) (heg : carry e E=1)
    (heu : ∀ k, k<L → nextColumns e E k=u k)
    (hj : j<E) (hFirst : u 0=1)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hUL : carry u j=0) (hUB : carry u (L-j)=0)
    (hTL : carry (nextColumns u L) j=0)
    (hTB : carry (nextColumns u L) (L-j)=1)
    (hRL : carry (nextColumns (nextColumns u L) L) j=1)
    (hRB : carry (nextColumns (nextColumns u L) L) (L-j)=0)
    (hECurrent : e j=4+9*carry e (E-j))
    (hEMatched : carry e (j+1)=carry e (E-j))
    (hSeven : u j=7)
    (hNine : nextColumns (nextColumns (nextColumns u L) L) L j=9)
    (hNextCover : let Q := nextColumns (nextColumns (nextColumns u L) L) L
      Q (j+1)=9 ∨ Q (j+1)=10 ∨ Q (j+1)=11 ∨ Q (j+1)=14) :
    SevenAdvanceProfile e u E L j := by
  let k := j+1
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  have hjL : j<L := by omega
  have hkLe : k≤E := Nat.succ_le_of_lt hj
  have hkL : k<L := by omega
  have hCover : Q j=9 ∨ Q j=10 ∨ Q j=11 ∨ Q j=14 := Or.inl hNine
  obtain ⟨hOldRows,hOutU,hOutT,hOutR⟩ :=
    actual_low_zero_zero_one_back_zero_one_zero u L j hu hjL
      hU0 hT0 hR0 hUL hUB hTL hTB hRL hRB hCover
  obtain ⟨hT14,hR9,_hQ9,hUBK,hTBK,hRBK⟩ :=
    three_seven_fields (u j) (T j) (R j) (Q j)
      (carry u (L-(j+1))) (carry T (L-(j+1))) (carry R (L-(j+1))) hOldRows hSeven
  have hULK : carry u k=0 := by
    have hAtU : carry u k=u j/10 := hOutU
    simpa only [hSeven] using hAtU
  have hTLK : carry T k=1 := by
    have hAtT : carry T k=T j/10 := hOutT
    simpa only [hT14] using hAtT
  have hRLK : carry R k=1 := by
    have hAtR : carry R k=(R j+1)/10 := hOutR
    simpa only [hR9] using hAtR
  obtain ⟨hRows,hNextU,hNextT,hNextR⟩ :=
    actual_low_zero_one_one_back_zero_one_zero u L k hu hkL
      hU0 hT0 hR0 hULK hUBK hTLK hTBK hRLK hRBK hNextCover
  have hRange := seven_range (u k) (T k) (R k) (Q k)
    (carry u (L-(k+1))) (carry T (L-(k+1))) (carry R (L-(k+1))) hRows
  have hkE := room_from_first_and_lower u E L k hu hEL hkLe hkL hFirst hRange.1
  obtain ⟨hC1,hC8,hSum⟩ := seven_offset (u k) hRange.1 hRange.2
  have hPred : k-1=j := Nat.add_sub_cancel j 1
  have hPrevious : e (k-1)=4+9*carry e (E-(k-1)) := by
    rw [hPred]
    exact hECurrent
  have hLow : carry e k=carry e (E-(k-1)) := by
    rw [hPred]
    exact hEMatched
  have hNext : nextColumns e E k=4+(u k-4) := (heu k hkL).trans hSum
  have hNextE := matched_e_step e E k 4 (u k-4) he (Nat.zero_lt_succ j) hkE heg
    hC1 hC8 hPrevious hLow hNext
  exact ⟨hSeven,hT14,hR9,hNine,hkE,hECurrent,hEMatched,hULK,hTLK,hRLK,
    hUBK,hTBK,hRBK,hRows,hNextE.1,hNextE.2,hNextU,hNextT,hNextR⟩

