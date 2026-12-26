  let j := currentStop+1
  let k := j+1
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  have hFollowing : OddSevenFollowing e u E L currentStop selected := hAdvanced.2.1 hFirstSeven
  obtain ⟨_hJStrict,hKLe,_hKE,_hRank,_hUJ,_hTJ,_hRJ,_hQJ,
    _hULK,_hTLK,_hRLK,_hUBK,_hTBK,_hRBK,_hEJ,_hLowK,
    _hLower,_hUpper,hPoint,hECurrent,hCurrentMatched,_hPosition⟩ := hFollowing
  have hSevenAt : u k=7 := hSecondSeven
  have hPointAt : OddSevenPoint u L k := hPoint
  obtain ⟨hRows,hOutU,hOutT,hOutR⟩ := hPointAt
  have hRowsAt : OddSevenNextRows (u k) (T k) (R k) (Q k)
      (carry u (L-(k+1))) (carry T (L-(k+1))) (carry R (L-(k+1))) := hRows
  have hOutUAt : carry u (k+1)=u k/10 := hOutU
  have hOutTAt : carry T (k+1)=(T k+1)/10 := hOutT
  have hOutRAt : carry R (k+1)=R k/10 := hOutR
  have hEAt : e k=(u k-4)+9*carry e (E-k) := hECurrent
  have hLowAt : carry e (k+1)=carry e (E-k) := hCurrentMatched
  obtain ⟨hTK,hRK,hQK,hNextUB,hNextTB,hNextRB⟩ :=
    seven_reentry_fields (u k) (T k) (R k) (Q k)
      (carry u (L-(k+1))) (carry T (L-(k+1))) (carry R (L-(k+1))) hRowsAt hSevenAt
  have hExitAt : Q selected=10 ∨ Q selected=11 ∨ Q selected=14 := hExit
  have hKStrict : k<selected := nine_before_selected Q k selected hKLe hQK hExitAt
  have hNextUL : carry u (k+1)=0 := calc
    carry u (k+1)=u k/10 := hOutUAt
    _=0 := by rw [hSevenAt]
  have hNextTL : carry T (k+1)=1 := calc
    carry T (k+1)=(T k+1)/10 := hOutTAt
    _=1 := by rw [hTK]
  have hNextRL : carry R (k+1)=0 := calc
    carry R (k+1)=R k/10 := hOutRAt
    _=0 := by rw [hRK]
  have hEThree : e k=3+9*carry e (E-k) := calc
    e k=(u k-4)+9*carry e (E-k) := hEAt
    _=3+9*carry e (E-k) := by rw [hSevenAt]
  have hTailPrefix : ∀ n, k+1≤n → n<selected → MirroredThirdRow u L n=9 := by
    intro n hLower hUpper
    exact hPrefix n (Nat.le_trans (after_two_cursor currentStop) hLower) hUpper
