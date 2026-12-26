theorem selected_base_one_paired_frontier
    (e u : Nat → Nat) (E L origin currentStop selected : Nat)
    (he : Admissible E e) (hu : Admissible L u)
    (hEL : L=E+1) (heg : carry e E=1)
    (heu : ∀ v, v<L → nextColumns e E v=u v)
    (hCurrent0 : 0<currentStop) (hCurrentE : currentStop<E)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hOrigin : origin<currentStop)
    (hLe : currentStop≤selected) (hSelectedRoom : selected<L)
    (hFrame : Frame e u E L currentStop 1)
    (hCases : u currentStop=4 ∨ u currentStop=6 ∨ u currentStop=8)
    (hEqual : currentStop=selected → u currentStop=8)
    (hPrefix : ∀ v, currentStop≤v → v<selected → MirroredThirdRow u L v=9)
    (hExit : MirroredThirdRow u L selected=10 ∨
      MirroredThirdRow u L selected=11 ∨ MirroredThirdRow u L selected=14) :
    BaseOnePairedFrontier e u E L origin currentStop selected := by
  have hParent := selected_base_one_stop_frontier e u E L origin currentStop selected
    he hu hEL heg heu hCurrent0 hCurrentE hU0 hT0 hR0
    hOrigin hLe hSelectedRoom hFrame hCases hEqual hPrefix hExit
  refine ⟨hParent,?_⟩
  intro hFirst hSecond hFour hFirstSeven hSecondSeven hLaterStrict hLaterFour
  have hAdvanced : BaseOneAdvancedComplete e u E L currentStop selected :=
    (hParent.2 hFirst hFour).1
  have hLTwo : 2≤L := width_at_least_two E L currentStop hEL hCurrent0 hCurrentE
  have hTTwo : carry (nextColumns u L) 2=1 :=
    prefix_one_seven_t_carry_two u L hu hLTwo hU0 hFirst hSecond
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
  obtain ⟨hBridge,hReturn,pairedN,hSamePrefix,hStrongStop,hStop,_hSupplierRank⟩ :=
    paired_four_return_from_prefix e u E L k selected
      he hu hEL heg heu hU0 hT0 hR0 hEThree hLowAt
      hNextUL hNextUB hNextTL hNextTB hNextRL hNextRB
      hKStrict hSelectedRoom hTailPrefix hExitAt hFirst hTTwo hLaterStrict hLaterFour
  have hBridgeAt : OddSevenFourBridge e u E L (currentStop+2) selected := hBridge
  have hReturnAt : FourReturnCorridor e u E L (currentStop+3) selected := hReturn
  have hPrefixAt : MirroredSelectedPrefix u L (currentStop+5) selected := hSamePrefix
  have hStrongAt : MirroredPairedStop e u E L (currentStop+4) selected pairedN := hStrongStop
  have hStopAt : BelowAncestorPairedStop e u E L (currentStop+4) selected pairedN := hStop
  have hStopLe : currentStop+4+2*pairedN+1≤selected := hStopAt.2.1
  obtain ⟨hCurrentRank,hOriginRank⟩ :=
    stop_rank_below_origin origin currentStop selected pairedN hOrigin hStopLe
  refine ⟨⟨hBridgeAt,hReturnAt,pairedN,hStopAt,hCurrentRank,hOriginRank⟩,
    pairedN,hPrefixAt,hStrongAt,hStopAt,hCurrentRank,hOriginRank,?_⟩
  intro hEndpoint
  rw [hEndpoint]
  exact hStopAt.2.2.1

