private theorem strict_of_le_ne (j selected : Nat) (h : j≤selected)
    (hne : j≠selected) : j<selected := by omega

private theorem nine_before_selected (Q : Nat → Nat) (j selected : Nat)
    (h : j≤selected) (hNine : Q j=9)
    (hExit : Q selected=10 ∨ Q selected=11 ∨ Q selected=14) : j<selected := by
  by_cases hEqual : j=selected
  · have hAt : Q selected=9 := by simpa only [hEqual] using hNine
    rcases hExit with hExit | hExit | hExit <;> omega
  · exact strict_of_le_ne j selected h hEqual

private theorem successor_distance_decreases (k selected : Nat)
    (h : k<selected) : selected-(k+1)<selected-k := by omega

private theorem returned_stop_distance (p selected n : Nat)
    (h : (p+1)+2*n+1≤selected) :
    selected-((p+1)+2*n+1)<selected-p := by omega

private theorem after_two_cursor (i : Nat) : i≤((i+1)+1)+1 := by omega

private theorem small_four_nine_ports (u : Nat → Nat) (L p : Nat)
    (hPoint : FourSmallPoint u L p) (hFour : u p=4)
    (hNine : MirroredThirdRow u L p=9) :
    carry u (p+1)=0 ∧ carry u (L-(p+1))=1 ∧
    carry (nextColumns u L) (p+1)=1 ∧
    carry (nextColumns u L) (L-(p+1))=0 ∧
    carry (nextColumns (nextColumns u L) L) (p+1)=0 ∧
    carry (nextColumns (nextColumns u L) L) (L-(p+1))=1 := by
  rcases hPoint.2.2.2 with h1 | h2 | h3 | h4 | h5 | h6
  · exact False.elim ((by decide : (4:Nat)≠2) (hFour.symm.trans h1.1))
  · exact False.elim ((by decide : (4:Nat)≠3) (hFour.symm.trans h2.1))
  · exact False.elim ((by decide : (4:Nat)≠3) (hFour.symm.trans h3.1))
  · exact False.elim ((by decide : (4:Nat)≠3) (hFour.symm.trans h4.1))
  · exact False.elim ((by decide : (9:Nat)≠14) (hNine.symm.trans h5.2.2.2.1))
  · obtain ⟨_hU,_hT,_hR,_hQ,hUB,hTB,hRB,hUL,hTL,hRL⟩ := h6
    exact ⟨hUL,hUB,hTL,hTB,hRL,hRB⟩

private theorem incoming_excludes_two (e u : Nat → Nat) (E L p : Nat)
    (h : FourSmallIncoming e u E L p) : u p≠2 := by
  obtain ⟨_hPoint,_hPrevious,_hBack,_hInner,_hLow,_hBalance,hNoTwo,_hRows,_hIncoming⟩ := h
  exact hNoTwo

private theorem four_incoming_matched (e u : Nat → Nat) (E L p : Nat)
    (h : FourSmallIncoming e u E L p) (hFour : u p=4) :
    e p=1+9*carry e (E-p) ∧ carry e (p+1)=carry e (E-p) := by
  obtain ⟨_hPoint,_hPrevious,_hBack,_hInner,_hLow,_hBalance,_hNoTwo,_hRows,hIncoming⟩ := h
  rcases hIncoming with ⟨hThree,_hThreeCases⟩ | ⟨_hFour,hCases⟩
  · exact False.elim ((by decide : (4:Nat)≠3) (hFour.symm.trans hThree))
  · rcases hCases with ⟨hA,hB,hLow⟩ | ⟨hA,hB,hLow⟩
    · exact ⟨by rw [hA,hB],hLow.trans hB.symm⟩
    · exact ⟨by rw [hA,hB],hLow.trans hB.symm⟩

private theorem inlet_supplies_frame (e u : Nat → Nat) (E L q : Nat)
    (h : OneTenNineProfile e u E L q) :
    MirroredNinePoint u L q ∧ MirroredPairFrame e u E L q := by
  obtain ⟨hPoint,_hPrevious,_hBack,_hInner,_hLow,_hGrowth,_hBalance,hValue,hMatched,_hAliases⟩ := h
  have hPointCopy := hPoint
  obtain ⟨_hU,_hT,_hR,_hQ,hUB,hTB,hRB,hUL,hTL,hRL⟩ := hPointCopy
  exact ⟨hPoint,hValue,hMatched,hUL,hUB,hTL,hTB,hRL,hRB⟩

private theorem seven_reentry_fields (x t r q eta theta phi : Nat)
    (hRows : OddSevenNextRows x t r q eta theta phi) (hSeven : x=7) :
    t=14 ∧ r=9 ∧ q=9 ∧ eta=0 ∧ theta=0 ∧ phi=1 := by
  rcases hRows with h1 | h2 | h3 | h4 | h5
  · exact h1.2
  · exact False.elim ((by decide : (7:Nat)≠8) (hSeven.symm.trans h2.1))
  · exact False.elim ((by decide : (7:Nat)≠8) (hSeven.symm.trans h3.1))
  · exact False.elim ((by decide : (7:Nat)≠8) (hSeven.symm.trans h4.1))
  · exact False.elim ((by decide : (7:Nat)≠9) (hSeven.symm.trans h5.1))

private theorem ng_emission (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi : i < L) (hc : carry q L = 0) :
    nextColumns q L i = (q i + carry q i) % 10 +
      (q i + carry q (L-(i+1))) % 10 := by
  have h := folded_emission_no_overflow q L i hi ha.2.2.2.1 hc
  have he : L-1-i = L-(i+1) := by omega
  simpa only [he] using h

private theorem prefix_one_seven_t_carry_two
    (u : Nat → Nat) (L : Nat) (hu : Admissible L u)
    (hL : 2≤L) (hU0 : carry u L=0) (hZero : u 0=1) (hOne : u 1=7) :
    carry (nextColumns u L) 2=1 := by
  let T := nextColumns u L
  have hBack0 := carry_bounded u L hu.2.2.1 (L-(0+1)) (Nat.sub_le L (0+1))
  have hBack1 := carry_bounded u L hu.2.2.1 (L-(1+1)) (Nat.sub_le L (1+1))
  have hULow1 : carry u 1=0 := by
    change (u 0+0)/10=0
    rw [hZero]
  have hEmission0 := ng_emission u L 0 hu (by omega) hU0
  have hEmission1 := ng_emission u L 1 hu (by omega) hU0
  rw [hZero] at hEmission0
  rw [hOne,hULow1] at hEmission1
  have hTBounds0 : 2≤T 0 ∧ T 0≤3 := by
    change T 0=(1+0)%10+(1+carry u (L-(0+1)))%10 at hEmission0
    omega
  have hTBounds1 : 14≤T 1 ∧ T 1≤15 := by
    change T 1=(7+0)%10+(7+carry u (L-(1+1)))%10 at hEmission1
    omega
  have hTLow1 : carry T 1=0 := by
    change (T 0+0)/10=0
    omega
  change (T 1+carry T 1)/10=1
  rw [hTLow1]
  omega

private theorem stop_rank_below_origin
    (origin currentStop selected pairedN : Nat)
    (hOrigin : origin<currentStop)
    (hStop : currentStop+4+2*pairedN+1≤selected) :
    selected-(currentStop+4+2*pairedN+1)<selected-currentStop ∧
    selected-(currentStop+4+2*pairedN+1)<selected-origin := by
  omega

