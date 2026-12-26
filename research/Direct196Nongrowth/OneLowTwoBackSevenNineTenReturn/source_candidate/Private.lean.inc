private theorem one_back_room_from_first
    (u : Nat → Nat) (E L s : Nat)
    (hEL : L=E+1) (hsL : s<L)
    (hFirst : u 0=1) (hUB : carry u (L-s)=1) : s<E := by
  have hOne : carry u 1=0 := by
    change (u 0+0)/10=0
    rw [hFirst]
  by_cases hEnd : s=E
  · have hIndex : L-s=1 := by omega
    have hBad : (0:Nat)=1 := by simpa only [hIndex,hOne] using hUB
    exact False.elim (Nat.zero_ne_one hBad)
  · omega

private theorem previous_successor (p : Nat) : (p+1)-1=p := by omega

private theorem inside_e_from_next (E L j : Nat)
    (hEL : L=E+1) (hNext : j+1<L) : j<E := by omega

private theorem start_two (start k : Nat) (hStart : start≤k) :
    start≤(k+1)+1 := by omega

private theorem start_three (start k : Nat) (hStart : start≤k) :
    start≤((k+1)+1)+1 := by omega

private theorem one_back_lower (x eta : Nat) (hEta : eta≤1)
    (hBack : 1=(x+eta)/10) : 9≤x := by omega

private theorem six_width_from_selected (k L selected : Nat)
    (hk : 3≤k) (hBefore : k+1<selected) (hSelected : selected<L) : 6≤L := by omega

private theorem strict_of_le_not_equal (x y : Nat)
    (hLe : x≤y) (hNe : x≠y) : x<y := by omega

private theorem ten_q_from_cover (q : Nat)
    (hCases : q=9 ∨ q=10) (hExit : q=10 ∨ q=11 ∨ q=14) : q=10 := by omega

private theorem six_alias_not_ten (v beta : Nat)
    (hValue : v=6+9*beta) : v≠10 := by omega

private theorem two_successors (s : Nat) : (s+1)+1=s+2 := by omega

private theorem three_below_offset (i : Nat) : 3≤i+3 := by omega

private theorem start_three_flat (start i : Nat) (hStart : start≤i) :
    start≤i+3 := by omega

private theorem next_at_most_selected (p selected : Nat)
    (h : p<selected) : p+1≤selected := by omega

private theorem rank_after_successor (p selected : Nat)
    (h : p<selected) : selected-(p+1)<selected-p := by omega

private theorem same_selected_cover (Q : Nat → Nat) (start m selected : Nat)
    (hStart : start≤m) (hOrder : m≤selected)
    (hExit : Q selected=10 ∨ Q selected=11 ∨ Q selected=14)
    (hPrefix : ∀ j, start≤j → j<selected → Q j=9) :
    Q m=9 ∨ Q m=10 ∨ Q m=11 ∨ Q m=14 := by
  by_cases hEqual : m=selected
  · exact Or.inr (by simpa only [hEqual] using hExit)
  · exact Or.inl (hPrefix m hStart (by omega))

private theorem same_nine_strict (Q : Nat → Nat) (m selected : Nat)
    (hOrder : m≤selected) (hNine : Q m=9)
    (hExit : Q selected=10 ∨ Q selected=11 ∨ Q selected=14) : m<selected := by
  by_cases hEqual : m=selected
  · have hAt : Q selected=9 := by simpa only [hEqual] using hNine
    omega
  · omega

private theorem nine_fields (u : Nat → Nat) (L m : Nat)
    (hRows : SevenFourNextRows u L m) (hNine : u m=9) :
    SevenFourNinePoint u L m := by
  rcases hRows with h | h | h | h | h
  · exact h
  · have hBad : (9:Nat)=10 := hNine.symm.trans h.1
    exact False.elim ((by decide : (9:Nat)≠10) hBad)
  · have hBad : (9:Nat)=10 := hNine.symm.trans h.1
    exact False.elim ((by decide : (9:Nat)≠10) hBad)
  · have hBad : (9:Nat)=11 := hNine.symm.trans h.1
    exact False.elim ((by decide : (9:Nat)≠11) hBad)
  · have hBad : (9:Nat)=11 := hNine.symm.trans h.1
    exact False.elim ((by decide : (9:Nat)≠11) hBad)

private theorem ten_q_cases (u : Nat → Nat) (L m : Nat)
    (hRows : SevenFourNextRows u L m) (hTen : u m=10) :
    MirroredThirdRow u L m=9 ∨ MirroredThirdRow u L m=10 := by
  rcases hRows with h | h | h | h | h
  · have hBad : (10:Nat)=9 := hTen.symm.trans h.1
    exact False.elim ((by decide : (10:Nat)≠9) hBad)
  · exact Or.inl h.2.2.2.1
  · exact Or.inr h.2.2.2.1
  · have hBad : (10:Nat)=11 := hTen.symm.trans h.1
    exact False.elim ((by decide : (10:Nat)≠11) hBad)
  · have hBad : (10:Nat)=11 := hTen.symm.trans h.1
    exact False.elim ((by decide : (10:Nat)≠11) hBad)

private theorem strict_ten_fields (u : Nat → Nat) (L m : Nat)
    (hRows : SevenFourNextRows u L m) (hTen : u m=10)
    (hNine : MirroredThirdRow u L m=9) : SevenFourStrictTenPoint u L m := by
  rcases hRows with h | h | h | h | h
  · have hBad : (10:Nat)=9 := hTen.symm.trans h.1
    exact False.elim ((by decide : (10:Nat)≠9) hBad)
  · exact h
  · have hBad : (9:Nat)=10 := hNine.symm.trans h.2.2.2.1
    exact False.elim ((by decide : (9:Nat)≠10) hBad)
  · have hBad : (10:Nat)=11 := hTen.symm.trans h.1
    exact False.elim ((by decide : (10:Nat)≠11) hBad)
  · have hBad : (10:Nat)=11 := hTen.symm.trans h.1
    exact False.elim ((by decide : (10:Nat)≠11) hBad)

private theorem strict_rows_position (u : Nat → Nat) (L m selected : Nat)
    (hRows : SevenFourNextRows u L m)
    (hOrder : m≤selected)
    (hExit : MirroredThirdRow u L selected=10 ∨
      MirroredThirdRow u L selected=11 ∨ MirroredThirdRow u L selected=14)
    (hStrictNine : m<selected → MirroredThirdRow u L m=9) :
    SevenFourNextPosition u L m selected := by
  let Q := MirroredThirdRow u L
  by_cases hEqual : m=selected
  · have hAt : Q m=10 ∨ Q m=11 ∨ Q m=14 := by
      simpa only [hEqual] using hExit
    refine Or.inr ⟨hEqual,?_⟩
    rcases hRows with h | h | h | h | h
    · have hQ : Q m=9 := h.2.2.2.1
      omega
    · have hQ : Q m=9 := h.2.2.2.1
      omega
    · exact Or.inl ⟨h.1,h.2.2.2.1⟩
    · exact Or.inr (Or.inl ⟨h.1,h.2.2.2.1⟩)
    · exact Or.inr (Or.inr ⟨h.1,h.2.2.2.1⟩)
  · have hLess : m<selected := by omega
    have hQ : Q m=9 := hStrictNine hLess
    refine Or.inl ⟨hLess,?_⟩
    rcases hRows with h | h | h | h | h
    · exact Or.inl h.1
    · exact Or.inr h.1
    · have hBad : (9:Nat)=10 := hQ.symm.trans h.2.2.2.1
      exact False.elim ((by decide : (9:Nat)≠10) hBad)
    · have hBad : (9:Nat)=11 := hQ.symm.trans h.2.2.2.1
      exact False.elim ((by decide : (9:Nat)≠11) hBad)
    · have hBad : (9:Nat)=14 := hQ.symm.trans h.2.2.2.1
      exact False.elim ((by decide : (9:Nat)≠14) hBad)

