import P196.W20ScalarT240.Terminal78NextElevenExcludedAlgebra
import P196.W20ScalarT240.Terminal73ElevenIncomingActual
import P196.W20ScalarT240.ShiftedColumnDualTrap

namespace W20ScalarT240.Terminal78NextElevenExcluded
open ExceptionalPrefix ColumnNormalization Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

abbrev Q (rows : List (List Nat)) (base s : Nat) : List Nat := rows.getD (base+s) []
private abbrev take_value := p196SeventyThreeFourteenTakeValue
private abbrev take_succ_getD := p196LateLowerTakeSucc
private abbrev actual_edge := p196LateLowerEdge

/-- This local obstruction needs only the actual78 pair, the actual next
four-coordinate row, and width4. The two new cut4 inlets remain distinct
until the inverse theorem derives their values from those same rows. -/
theorem caps_phase78_next_one_eleven_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hw4 : 4≤width)
    (pair78 : (Q rows base 78).take 2=[7,4])
    (entryNext : (rows.getD ((base+80)%240) []).take 4=[17,3,1,11]) : False := by
  have ports78 := edge_ports width (base+78) _ _
    (actual_edge width rows hc (base+78) (by omega))
  let u0 := (Q rows base 78).getD 2 0
  have raw3 : (Q rows base 78).take 3=[7,4,u0] := by
    calc
      _ = (Q rows base 78).take 2++[u0] :=
        take_succ_getD _ 2 (by rw [ports78.1]; omega)
      _ = [7,4,u0] := by
        simp only [pair78,List.cons_append,List.nil_append]
  have ub : u0≤18 := ports78.2.2.1 u0
    (List.mem_of_mem_take (by rw [raw3]; simp))
  let u : Fin 19 := ⟨u0,Nat.lt_succ_of_le ub⟩
  let v0 := (Q rows base 78).getD 3 0
  have raw4 : (Q rows base 78).take 4=[7,4,u.val,v0] := by
    calc
      _ = (Q rows base 78).take 3++[v0] :=
        take_succ_getD _ 3 (by rw [ports78.1]; omega)
      _ = [7,4,u.val,v0] := by
        simp only [raw3,List.cons_append,List.nil_append]; rfl
  have vb : v0≤18 := ports78.2.2.1 v0
    (List.mem_of_mem_take (by rw [raw4]; simp))
  let v : Fin 19 := ⟨v0,Nat.lt_succ_of_le vb⟩
  have q78 : (Q rows base 78).take 4=[7,4,u.val,v.val] := raw4
  obtain ⟨f,fcut,out78⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 78 (by decide) (by decide) 4 (by decide) hw4 4 (by decide)
  have q79 : (Q rows base 79).take 4=row79 u v f := by
    simpa only [q78,row79] using out78
  obtain ⟨g,gcut,edge79⟩ := LatePrefixBoundary.caps_phase79_inlet
    width rows hc base hb 4 (by decide) hw4
  have qnext : (rows.getD ((base+80)%240) []).take 4=next u v f g := by
    have image := (ActualPrefixForward.partial_edge_forward 79 _ _ g.val edge79).2
    change (rows.getD ((base+80)%240) []).take 4=
      step 79 ((Q rows base 79).take 4) g.val at image
    have cropped := congrArg (List.take 4) image
    simpa only [List.take_take,Nat.min_self,q79,next] using cropped
  have forced := inverse_next_eleven u v f g (qnext.symm.trans entryNext)
  rcases forced with ⟨u15,v9,fzero,gzero⟩
  have literal78 : (Q rows base 78).take 4=[7,4,15,9] := by
    simpa only [u15,v9] using q78
  have low78 : lowCarryAt (Q rows base 78)
      (leftLow (base+78) (cut (base+78))) 4=1 := by
    unfold lowCarryAt
    rw [literal78]
    rcases hb with rfl | rfl | rfl <;> decide
  have high78 : highCarryAt (Q rows base 78) (scalarCarry (base+78)) 4=0 :=
    fcut.symm.trans fzero
  have high79 : highCarryAt (Q rows base 79) (scalarCarry (base+79)) 4=0 :=
    gcut.symm.trans gzero
  have value78 : (Q rows base 78).getD 3 0=9 :=
    take_value _ _ 4 3 (by decide) literal78
  have previous : highDigitAt (Q rows base 78)
      (scalarCarry (base+78)) (4-1)=9 := by
    change highDigitAt (Q rows base 78) (scalarCarry (base+78)) 3=9
    rw [highDigitAt_eq _ _ 3 (by rw [ports78.1]; omega)]
    change ((Q rows base 78).getD 3 0+
      highCarryAt (Q rows base 78) (scalarCarry (base+78)) 4)%10=9
    rw [value78,high78]
  have edge77 := actual_edge width rows hc (base+77) (by omega)
  have edge78 := actual_edge width rows hc (base+78) (by omega)
  have next77 : (base+77+1)%240=base+78 := by omega
  have next78 : (base+78+1)%240=base+79 := by omega
  have before : base+78-1=base+77 := by omega
  rw [next77] at edge77
  rw [next78] at edge78
  have edgeA : edgeB width (base+78-1) (Q rows base 77) (Q rows base 78)=true := by
    simpa only [before] using edge77
  have clockA : clock (base+78-1)=0 := by
    rcases hb with rfl | rfl | rfl <;> rfl
  have advanceA : advance (base+78-1)≠1 := by
    rcases hb with rfl | rfl | rfl <;> decide
  have clockB : clock (base+78)=1 := by
    rcases hb with rfl | rfl | rfl <;> rfl
  have advanceB : advance (base+78)≠1 := by
    rcases hb with rfl | rfl | rfl <;> decide
  have target : highCarryAt (Q rows base 79)
      (scalarCarry ((base+78+1)%240)) 4=0 := by
    simpa only [next78] using high79
  exact ShiftedColumnDualTrap.shifted_no_dual_trap width (base+78)
    (Q rows base 77) (Q rows base 78) (Q rows base 79)
    edgeA edge78 clockA advanceA clockB advanceB 4 (by decide) hw4
    low78 high78 target previous

/-- The original incoming73 profile, including the full earlier69/72
history and its seven shallower cuts, remains available to consumers. -/
structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (w : Fin 19) (a b c d e f g : Fin 2) : Prop where
  prior : Terminal73ElevenIncoming.ActualProfile width rows base w a b c d e f g
  pair78 : (Q rows base 78).take 2=[7,4]
  next_pair : (rows.getD ((base+80)%240) []).take 2=[17,3]
  next_one_fourth_ne_eleven :
    (rows.getD ((base+80)%240) []).getD 2 0=1 →
      (rows.getD ((base+80)%240) []).getD 3 0≠11

theorem caps_phase73_eleven_next_eleven_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (Q rows base 73).take 3=[11,12,11]) :
    ∃ w : Fin 19, ∃ a b c d e f g : Fin 2,
      ActualProfile width rows base w a b c d e f g := by
  obtain ⟨w,a,b,c,d,e,f,g,prior⟩ :=
    Terminal73ElevenIncoming.caps_phase73_eleven_profile width rows hc base hb entry
  have hw4 : 4≤width := Nat.le_trans (by decide : 4≤5) prior.width_five
  have selected := prior.selected
  rcases selected with ⟨_,_,_,_,_,_,old78pair,oldNextPair,_⟩
  have pair78 : (Q rows base 78).take 2=[7,4] := by
    have cropped := congrArg (List.take 2) prior.q78
    simpa only [List.take_take,Nat.min_eq_left (by decide : 2≤3),old78pair] using cropped
  have nextPair : (rows.getD ((base+80)%240) []).take 2=[17,3] := by
    have cropped := congrArg (List.take 2) prior.qnext
    simpa only [List.take_take,Nat.min_eq_left (by decide : 2≤3),oldNextPair] using cropped
  have excluded : (rows.getD ((base+80)%240) []).getD 2 0=1 →
      (rows.getD ((base+80)%240) []).getD 3 0≠11 := by
    intro one eleven
    have portsNext := edge_ports width ((base+80)%240) _ _
      (actual_edge width rows hc ((base+80)%240) (Nat.mod_lt _ (by decide)))
    have next3 : (rows.getD ((base+80)%240) []).take 3=[17,3,1] := by
      calc
        _ = (rows.getD ((base+80)%240) []).take 2++
            [(rows.getD ((base+80)%240) []).getD 2 0] :=
          take_succ_getD _ 2 (by rw [portsNext.1]; omega)
        _ = [17,3,1] := by
          simp only [nextPair,one,List.cons_append,List.nil_append]
    have next4 : (rows.getD ((base+80)%240) []).take 4=[17,3,1,11] := by
      calc
        _ = (rows.getD ((base+80)%240) []).take 3++
            [(rows.getD ((base+80)%240) []).getD 3 0] :=
          take_succ_getD _ 3 (by rw [portsNext.1]; omega)
        _ = [17,3,1,11] := by
          simp only [next3,eleven,List.cons_append,List.nil_append]
    exact caps_phase78_next_one_eleven_excluded width rows hc base hb hw4 pair78 next4
  exact ⟨w,a,b,c,d,e,f,g,⟨prior,pair78,nextPair,excluded⟩⟩

theorem caps_phase73_eleven_next_one_fourth_ne_eleven
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (Q rows base 73).take 3=[11,12,11])
    (nextOne : (rows.getD ((base+80)%240) []).getD 2 0=1) :
    (rows.getD ((base+80)%240) []).getD 3 0≠11 := by
  obtain ⟨w,a,b,c,d,e,f,g,p⟩ :=
    caps_phase73_eleven_next_eleven_profile width rows hc base hb entry
  exact p.next_one_fourth_ne_eleven nextOne

#print axioms caps_phase78_next_one_eleven_excluded
#print axioms caps_phase73_eleven_next_eleven_profile
#print axioms caps_phase73_eleven_next_one_fourth_ne_eleven
end W20ScalarT240.Terminal78NextElevenExcluded
