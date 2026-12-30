import P196.W20ScalarT240.Terminal78NextOneFourthAlgebra
import P196.W20ScalarT240.Terminal78NextElevenExcludedActual
import P196.W20ScalarT240.Terminal0FourthReturn

namespace W20ScalarT240.Terminal78NextOneFourth
open ExceptionalPrefix ColumnNormalization Terminal76Boundary
open Terminal78NextElevenExcluded
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private abbrev take_value := p196SeventyThreeFourteenTakeValue
private abbrev take_succ_getD := p196LateLowerTakeSucc
private abbrev actual_edge := p196LateLowerEdge

/-- The finite cover retains9. The removed values are excluded only
after attaching the actual next-base row and its SAME predecessor. -/
theorem caps_phase78_next_one_fourth_range
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hw4 : 4≤width)
    (pair78 : (Q rows base 78).take 2=[7,4])
    (nextPair : (rows.getD ((base+80)%240) []).take 2=[17,3])
    (nextOne : (rows.getD ((base+80)%240) []).getD 2 0=1) :
    12≤(rows.getD ((base+80)%240) []).getD 3 0 ∧
      (rows.getD ((base+80)%240) []).getD 3 0≤18 := by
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
        rw [raw3,List.cons_append,List.nil_append]
        rfl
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
  have nextThird := take_value _ _ 4 2 (by decide) qnext
  have nextFourth := take_value _ _ 4 3 (by decide) qnext
  have one : (next u v f g).getD 2 0=1 := nextThird.symm.trans nextOne
  have cover : (rows.getD ((base+80)%240) []).getD 3 0∈
      [9,11,12,13,14,15,16,17,18] := by
    simpa only [nextFourth] using next_one_fourth_cover u v f g one
  have portsNext := edge_ports width ((base+80)%240) _ _
    (actual_edge width rows hc ((base+80)%240) (Nat.mod_lt _ (by decide)))
  have next3 : (rows.getD ((base+80)%240) []).take 3=[17,3,1] := by
    calc
      _ = (rows.getD ((base+80)%240) []).take 2++
          [(rows.getD ((base+80)%240) []).getD 2 0] :=
        take_succ_getD _ 2 (by rw [portsNext.1]; omega)
      _ = [17,3,1] := by
        simp only [nextPair,nextOne,List.cons_append,List.nil_append]
  have next4 : (rows.getD ((base+80)%240) []).take 4=
      [17,3,1,(rows.getD ((base+80)%240) []).getD 3 0] := by
    calc
      _ = (rows.getD ((base+80)%240) []).take 3++
          [(rows.getD ((base+80)%240) []).getD 3 0] :=
        take_succ_getD _ 3 (by rw [portsNext.1]; omega)
      _ = [17,3,1,(rows.getD ((base+80)%240) []).getD 3 0] := by
        simp only [next3,List.cons_append,List.nil_append]
  have notNine : (rows.getD ((base+80)%240) []).getD 3 0≠9 := by
    intro nine
    have literal : (rows.getD ((base+80)%240) []).take 4=[17,3,1,9] := by
      simpa only [nine] using next4
    exact Terminal0FourthReturn.caps_next_base_17319_excluded
      width rows hc base hb hw4 literal
  have notEleven : (rows.getD ((base+80)%240) []).getD 3 0≠11 := by
    intro eleven
    have literal : (rows.getD ((base+80)%240) []).take 4=[17,3,1,11] := by
      simpa only [eleven] using next4
    exact Terminal78NextElevenExcluded.caps_phase78_next_one_eleven_excluded
      width rows hc base hb hw4 pair78 literal
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cover
  omega

/-- The complete original73 incoming history and its actual next11
obstruction remain available. Width and both pairs are inherited
internally; only the final bound is new. -/
structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (w : Fin 19) (a b c d e f g : Fin 2) : Prop where
  prior : Terminal78NextElevenExcluded.ActualProfile
    width rows base w a b c d e f g
  next_one_fourth_range :
    (rows.getD ((base+80)%240) []).getD 2 0=1 →
      12≤(rows.getD ((base+80)%240) []).getD 3 0 ∧
        (rows.getD ((base+80)%240) []).getD 3 0≤18

theorem caps_phase73_eleven_next_one_fourth_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (Q rows base 73).take 3=[11,12,11]) :
    ∃ w : Fin 19, ∃ a b c d e f g : Fin 2,
      ActualProfile width rows base w a b c d e f g := by
  obtain ⟨w,a,b,c,d,e,f,g,prior⟩ :=
    Terminal78NextElevenExcluded.caps_phase73_eleven_next_eleven_profile
      width rows hc base hb entry
  have hw4 : 4≤width := Nat.le_trans (by decide : 4≤5) prior.prior.width_five
  have bounds : (rows.getD ((base+80)%240) []).getD 2 0=1 →
      12≤(rows.getD ((base+80)%240) []).getD 3 0 ∧
        (rows.getD ((base+80)%240) []).getD 3 0≤18 := by
    intro nextOne
    exact caps_phase78_next_one_fourth_range width rows hc base hb
      hw4 prior.pair78 prior.next_pair nextOne
  exact ⟨w,a,b,c,d,e,f,g,⟨prior,bounds⟩⟩

theorem caps_phase73_eleven_next_one_fourth_range
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (Q rows base 73).take 3=[11,12,11])
    (nextOne : (rows.getD ((base+80)%240) []).getD 2 0=1) :
    12≤(rows.getD ((base+80)%240) []).getD 3 0 ∧
      (rows.getD ((base+80)%240) []).getD 3 0≤18 := by
  obtain ⟨w,a,b,c,d,e,f,g,p⟩ :=
    caps_phase73_eleven_next_one_fourth_profile width rows hc base hb entry
  exact p.next_one_fourth_range nextOne

#print axioms caps_phase78_next_one_fourth_range
#print axioms caps_phase73_eleven_next_one_fourth_profile
#print axioms caps_phase73_eleven_next_one_fourth_range
end W20ScalarT240.Terminal78NextOneFourth
