import P196.W20ScalarT240.Terminal56SixSixteenTwelveWidthEightAlgebra
import P196.W20ScalarT240.Terminal56SixSixteenTwelveHigh61Actual
import P196.W20ScalarT240.Terminal49HighWidthEightActual
import P196.W20ScalarT240.Tail

namespace W20ScalarT240.Terminal56SixSixteenTwelveWidthEight
open ExceptionalPrefix ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private abbrev actual_edge := p196TwelveHelper0
private abbrev phase_lt := p196TwelveHelper1
private abbrev take_succ_getD := p196TwelveHelper5

private theorem phase_edge (rows : List (List Nat)) (hc : capsB 7 rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (s : Nat) (hs : s≤58) :
    edgeB 7 (base+s) (rows.getD (base+s) []) (rows.getD (base+(s+1)) [])=true := by
  have ht : base+s<240 := by omega
  have hn : base+s+1<240 := by omega
  have he := actual_edge 7 rows hc (base+s) ht
  rw [Nat.mod_eq_of_lt hn] at he
  simpa only [Nat.add_assoc] using he

private theorem width_seven_excluded
    (rows : List (List Nat)) (hc : capsB 7 rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (q55 : (rows.getD (base+55) []).take 6=[7,6,3,5,8,6])
    (h55 : highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 6=0) :
    False := by
  have edge55 := phase_edge rows hc base hb 55 (by decide)
  have p55 := edge_ports 7 (base+55) _ _ edge55
  have tail55 := caps_scalar_tail 7 rows hc (base+55) (phase_lt base 55 hb (by decide))
  change (rows.getD (base+55) []).getD 6 0=scalar (base+55) at tail55
  have full55 : (rows.getD (base+55) []).take 7=rows.getD (base+55) [] := by
    rw [←p55.1]
    simp
  have initial : rows.getD (base+55) []=row55 base := by
    calc
      _ = (rows.getD (base+55) []).take 7 := full55.symm
      _ = (rows.getD (base+55) []).take 6 ++ [(rows.getD (base+55) []).getD 6 0] :=
        take_succ_getD _ 6 (by rw [p55.1]; decide)
      _ = row55 base := by rw [q55,tail55]; rfl
  have q56 : row56 base=rows.getD (base+56) [] := by
    change Terminal49HighWidthEight.physicalNext 7 (base+55) (row55 base)=_
    rw [←initial]
    exact (Terminal49HighWidthEight.edge_next 7 (base+55) _ _
      (phase_edge rows hc base hb 55 (by decide))).symm
  have q57 : row57 base=rows.getD (base+57) [] := by
    change Terminal49HighWidthEight.physicalNext 7 (base+56) (row56 base)=_
    rw [q56]
    exact (Terminal49HighWidthEight.edge_next 7 (base+56) _ _
      (phase_edge rows hc base hb 56 (by decide))).symm
  have q58 : row58 base=rows.getD (base+58) [] := by
    change Terminal49HighWidthEight.physicalNext 7 (base+57) (row57 base)=_
    rw [q57]
    exact (Terminal49HighWidthEight.edge_next 7 (base+57) _ _
      (phase_edge rows hc base hb 57 (by decide))).symm
  have q59 : row59 base=rows.getD (base+59) [] := by
    change Terminal49HighWidthEight.physicalNext 7 (base+58) (row58 base)=_
    rw [q58]
    exact (Terminal49HighWidthEight.edge_next 7 (base+58) _ _
      (phase_edge rows hc base hb 58 (by decide))).symm
  have first : highCarryAt (row55 base) (scalarCarry (base+55)) 6=0 := by
    rw [←initial]
    exact h55
  have tail59 : (row59 base).getD 6 0=scalar (base+59) := by
    rw [q59]
    exact caps_scalar_tail 7 rows hc (base+59) (phase_lt base 59 hb (by decide))
  rcases hb with rfl | rfl | rfl
  · exact boundary 0 first tail59
  · exact boundary 1 first tail59
  · exact boundary 2 first tail59

theorem caps_phase56_six_sixteen_twelve_width_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16)
    (h12 : (rows.getD (base+56) []).getD 5 0=12) :
    ∃ (z : Fin 19) (a b c d e f k : Fin 2),
      Terminal56SixSixteenTwelveHigh61.ActualProfile width rows base z a b c d e f k ∧
      8≤width := by
  obtain ⟨z,a,b,c,d,e,f,k,p⟩ :=
    Terminal56SixSixteenTwelveHigh61.caps_phase56_six_sixteen_twelve_high61_profile
      width rows hc base hb h56 h16 h12
  have widthEight : 8≤width := by
    by_cases h : 8≤width
    · exact h
    · have seven : width=7 := by
        have lower := p.width_seven
        omega
      subst width
      have q55six : (rows.getD (base+55) []).take 6=[7,6,3,5,8,6] := by
        simpa only [List.take_take] using congrArg (List.take 6) p.q55
      exact (width_seven_excluded rows hc base hb q55six p.cut55_six).elim
  exact ⟨z,a,b,c,d,e,f,k,p,widthEight⟩

theorem caps_phase56_six_sixteen_twelve_width_eight
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16)
    (h12 : (rows.getD (base+56) []).getD 5 0=12) : 8≤width := by
  obtain ⟨z,a,b,c,d,e,f,k,p,h⟩ :=
    caps_phase56_six_sixteen_twelve_width_profile width rows hc base hb h56 h16 h12
  exact h

#print axioms caps_phase56_six_sixteen_twelve_width_profile
#print axioms caps_phase56_six_sixteen_twelve_width_eight
end W20ScalarT240.Terminal56SixSixteenTwelveWidthEight
