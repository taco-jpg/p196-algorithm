import P196.W20ScalarT240.Terminal73FifteenThirteenFifthAlgebra
import P196.W20ScalarT240.Terminal73FifteenThirteenIncomingActual
import P196.W20ScalarT240.Terminal73FifteenFourthPortsActual

namespace W20ScalarT240.Terminal73FifteenThirteenFifth
open ColumnNormalization Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

abbrev Q (rows : List (List Nat)) (base s : Nat) : List Nat := rows.getD (base+s) []
abbrev H (rows : List (List Nat)) (base s i : Nat) : Nat :=
  highCarryAt (Q rows base s) (scalarCarry (base+s)) i

private abbrev take_value := p196FifteenEighteenTakeValue
private abbrev take_succ_getD := p196LateLowerTakeSucc
private abbrev actual_edge := p196LateLowerEdge
private abbrev actual_cut := p196LateLowerCut

abbrev IncomingHistory (width : Nat) (rows : List (List Nat)) (base : Nat) : Prop :=
  ∃ u : Fin 2, ∃ z : Fin 19, ∃ a b c d : Fin 2,
    ∃ w x p y f t : Fin 19, ∃ a4 a5 h j e k : Fin 2,
      Terminal73FifteenThirteenIncoming.ActualProfile
        width rows base u z a b c d w x p y f t a4 a5 h j e k

private theorem incoming_rows
    (width : Nat) (rows : List (List Nat)) (base : Nat)
    (incoming : IncomingHistory width rows base) :
    (Q rows base 72).take 5=[7,13,8,16,15] ∨
      (Q rows base 72).take 5=[7,13,17,7,6] := by
  obtain ⟨u,z,a,b,c,d,w,x,p,y,f,t,a4,a5,h,j,e,k,profile⟩ := incoming
  rcases profile.middle with ⟨c0,f8,t7,e0,k1,w16,x15⟩ |
    ⟨c1,f13,t12,e1,k1,w7,x6⟩
  · left
    simpa only [c0,w16,x15,Nat.mul_zero,Nat.add_zero] using profile.prior.q72five
  · right
    simpa only [c1,w7,x6,Nat.mul_one] using profile.prior.q72five

private theorem incoming_width_six
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (source72 : (Q rows base 72).take 5=[7,13,8,16,15] ∨
      (Q rows base 72).take 5=[7,13,17,7,6]) : 6≤width := by
  have hw5 : 5≤width := caps_width_five width rows hc
  by_cases wide : 6≤width
  · exact wide
  · have width5 : width=5 := by omega
    have values : (Q rows base 72).getD 4 0=15 ∨
        (Q rows base 72).getD 4 0=6 := by
      rcases source72 with low | high
      · left
        exact take_value _ _ 5 4 (by decide) low
      · right
        exact take_value _ _ 5 4 (by decide) high
    have scalarValues : scalar (base+72)=8 ∨ scalar (base+72)=14 ∨
        scalar (base+72)=2 := by
      rcases hb with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    have physical := caps_scalar_tail width rows hc (base+72) (by omega)
    rw [width5] at physical
    change (Q rows base 72).getD 4 0=scalar (base+72) at physical
    rcases values with v15 | v6 <;>
      rcases scalarValues with s8 | s14 | s2 <;> omega

private theorem coefficient_transport (q model : List Nat) (r i : Nat)
    (hi : i<r) (image : q.take r=model.take r) :
    q.getD i 0=model.getD i 0 := by
  have actual := take_value q (model.take r) r i hi image
  have modeled := take_value model (model.take r) r i hi rfl
  exact actual.trans modeled.symm

/-- Every old and fresh carry is tied to its actual row and depth.
The original69 incoming history and the full73-to-next-base profile are retained. -/
structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (x u72 : Fin 19) (B C D E F G a72 a73 b74 c75 d76 e77 : Fin 2) : Prop where
  prior : Terminal73FifteenFourthPorts.ActualProfile
    width rows base 13 1 B C D E F G
  incoming : IncomingHistory width rows base
  width6 : 6≤width
  source72 : (Q rows base 72).take 5=[7,13,8,16,15] ∨
    (Q rows base 72).take 5=[7,13,17,7,6]
  u72val : u72.val=(Q rows base 72).getD 5 0
  a72cut : a72.val=H rows base 72 6
  q72six : (Q rows base 72).take 6=(Q rows base 72).take 5++[u72.val]
  image72 : (Q rows base 73).take 5=
    (step 72 ((Q rows base 72).take 6) a72.val).take 5
  link72five : H rows base 72 5=(u72.val+a72.val)/10
  xval : x.val=(Q rows base 73).getD 4 0
  a73cut : a73.val=H rows base 73 5
  b74cut : b74.val=H rows base 74 5
  c75cut : c75.val=H rows base 75 5
  d76cut : d76.val=H rows base 76 5
  e77cut : e77.val=H rows base 77 4
  fourth13 : (Q rows base 73).getD 3 0=13
  cut73four : H rows base 73 4=1
  source_gate : (x.val+a73.val)/10=1
  fifth_lower : 10≤x.val
  fifth_upper : x.val≤16
  low72_upper : (Q rows base 72).take 5=[7,13,8,16,15] → x.val≤15
  q73 : (Q rows base 73).take 5=[11,12,15,13,x.val]
  q74 : (Q rows base 74).take 5=row74 x a73
  q75 : (Q rows base 75).take 5=row75 x a73 b74
  q76 : (Q rows base 76).take 5=row76 x a73 b74 c75
  q77 : (Q rows base 77).take 4=row77 x a73 b74 c75 d76
  link75four : C.val=((row75 x a73 b74).getD 4 0+c75.val)/10
  link77three : E.val=((row77 x a73 b74 c75 d76).getD 3 0+e77.val)/10

theorem caps_phase73_fifteen_thirteen_fifth_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (Q rows base 73).take 3=[11,12,15]) :
    ∃ x u72 : Fin 19, ∃ B C D E F G a72 a73 b74 c75 d76 e77 : Fin 2,
      ActualProfile width rows base x u72 B C D E F G a72 a73 b74 c75 d76 e77 := by
  obtain ⟨w,A,B,C,D,E,F,G,old⟩ :=
    Terminal73FifteenFourthPorts.caps_phase73_fifteen_fourth_profile
      width rows hc base hb entry
  have upperFourth := Terminal73FifteenEighteenClosed.caps_phase73_fifteen_fourth_upper
    width rows hc base hb entry
  have fixed : w.val=13 ∧ A.val=1 := by
    rcases old.selected.1 with thirteen | eighteen
    · exact thirteen
    · have actualFourth := old.wval
      omega
  have ew : w=(13 : Fin 19) := Fin.ext fixed.1
  have ea : A=(1 : Fin 2) := Fin.ext fixed.2
  subst w A
  have entry4 : (Q rows base 73).take 4=[11,12,15,13] := old.q73
  have cut73four : H rows base 73 4=1 := old.acut.symm
  have incoming : IncomingHistory width rows base :=
    Terminal73FifteenThirteenIncoming.caps_phase73_fifteen_thirteen_incoming_profile
      width rows hc base hb entry4
  have source72 := incoming_rows width rows base incoming
  have hw6 : 6≤width := incoming_width_six width rows hc base hb source72
  have hw5 : 5≤width := by omega
  have hw4 : 4≤width := by omega
  have ports72 := edge_ports width (base+72) _ _
    (actual_edge width rows hc (base+72) (by omega))
  have ports73 := edge_ports width (base+73) _ _
    (actual_edge width rows hc (base+73) (by omega))
  let u0 := (Q rows base 72).getD 5 0
  have raw72 : (Q rows base 72).take 6=(Q rows base 72).take 5++[u0] :=
    take_succ_getD _ 5 (by rw [ports72.1]; omega)
  have ub : u0≤18 := ports72.2.2.1 u0
    (List.mem_of_mem_take (by rw [raw72]; simp))
  let u72 : Fin 19 := ⟨u0,Nat.lt_succ_of_le ub⟩
  have q72six : (Q rows base 72).take 6=(Q rows base 72).take 5++[u72.val] := raw72
  obtain ⟨a72,a72cut,out72⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 72 (by decide) (by decide) 6 (by decide) hw6 5 (by decide)
  have image72 : (Q rows base 73).take 5=
      (step 72 ((Q rows base 72).take 6) a72.val).take 5 := out72
  have rec72 := highCarryAt_eq (Q rows base 72) (scalarCarry (base+72)) 5
    (by rw [ports72.1]; omega)
  change H rows base 72 5=
    (u72.val+highCarryAt (Q rows base 72) (scalarCarry (base+72)) 6)/10 at rec72
  rw [←a72cut] at rec72
  let x0 := (Q rows base 73).getD 4 0
  have raw73 : (Q rows base 73).take 5=[11,12,15,13,x0] := by
    calc
      _ = (Q rows base 73).take 4++[x0] :=
        take_succ_getD _ 4 (by rw [ports73.1]; omega)
      _ = [11,12,15,13,x0] := by rw [entry4]
  have xb : x0≤18 := ports73.2.2.1 x0
    (List.mem_of_mem_take (by rw [raw73]; simp))
  let x : Fin 19 := ⟨x0,Nat.lt_succ_of_le xb⟩
  have q73 : (Q rows base 73).take 5=[11,12,15,13,x.val] := raw73
  have sameFifth := coefficient_transport _ _ 5 4 (by decide) image72
  change x.val=(step 72 ((Q rows base 72).take 6) a72.val).getD 4 0 at sameFifth
  have lowUpper : (Q rows base 72).take 5=[7,13,8,16,15] → x.val≤15 := by
    intro low
    have full72 : (Q rows base 72).take 6=[7,13,8,16,15,u72.val] := by
      simpa only [low] using q72six
    rw [sameFifth,full72]
    exact low72_upper u72.val a72.val
      (Nat.le_of_lt_succ u72.isLt) (Nat.le_of_lt_succ a72.isLt)
  have fifthUpper : x.val≤16 := by
    rcases source72 with low | high
    · exact Nat.le_trans (lowUpper low) (by decide : 15≤16)
    · have full72 : (Q rows base 72).take 6=[7,13,17,7,6,u72.val] := by
        simpa only [high] using q72six
      rw [sameFifth,full72]
      exact high72_upper u72.val a72.val
        (Nat.le_of_lt_succ u72.isLt) (Nat.le_of_lt_succ a72.isLt)
  obtain ⟨a73,a73cut,out73⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 73 (by decide) (by decide) 5 (by decide) hw5 5 (by decide)
  have q74 : (Q rows base 74).take 5=row74 x a73 := by
    simpa only [q73,row74] using out73
  obtain ⟨b74,b74cut,out74⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 74 (by decide) (by decide) 5 (by decide) hw5 5 (by decide)
  have q75 : (Q rows base 75).take 5=row75 x a73 b74 := by
    simpa only [q74,row75] using out74
  obtain ⟨c75,c75cut,out75⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 75 (by decide) (by decide) 5 (by decide) hw5 5 (by decide)
  have q76 : (Q rows base 76).take 5=row76 x a73 b74 c75 := by
    simpa only [q75,row76] using out75
  obtain ⟨d76,d76cut,out76⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 76 (by decide) (by decide) 5 (by decide) hw5 4 (by decide)
  have q77 : (Q rows base 77).take 4=row77 x a73 b74 c75 d76 := by
    simpa only [q76,row77] using out76
  obtain ⟨e77,e77cut,_out77⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 77 (by decide) (by decide) 4 (by decide) hw4 4 (by decide)
  have rec73 := actual_cut width rows hc (base+73) (by omega) 4 hw5 _ q73 a73 a73cut
  change H rows base 73 4=(x.val+a73.val)/10 at rec73
  have gate73 : (x.val+a73.val)/10=1 := rec73.symm.trans cut73four
  have rec75 := actual_cut width rows hc (base+75) (by omega) 4 hw5 _ q75 c75 c75cut
  have link75 : C.val=((row75 x a73 b74).getD 4 0+c75.val)/10 :=
    old.ccut.trans rec75
  have rec77 := actual_cut width rows hc (base+77) (by omega) 3 hw4 _ q77 e77 e77cut
  have link77 : E.val=((row77 x a73 b74 c75 d76).getD 3 0+e77.val)/10 :=
    old.ecut.trans rec77
  have notNine : x.val≠9 := by
    intro x9
    have gateNine : (9+a73.val)/10=1 := by simpa only [x9] using gate73
    have a1 := nine_source_bit a73.val (Nat.le_of_lt_succ a73.isLt) gateNine
    have ex : x=(9 : Fin 19) := Fin.ext x9
    have ea73 : a73=(1 : Fin 2) := Fin.ext a1
    have same75 := link75
    rw [ex,ea73,nine_row75] at same75
    change C.val=(8+c75.val)/10 at same75
    have same77 := link77
    rw [ex,ea73,nine_row77] at same77
    change E.val=(11+c75.val+e77.val)/10 at same77
    have cb : c75.val≤1 := Nat.le_of_lt_succ c75.isLt
    have eb : e77.val≤1 := Nat.le_of_lt_succ e77.isLt
    have oldCzero : C.val=0 := by omega
    have oldEone : E.val=1 := by omega
    have oldEzero := later_zero C.val E.val F.val G.val
      old.selected.2.2.2.2.1 oldCzero
    omega
  have fifthLower : 10≤x.val := by
    have ab : a73.val≤1 := Nat.le_of_lt_succ a73.isLt
    omega
  exact ⟨x,u72,B,C,D,E,F,G,a72,a73,b74,c75,d76,e77,{
    prior := old
    incoming := incoming
    width6 := hw6
    source72 := source72
    u72val := rfl
    a72cut := a72cut
    q72six := q72six
    image72 := image72
    link72five := rec72
    xval := rfl
    a73cut := a73cut
    b74cut := b74cut
    c75cut := c75cut
    d76cut := d76cut
    e77cut := e77cut
    fourth13 := take_value _ _ 4 3 (by decide) entry4
    cut73four := cut73four
    source_gate := gate73
    fifth_lower := fifthLower
    fifth_upper := fifthUpper
    low72_upper := lowUpper
    q73 := q73
    q74 := q74
    q75 := q75
    q76 := q76
    q77 := q77
    link75four := link75
    link77three := link77 }⟩

theorem caps_phase73_fifteen_thirteen_fifth_bounds
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (Q rows base 73).take 3=[11,12,15]) :
    (Q rows base 73).getD 3 0=13 ∧ H rows base 73 4=1 ∧
      6≤width ∧ 10≤(Q rows base 73).getD 4 0 ∧
      (Q rows base 73).getD 4 0≤16 := by
  obtain ⟨x,u72,B,C,D,E,F,G,a72,a73,b74,c75,d76,e77,p⟩ :=
    caps_phase73_fifteen_thirteen_fifth_profile width rows hc base hb entry
  refine ⟨p.fourth13,p.cut73four,p.width6,?_,?_⟩
  · simpa only [p.xval] using p.fifth_lower
  · simpa only [p.xval] using p.fifth_upper

#print axioms caps_phase73_fifteen_thirteen_fifth_profile
#print axioms caps_phase73_fifteen_thirteen_fifth_bounds
end W20ScalarT240.Terminal73FifteenThirteenFifth
