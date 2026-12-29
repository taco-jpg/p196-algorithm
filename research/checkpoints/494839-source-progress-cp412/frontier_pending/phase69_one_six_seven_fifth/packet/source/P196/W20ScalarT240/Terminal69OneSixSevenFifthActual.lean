import P196.W20ScalarT240.Terminal69OneSixSevenFifthAlgebra
import P196.W20ScalarT240.Terminal69OneFourthRefinedActual
import P196.W20ScalarT240.Terminal73ThirteenSelectedClosedActual
import P196.W20ScalarT240.Terminal73FifteenFourthPortsActual
import P196.W20ScalarT240.Terminal73SixteenFourthPortsActual

namespace W20ScalarT240.Terminal69OneSixSevenFifth
open ExceptionalPrefix ColumnNormalization Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem actual_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (t : Nat) (ht : t<240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) [])=true := by
  simp only [capsB,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact List.all_eq_true.mp hc.2 t (List.mem_range.mpr ht)

private theorem take_value (q p : List Nat) (n i : Nat) (hi : i<n)
    (hp : q.take n=p) : q.getD i 0=p.getD i 0 := by
  have value : (q.take n).getD i 0=p.getD i 0 :=
    congrArg (fun s : List Nat => s.getD i 0) hp
  simpa only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte] using value

private theorem take_succ_getD (q : List Nat) (n : Nat) (hn : n<q.length) :
    q.take (n+1)=q.take n ++ [q.getD n 0] := by
  induction q generalizing n with
  | nil => simp at hn
  | cons z zs ih =>
    cases n with
    | zero => rfl
    | succ n =>
      exact congrArg (fun p : List Nat => z::p)
        (ih n (by simpa only [List.length_cons,Nat.succ_lt_succ_iff] using hn))

private theorem allowed_actual
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (q : List Nat) (hq : (rows.getD (base+73) []).take 4=q)
    (pair73 : (rows.getD (base+73) []).take 2=[11,12])
    (domain : (rows.getD (base+73) []).getD 2 0∈[11,12,13,15,16]) :
    Allowed q := by
  have hw:=caps_width_five width rows hc
  have p73:=edge_ports width (base+73) _ _
    (actual_edge width rows hc (base+73) (by omega))
  have third : (rows.getD (base+73) []).getD 2 0=q.getD 2 0 :=
    take_value _ _ 4 2 (by decide) hq
  have fourth : (rows.getD (base+73) []).getD 3 0=q.getD 3 0 :=
    take_value _ _ 4 3 (by decide) hq
  have shape : ∀ r : Nat, q.getD 2 0=r →
      (rows.getD (base+73) []).take 3=[11,12,r] := by
    intro r hr
    have value : (rows.getD (base+73) []).getD 2 0=r := third.trans hr
    calc
      _ = (rows.getD (base+73) []).take 2 ++
          [(rows.getD (base+73) []).getD 2 0] :=
        take_succ_getD _ 2 (by rw [p73.1]; omega)
      _ = [11,12] ++ [r] := by rw [pair73,value]
      _ = [11,12,r] := rfl
  have pair : q.take 2=[11,12] := by
    have cropped:=congrArg (List.take 2) hq
    have crop : (rows.getD (base+73) []).take 2=q.take 2 := by
      simpa only [List.take_take,Nat.min_eq_left (by decide : 2≤4)] using cropped
    exact crop.symm.trans pair73
  refine ⟨pair,?_,?_,?_,?_⟩
  · simpa only [third] using domain
  · intro h13
    by_cases low : q.getD 3 0≤5
    · exact Or.inl low
    by_cases high : 15≤q.getD 3 0
    · exact Or.inr high
    have lower : 6≤(rows.getD (base+73) []).getD 3 0 := by rw [fourth]; omega
    have upper : (rows.getD (base+73) []).getD 3 0≤14 := by rw [fourth]; omega
    exact False.elim
      (Terminal73ThirteenSelectedClosed.caps_phase73_thirteen_interval_excluded
        width rows hc base hb (shape 13 h13) lower upper)
  · intro h15
    have ports:=Terminal73FifteenFourthPorts.caps_phase73_fifteen_fourth_ports
      width rows hc base hb (shape 15 h15)
    rcases ports with ports | ports
    · exact Or.inl (fourth.symm.trans ports.1)
    · exact Or.inr (fourth.symm.trans ports.1)
  · intro h16
    have ports:=Terminal73SixteenFourthPorts.caps_phase73_sixteen_fourth_ports
      width rows hc base hb (shape 16 h16)
    exact fourth.symm.trans ports.1

structure ActualProfile (width : Nat) (rows : List (List Nat)) (base k : Nat)
    (w : Fin 19) (a b c d : Fin 2) : Prop where
  prior : Terminal69OneFourthRefined.ActualProfile rows base
  width_five : 5≤width
  kval : k=(rows.getD (base+69) []).getD 3 0
  wval : w.val=(rows.getD (base+69) []).getD 4 0
  acut : a.val=highCarryAt (rows.getD (base+69) []) (scalarCarry (base+69)) 5
  bcut : b.val=highCarryAt (rows.getD (base+70) []) (scalarCarry (base+70)) 5
  ccut : c.val=highCarryAt (rows.getD (base+71) []) (scalarCarry (base+71)) 5
  dcut : d.val=highCarryAt (rows.getD (base+72) []) (scalarCarry (base+72)) 5
  q69 : (rows.getD (base+69) []).take 5=[12,10,1,k,w.val]
  q70 : (rows.getD (base+70) []).take 5=row70 k w a
  q71 : (rows.getD (base+71) []).take 5=row71 k w a b
  q72 : (rows.getD (base+72) []).take 5=row72 k w a b c
  q73 : (rows.getD (base+73) []).take 4=row73 k w a b c d
  cut71_three : highCarryAt (rows.getD (base+71) []) (scalarCarry (base+71)) 3=0
  gate71 : ((row71 k w a b).getD 3 0+
    ((row71 k w a b).getD 4 0+c.val)/10)/10=0
  allowed : Allowed (row73 k w a b c d)

theorem caps_phase69_one_fifth_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k : Nat)
    (entry : (rows.getD (base+69) []).take 4=[12,10,1,k]) :
    ∃ w : Fin 19, ∃ a b c d : Fin 2,
      ActualProfile width rows base k w a b c d := by
  have hw:=caps_width_five width rows hc
  have entry3 : (rows.getD (base+69) []).take 3=[12,10,1] := by
    have h:=congrArg (List.take 3) entry
    simpa only [List.take_take,Nat.min_eq_left (by decide : 3≤4)] using h
  have prior:=Terminal69OneFourthRefined.caps_phase69_one_fourth_refined_profile
    width rows hc base hb entry3
  obtain ⟨oldw,olda,oldb,oldc,oldd,old⟩:=prior.prior
  obtain ⟨u,z,A,B,C,D,earlier⟩:=old.prior
  have zvalue : z.val=1 :=
    earlier.zval.trans (take_value _ _ 3 2 (by decide) entry3)
  have formula:=earlier.selected.1
  have ports_zero : u.val=0 ∧ A.val=0 ∧ C.val=0 := by omega
  have cut71 : highCarryAt (rows.getD (base+71) []) (scalarCarry (base+71)) 3=0 :=
    earlier.ccut.symm.trans ports_zero.2.2
  have p69:=edge_ports width (base+69) _ _
    (actual_edge width rows hc (base+69) (by omega))
  let raw := (rows.getD (base+69) []).getD 4 0
  have raw69 : (rows.getD (base+69) []).take 5=[12,10,1,k,raw] := by
    calc
      _ = (rows.getD (base+69) []).take 4 ++ [raw] :=
        take_succ_getD _ 4 (by rw [p69.1]; omega)
      _ = [12,10,1,k,raw] := congrArg (fun q : List Nat => q ++ [raw]) entry
  have bound : raw≤18 :=
    p69.2.2.1 raw (List.mem_of_mem_take (by rw [raw69]; simp))
  let w : Fin 19 := ⟨raw,Nat.lt_succ_of_le bound⟩
  have q69 : (rows.getD (base+69) []).take 5=[12,10,1,k,w.val] := raw69
  obtain ⟨a,acut,out69⟩:=Terminal73ThirdLower.late_forward
    width rows hc base hb 69 (by decide) (by decide) 5 (by decide) hw 5 (by decide)
  have q70 : (rows.getD (base+70) []).take 5=row70 k w a := by
    simpa only [q69,row70] using out69
  obtain ⟨b,bcut,out70⟩:=Terminal73ThirdLower.late_forward
    width rows hc base hb 70 (by decide) (by decide) 5 (by decide) hw 5 (by decide)
  have q71 : (rows.getD (base+71) []).take 5=row71 k w a b := by
    simpa only [q70,row71] using out70
  obtain ⟨c,ccut,out71⟩:=Terminal73ThirdLower.late_forward
    width rows hc base hb 71 (by decide) (by decide) 5 (by decide) hw 5 (by decide)
  have q72 : (rows.getD (base+72) []).take 5=row72 k w a b c := by
    simpa only [q71,row72] using out71
  obtain ⟨d,dcut,out72⟩:=Terminal73ThirdLower.late_forward
    width rows hc base hb 72 (by decide) (by decide) 5 (by decide) hw 4 (by decide)
  have q73 : (rows.getD (base+73) []).take 4=row73 k w a b c d := by
    simpa only [q72,row73] using out72
  have p71:=edge_ports width (base+71) _ _
    (actual_edge width rows hc (base+71) (by omega))
  have rec4:=highCarryAt_eq (rows.getD (base+71) []) (scalarCarry (base+71)) 4
    (by rw [p71.1]; omega)
  rw [take_value _ _ 5 4 (by decide) q71,←ccut] at rec4
  have rec3:=highCarryAt_eq (rows.getD (base+71) []) (scalarCarry (base+71)) 3
    (by rw [p71.1]; omega)
  rw [cut71,take_value _ _ 5 3 (by decide) q71,rec4] at rec3
  have gate71 : ((row71 k w a b).getD 3 0+
      ((row71 k w a b).getD 4 0+c.val)/10)/10=0 := rec3.symm
  have allowed:=allowed_actual width rows hc base hb (row73 k w a b c d)
    q73 earlier.actual73 prior.third73
  exact ⟨w,a,b,c,d,{
    prior:=prior,width_five:=hw,
    kval:=(take_value _ _ 4 3 (by decide) entry).symm,wval:=rfl,
    acut:=acut,bcut:=bcut,ccut:=ccut,dcut:=dcut,
    q69:=q69,q70:=q70,q71:=q71,q72:=q72,q73:=q73,
    cut71_three:=cut71,gate71:=gate71,allowed:=allowed }⟩

theorem caps_phase69_one_six_small_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (w : Nat)
    (entry : (rows.getD (base+69) []).take 5=[12,10,1,6,w])
    (lower : 9≤w) (upper : w≤15) :
    ∃ z : Fin 19, ∃ a b c d : Fin 2,
      ActualProfile width rows base 6 z a b c d ∧
      SixCover z.val a.val b.val c.val d.val
        (row70 6 z a) (row71 6 z a b)
        (row72 6 z a b c) (row73 6 z a b c d) := by
  have entry4 : (rows.getD (base+69) []).take 4=[12,10,1,6] := by
    have h:=congrArg (List.take 4) entry
    simpa only [List.take_take,Nat.min_eq_left (by decide : 4≤5)] using h
  obtain ⟨z,a,b,c,d,p⟩:=caps_phase69_one_fifth_profile width rows hc base hb 6 entry4
  have value : z.val=w := p.wval.trans (take_value _ _ 5 4 (by decide) entry)
  have result:=six_certificate z a b c d (by omega) (by omega)
    ⟨p.gate71,p.allowed⟩
  exact ⟨z,a,b,c,d,p,result⟩

theorem caps_phase69_one_six_small_ports
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (w : Nat)
    (entry : (rows.getD (base+69) []).take 5=[12,10,1,6,w])
    (lower : 9≤w) (upper : w≤15) :
    (w=9 ∧ highCarryAt (rows.getD (base+69) []) (scalarCarry (base+69)) 5=0) ∨
    (w=9 ∧ highCarryAt (rows.getD (base+69) []) (scalarCarry (base+69)) 5=1 ∧
      highCarryAt (rows.getD (base+70) []) (scalarCarry (base+70)) 5=1 ∧
      highCarryAt (rows.getD (base+71) []) (scalarCarry (base+71)) 5=1) ∨
    (w=10 ∧ highCarryAt (rows.getD (base+69) []) (scalarCarry (base+69)) 5=0 ∧
      highCarryAt (rows.getD (base+71) []) (scalarCarry (base+71)) 5=1) ∨
    (w=14 ∧ highCarryAt (rows.getD (base+69) []) (scalarCarry (base+69)) 5=1 ∧
      highCarryAt (rows.getD (base+70) []) (scalarCarry (base+70)) 5=1 ∧
      highCarryAt (rows.getD (base+71) []) (scalarCarry (base+71)) 5=1) := by
  obtain ⟨z,a,b,c,d,p,h⟩:=
    caps_phase69_one_six_small_profile width rows hc base hb w entry lower upper
  have value : z.val=w := p.wval.trans (take_value _ _ 5 4 (by decide) entry)
  have ports:=six_ports z.val a.val b.val c.val d.val _ _ _ _ h
  simpa only [value,p.acut,p.bcut,p.ccut] using ports

theorem caps_phase69_one_seven_small_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (w : Nat)
    (entry : (rows.getD (base+69) []).take 5=[12,10,1,7,w])
    (lower : 6≤w) (upper : w≤12) : False := by
  have entry4 : (rows.getD (base+69) []).take 4=[12,10,1,7] := by
    have h:=congrArg (List.take 4) entry
    simpa only [List.take_take,Nat.min_eq_left (by decide : 4≤5)] using h
  obtain ⟨z,a,b,c,d,p⟩:=caps_phase69_one_fifth_profile width rows hc base hb 7 entry4
  have value : z.val=w := p.wval.trans (take_value _ _ 5 4 (by decide) entry)
  exact seven_excluded z a b c d (by omega) (by omega) ⟨p.gate71,p.allowed⟩

#print axioms caps_phase69_one_fifth_profile
#print axioms caps_phase69_one_six_small_profile
#print axioms caps_phase69_one_six_small_ports
#print axioms caps_phase69_one_seven_small_excluded
end W20ScalarT240.Terminal69OneSixSevenFifth
