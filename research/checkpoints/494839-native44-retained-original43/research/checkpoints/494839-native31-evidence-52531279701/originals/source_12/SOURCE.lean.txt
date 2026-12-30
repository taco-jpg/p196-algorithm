import P196.W20ScalarT240.Terminal13SevenTenFutureAlgebra
import P196.W20ScalarT240.Terminal13LowFifthActual
import P196.W20ScalarT240.Terminal13SevenSixthResidual
import P196.W20ScalarT240.Terminal20TenFourExcluded
import P196.W20ScalarT240.Terminal21ThirteenNineExcluded

namespace W20ScalarT240.Terminal13SevenTenFuture
open ExceptionalPrefix Terminal76Boundary ActualPrefixForward ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem phase_lt (base t : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (ht : t≤25) : base+t<240 := by omega

private theorem actual_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (t : Nat) (ht : t<240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) [])=true := by
  simp only [capsB,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact List.all_eq_true.mp hc.2 t (List.mem_range.mpr ht)

private theorem take_getD (q : List Nat) (n i : Nat) (hi : i<n) :
    (q.take n).getD i 0=q.getD i 0 := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte]

private theorem take_value (q p : List Nat) (n i : Nat) (hi : i<n)
    (hp : q.take n=p) : q.getD i 0=p.getD i 0 := by
  have value : (q.take n).getD i 0=p.getD i 0 :=
    congrArg (fun s : List Nat => s.getD i 0) hp
  simpa only [take_getD q n i hi] using value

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

def ActualFifthRows (rows : List (List Nat)) (base : Nat) : Prop :=
  Terminal13LowFifth.Profile
    (highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4)
    ((rows.getD (base+13) []).getD 4 0)
    (highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 5)
    (highCarryAt (rows.getD (base+14) []) (scalarCarry (base+14)) 5)
    (highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 5)
    (highCarryAt (rows.getD (base+16) []) (scalarCarry (base+16)) 5)
    (highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 4)
    ((rows.getD (base+14) []).take 5) ((rows.getD (base+15) []).take 5)
    ((rows.getD (base+16) []).take 5) ((rows.getD (base+17) []).take 4)

structure EarlyActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (a b c d : Fin 2) : Prop where
  width_seven : 7≤width
  prior13 : ActualFifthRows rows base
  acut : a.val=highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6
  bcut : b.val=highCarryAt (rows.getD (base+14) []) (scalarCarry (base+14)) 6
  ccut : c.val=highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 6
  dcut : d.val=highCarryAt (rows.getD (base+16) []) (scalarCarry (base+16)) 6
  q13 : (rows.getD (base+13) []).take 6=[8,6,6,8,7,10]
  q14 : (rows.getD (base+14) []).take 6=[17,12,12,16,15,a.val]
  q15 : (rows.getD (base+15) []).take 6=[8,11,6,10,13,6+a.val]
  q16 : (rows.getD (base+16) []).take 6=[17,2,14,1,7,13+2*a.val+c.val]
  q17 : (rows.getD (base+17) []).take 5=[10,7,6,8,11+2*a.val+c.val]

structure LateActualProfile (rows : List (List Nat)) (base : Nat)
    (a c e f g h z : Fin 2) : Prop where
  ecut : e.val=highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 5
  fcut : f.val=highCarryAt (rows.getD (base+18) []) (scalarCarry (base+18)) 5
  gcut : g.val=highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 5
  hcut : h.val=highCarryAt (rows.getD (base+20) []) (scalarCarry (base+20)) 5
  zcut : z.val=highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 4
  q18 : (rows.getD (base+18) []).take 5=row18 a c e
  q19 : (rows.getD (base+19) []).take 5=row19 a c e f
  q20 : (rows.getD (base+20) []).take 5=row20 a c e f g
  q21 : (rows.getD (base+21) []).take 4=row21 a c e f g h
  triple21 : (rows.getD (base+21) []).take 3=[9,5,13]
  cut21 : highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 3=0
  prior21 : Terminal21ThirteenLowFourth.ActualProfile rows base
  reduced21 : Terminal21ThirteenLowFourth.ActualReducedRows rows base
  selected : Ports a.val c.val e.val g.val
    ((rows.getD (base+21) []).getD 3 0) z.val

structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (a b c d e f g h z : Fin 2) : Prop where
  early : EarlyActualProfile width rows base a b c d
  late : LateActualProfile rows base a c e f g h z

theorem caps_low11_phase13_seven_ten_early_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=10) :
    ∃ a b c d : Fin 2, EarlyActualProfile width rows base a b c d := by
  have hw : 7≤width :=
    Terminal13SevenSixthResidual.caps_low11_phase13_seven_width_seven
      width rows hc base hb k11 hentry hfifth
  obtain ⟨k,v,A,B,C,D,E,kcut,vval,Acut,Bcut,Ccut,Dcut,Ecut,q13five0,old13⟩ :=
    Terminal13LowFifth.caps_phase13_low_fifth_profile
      width rows hc base hb (Nat.le_trans (by decide) hw) k11 hentry
  have old13actual : ActualFifthRows rows base := by
    simpa only [ActualFifthRows,kcut,vval,Acut,Bcut,Ccut,Dcut,Ecut] using old13
  have q13five : (rows.getD (base+13) []).take 5=[8,6,6,8,7] := by
    simpa only [vval,hfifth] using q13five0
  have ports13 := edge_ports width (base+13) _ _
    (actual_edge width rows hc (base+13) (phase_lt base 13 hb (by decide)))
  have q13 : (rows.getD (base+13) []).take 6=[8,6,6,8,7,10] := by
    rw [take_succ_getD _ 5 (by rw [ports13.1]; omega),q13five,hsixth]
    rfl
  obtain ⟨a,aa,edge13⟩ := caps_forward_prefix width rows hc base hb
    13 (by decide) 6 (by decide) (Nat.le_trans (by decide) hw) 6 (by decide)
  have acut : a.val=highCarryAt (rows.getD (base+13) [])
      (scalarCarry (base+13)) 6 := aa
  have q14 : (rows.getD (base+14) []).take 6=row14 a := by
    change (rows.getD (base+14) []).take 6=
      (step 13 ((rows.getD (base+13) []).take 6) a.val).take 6 at edge13
    simpa only [q13,row14] using edge13
  obtain ⟨b,ba,edge14⟩ := caps_forward_prefix width rows hc base hb
    14 (by decide) 6 (by decide) (Nat.le_trans (by decide) hw) 6 (by decide)
  have bcut : b.val=highCarryAt (rows.getD (base+14) [])
      (scalarCarry (base+14)) 6 := ba
  have q15 : (rows.getD (base+15) []).take 6=row15 a b := by
    change (rows.getD (base+15) []).take 6=
      (step 14 ((rows.getD (base+14) []).take 6) b.val).take 6 at edge14
    simpa only [q14,row15] using edge14
  obtain ⟨c,ca,edge15⟩ := caps_forward_prefix width rows hc base hb
    15 (by decide) 6 (by decide) (Nat.le_trans (by decide) hw) 6 (by decide)
  have ccut : c.val=highCarryAt (rows.getD (base+15) [])
      (scalarCarry (base+15)) 6 := ca
  have q16 : (rows.getD (base+16) []).take 6=row16 a b c := by
    change (rows.getD (base+16) []).take 6=
      (step 15 ((rows.getD (base+15) []).take 6) c.val).take 6 at edge15
    simpa only [q15,row16] using edge15
  obtain ⟨d,da,edge16⟩ := caps_forward_prefix width rows hc base hb
    16 (by decide) 6 (by decide) (Nat.le_trans (by decide) hw) 5 (by decide)
  have dcut : d.val=highCarryAt (rows.getD (base+16) [])
      (scalarCarry (base+16)) 6 := da
  have q17 : (rows.getD (base+17) []).take 5=row17 a b c d := by
    change (rows.getD (base+17) []).take 5=
      (step 16 ((rows.getD (base+16) []).take 6) d.val).take 5 at edge16
    simpa only [q16,row17] using edge16
  have early := early_trace a b c d
  have q14' := q14.trans early.1
  have q15' := q15.trans early.2.1
  have q16' := q16.trans early.2.2.1
  have q17' := q17.trans early.2.2.2
  exact ⟨a,b,c,d,hw,old13actual,acut,bcut,ccut,dcut,q13,q14',q15',q16',q17'⟩

theorem caps_phase17_eleven_fourteen_late_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 7≤width)
    (a c : Fin 2)
    (q17 : (rows.getD (base+17) []).take 5=[10,7,6,8,11+2*a.val+c.val]) :
    ∃ e f g h z : Fin 2, LateActualProfile rows base a c e f g h z := by
  obtain ⟨e,ea,edge17⟩ := caps_forward_prefix width rows hc base hb
    17 (by decide) 5 (by decide) (Nat.le_trans (by decide) hw) 5 (by decide)
  have ecut : e.val=highCarryAt (rows.getD (base+17) [])
      (scalarCarry (base+17)) 5 := ea
  have q18 : (rows.getD (base+18) []).take 5=row18 a c e := by
    change (rows.getD (base+18) []).take 5=
      (step 17 ((rows.getD (base+17) []).take 5) e.val).take 5 at edge17
    simpa only [q17,row18] using edge17
  obtain ⟨f,fa,edge18⟩ := caps_forward_prefix width rows hc base hb
    18 (by decide) 5 (by decide) (Nat.le_trans (by decide) hw) 5 (by decide)
  have fcut : f.val=highCarryAt (rows.getD (base+18) [])
      (scalarCarry (base+18)) 5 := fa
  have q19 : (rows.getD (base+19) []).take 5=row19 a c e f := by
    change (rows.getD (base+19) []).take 5=
      (step 18 ((rows.getD (base+18) []).take 5) f.val).take 5 at edge18
    simpa only [q18,row19] using edge18
  obtain ⟨g,ga,edge19⟩ := caps_forward_prefix width rows hc base hb
    19 (by decide) 5 (by decide) (Nat.le_trans (by decide) hw) 5 (by decide)
  have gcut : g.val=highCarryAt (rows.getD (base+19) [])
      (scalarCarry (base+19)) 5 := ga
  have q20 : (rows.getD (base+20) []).take 5=row20 a c e f g := by
    change (rows.getD (base+20) []).take 5=
      (step 19 ((rows.getD (base+19) []).take 5) g.val).take 5 at edge19
    simpa only [q19,row20] using edge19
  obtain ⟨h,ha,edge20⟩ := caps_forward_prefix width rows hc base hb
    20 (by decide) 5 (by decide) (Nat.le_trans (by decide) hw) 4 (by decide)
  have hcut : h.val=highCarryAt (rows.getD (base+20) [])
      (scalarCarry (base+20)) 5 := ha
  have q21 : (rows.getD (base+21) []).take 4=row21 a c e f g h := by
    change (rows.getD (base+21) []).take 4=
      (step 20 ((rows.getD (base+20) []).take 5) h.val).take 4 at edge20
    simpa only [q20,row21] using edge20
  have global21 := Terminal21TripleFuture.caps_phase21_triple_profile width rows hc base hb
  have triple21 : (rows.getD (base+21) []).take 3=[9,5,13] := by
    rcases late_triples a c e f g h with twelve | thirteen
    · have cropped := (congrArg (List.take 3) q21).trans twelve
      have q21twelve : (rows.getD (base+21) []).take 3=[9,5,12] := by
        simpa only [List.take_take] using cropped
      have value12 : (rows.getD (base+21) []).getD 2 0=12 :=
        take_value _ _ 3 2 (by decide) q21twelve
      have entry21 := global21.2.1
      change Terminal21TripleFuture.Entry
        ((rows.getD (base+21) []).getD 2 0)
        (highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 3) at entry21
      rw [value12] at entry21
      rcases entry21 with p | p | p | p | p | p <;> omega
    · have cropped := (congrArg (List.take 3) q21).trans thirteen
      simpa only [List.take_take] using cropped
  have ports21 := edge_ports width (base+21) _ _
    (actual_edge width rows hc (base+21) (phase_lt base 21 hb (by decide)))
  have not_one : highCarryAt (rows.getD (base+21) [])
      (scalarCarry (base+21)) 3≠1 :=
    fun one => Terminal21ThirteenHigh.caps_phase21_thirteen_high_excluded
      width rows hc base hb (Nat.le_trans (by decide) hw) triple21 one
  have bound21 := ports21.2.2.2.2.1 3
  have cut21 : highCarryAt (rows.getD (base+21) [])
      (scalarCarry (base+21)) 3=0 := by omega
  let z : Fin 2 := ⟨highCarryAt (rows.getD (base+21) [])
    (scalarCarry (base+21)) 4,Nat.lt_succ_of_le (ports21.2.2.2.2.1 4)⟩
  have zcut : z.val=highCarryAt (rows.getD (base+21) [])
      (scalarCarry (base+21)) 4 := rfl
  have prior21 := Terminal21ThirteenLowFourth.caps_phase21_thirteen_low_fourth_profile
    width rows hc base hb (Nat.le_trans (by decide) hw) triple21 cut21
  have values25 := Terminal25TwoValues.caps_phase25_two_values width rows hc base hb
  have reduced21 : Terminal21ThirteenLowFourth.ActualReducedRows rows base :=
    Terminal21ThirteenLowFourth.profile_reduce _ _ _ _ _ _ _ _ _ prior21.1
      (by simpa only [take_getD _ 3 2 (by decide)] using values25)
  have cover := Terminal21ThirteenLowFourth.reduced_fourth_cover
    _ _ _ _ _ _ _ _ _ reduced21
  change Terminal21ThirteenLowFourth.ReducedFourthCover
    ((rows.getD (base+21) []).getD 3 0)
    (highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 4) at cover
  have value21 : (rows.getD (base+21) []).getD 3 0=(row21 a c e f g h).getD 3 0 :=
    take_value _ _ 4 3 (by decide) q21
  rw [value21,←zcut] at cover
  have pure_triple : (row21 a c e f g h).take 3=[9,5,13] := by
    rw [←q21,List.take_take]
    exact triple21
  have not_nine : row21 a c e f g h≠[9,5,13,9] := by
    intro nine
    exact Terminal21ThirteenNine.caps_phase21_95139_excluded
      width rows hc base hb (Nat.le_trans (by decide) hw) (q21.trans nine)
  have first : a.val=0 → c.val=0 → e.val=1 := by
    intro aa cc
    have eleven : (rows.getD (base+17) []).take 5=[10,7,6,8,11] := by
      simpa only [aa,cc,Nat.mul_zero,Nat.add_zero] using q17
    exact ecut.trans (Terminal17SixEightElevenFuture.caps_phase17_six_eight_eleven_cut5_one
      width rows hc base hb (Nat.le_trans (by decide) hw) eleven)
  have blocked : row20 a c e f g=[12,15,9,3,10] →
      row21 a c e f g h≠[9,5,13,4] := by
    intro twenty twenty_one
    exact Terminal20TenFourExcluded.caps_phase20_ten_phase21_four_excluded
      width rows hc base hb (Nat.le_trans (by decide) hw)
      (q20.trans twenty) (q21.trans twenty_one)
  have selected : Ports a.val c.val e.val g.val
      ((rows.getD (base+21) []).getD 3 0) z.val := by
    rw [value21]
    exact certificate a c e f g h z pure_triple cover not_nine first blocked
  exact ⟨e,f,g,h,z,ecut,fcut,gcut,hcut,zcut,q18,q19,q20,q21,
    triple21,cut21,prior21,reduced21,selected⟩

theorem caps_low11_phase13_seven_ten_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=10) :
    ∃ a b c d e f g h z : Fin 2, ActualProfile width rows base a b c d e f g h z := by
  obtain ⟨a,b,c,d,early⟩ := caps_low11_phase13_seven_ten_early_profile
    width rows hc base hb k11 hentry hfifth hsixth
  obtain ⟨e,f,g,h,z,late⟩ := caps_phase17_eleven_fourteen_late_profile
    width rows hc base hb early.width_seven a c early.q17
  exact ⟨a,b,c,d,e,f,g,h,z,early,late⟩

theorem caps_low11_phase13_seven_ten_ports
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=10) :
    Ports
      (highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6)
      (highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 6)
      (highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 5)
      (highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 5)
      ((rows.getD (base+21) []).getD 3 0)
      (highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 4) := by
  obtain ⟨a,b,c,d,e,f,g,h,z,p⟩ := caps_low11_phase13_seven_ten_profile
    width rows hc base hb k11 hentry hfifth hsixth
  simpa only [p.early.acut,p.early.ccut,p.late.ecut,p.late.gcut,p.late.zcut]
    using p.late.selected

theorem caps_low11_phase13_seven_ten_carry
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=10) :
    highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 5+
      highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 6=1 := by
  exact ports_carry _ _ _ _ _ _
    (caps_low11_phase13_seven_ten_ports width rows hc base hb k11 hentry hfifth hsixth)

#print axioms caps_low11_phase13_seven_ten_early_profile
#print axioms caps_phase17_eleven_fourteen_late_profile
#print axioms caps_low11_phase13_seven_ten_profile
#print axioms caps_low11_phase13_seven_ten_ports
#print axioms caps_low11_phase13_seven_ten_carry
end W20ScalarT240.Terminal13SevenTenFuture
