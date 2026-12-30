import P196.W20ScalarT240.Terminal65ThirteenEightTenEightHighAlgebra
import P196.W20ScalarT240.Terminal65ThirteenEightTenFifthActual
import P196.W20ScalarT240.Terminal69OneFourthActual

namespace W20ScalarT240.Terminal65ThirteenEightTenEightHigh
open ExceptionalPrefix ColumnNormalization Terminal76Boundary ActualPrefixForward
open Terminal65ThirteenEightTenFifth
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem actual_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (t : Nat) (ht : t<240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) [])=true := by
  simp only [capsB,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact List.all_eq_true.mp hc.2 t (List.mem_range.mpr ht)

private theorem phase_lt (base s : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (hs : s≤69) : base+s<240 := by
  omega

private theorem take_value (q p : List Nat) (n i : Nat) (hi : i<n)
    (hp : q.take n=p) : q.getD i 0=p.getD i 0 := by
  have value : (q.take n).getD i 0=p.getD i 0 :=
    congrArg (fun s : List Nat => s.getD i 0) hp
  simpa only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte] using value

private theorem actual_cut
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (t : Nat) (ht : t<240) (n : Nat) (hw : n+1≤width)
    (p : List Nat) (hp : (rows.getD t []).take (n+1)=p)
    (a : Fin 2) (ha : a.val=highCarryAt (rows.getD t []) (scalarCarry t) (n+1)) :
    highCarryAt (rows.getD t []) (scalarCarry t) n=(p.getD n 0+a.val)/10 := by
  have ports := edge_ports width t _ _ (actual_edge width rows hc t ht)
  have hi : n<(rows.getD t []).length := by
    rw [ports.1]
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self n) hw
  calc
    highCarryAt (rows.getD t []) (scalarCarry t) n =
        ((rows.getD t []).getD n 0+
          highCarryAt (rows.getD t []) (scalarCarry t) (n+1))/10 :=
      highCarryAt_eq _ _ n hi
    _ = (p.getD n 0+a.val)/10 := by
      rw [take_value _ _ (n+1) n (Nat.lt_succ_self n) hp,←ha]

structure ActualProfile (rows : List (List Nat)) (base : Nat) : Prop where
  prior : ∃ w : Fin 19, ∃ a b c d : Fin 2,
    Terminal65ThirteenEightTenFifth.ActualProfile rows base w a b c d
  later69 : ∃ v : Fin 19, ∃ e f g h : Fin 2,
    Terminal69OneFourth.ActualProfile rows base v e f g h
  q65 : (rows.getD (base+65) []).take 5=[5,13,8,10,8]
  cut65_five : highCarryAt (rows.getD (base+65) []) (scalarCarry (base+65)) 5=1
  cut67_five : highCarryAt (rows.getD (base+67) []) (scalarCarry (base+67)) 5=0
  cut68_five : highCarryAt (rows.getD (base+68) []) (scalarCarry (base+68)) 5=1
  q69 : (rows.getD (base+69) []).take 4=[12,10,1,0]

theorem caps_phase65_thirteen_eight_ten_eight_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (rows.getD (base+65) []).take 5=[5,13,8,10,8]) :
    ActualProfile rows base := by
  have hw5 : 5≤width := caps_width_five width rows hc
  have entry4 : (rows.getD (base+65) []).take 4=[5,13,8,10] := by
    have cropped := congrArg (List.take 4) entry
    simpa only [List.take_take] using cropped
  obtain ⟨w,a,b,c,d,p⟩ :=
    Terminal65ThirteenEightTenFifth.caps_phase65_thirteen_eight_ten_fifth_profile
      width rows hc base hb entry4
  have eight : w.val=8 := p.wval.trans (take_value _ _ 5 4 (by decide) entry)
  have eqw : w=(8 : Fin 19) := Fin.ext eight
  obtain ⟨oldW,A,B,C,D,old⟩ := p.prior
  have entry69 : (rows.getD (base+69) []).take 3=[12,10,1] :=
    old.trace.q69.trans old.selected.2.2.2.2.2
  obtain ⟨v,e,f,g,h,later⟩ :=
    Terminal69OneFourth.caps_phase69_one_fourth_profile width rows hc base hb entry69
  have domain := Terminal69OneFourth.source_values _ _ later.selected
  have boundV : v.val≤7 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at domain
    omega
  have bound69 : (rows.getD (base+69) []).getD 3 0≤7 := by
    rw [←later.wval]
    exact boundV
  have value69 := take_value _ _ 4 3 (by decide) p.q69
  have futureW : (row69 w a b c d).getD 3 0≤7 := by
    rw [←value69]
    exact bound69
  have rec67 := actual_cut width rows hc (base+67)
    (phase_lt base 67 hb (by decide)) 4 hw5 _ p.q67 c p.ccut
  have thirdW : ((row67 w a b).getD 4 0+c.val)/10=0 :=
    rec67.symm.trans (old.trace.ccut.symm.trans old.selected.2.1)
  have rec68 := actual_cut width rows hc (base+68)
    (phase_lt base 68 hb (by decide)) 4 hw5 _ p.q68 d p.dcut
  have fourthW : ((row68 w a b c).getD 4 0+d.val)/10=1 :=
    rec68.symm.trans (old.trace.dcut.symm.trans old.selected.2.2.1)
  have third : ((row67 (8 : Fin 19) a b).getD 4 0+c.val)/10=0 := by
    simpa only [eqw] using thirdW
  have fourth : ((row68 (8 : Fin 19) a b c).getD 4 0+d.val)/10=1 := by
    simpa only [eqw] using fourthW
  have future : (row69 (8 : Fin 19) a b c d).getD 3 0≤7 := by
    simpa only [eqw] using futureW
  obtain ⟨aone,czero,done,final⟩ := eight_ports a b c d third fourth future
  have q69 : (rows.getD (base+69) []).take 4=[12,10,1,0] := by
    calc
      _=row69 (8 : Fin 19) a b c d := by simpa only [eqw] using p.q69
      _=[12,10,1,0] := final
  exact {
    prior := ⟨w,a,b,c,d,p⟩
    later69 := ⟨v,e,f,g,h,later⟩
    q65 := entry
    cut65_five := p.acut.symm.trans aone
    cut67_five := p.ccut.symm.trans czero
    cut68_five := p.dcut.symm.trans done
    q69 := q69 }

theorem caps_phase65_thirteen_eight_ten_eight_cut5_one
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (rows.getD (base+65) []).take 5=[5,13,8,10,8]) :
    highCarryAt (rows.getD (base+65) []) (scalarCarry (base+65)) 5=1 :=
  (caps_phase65_thirteen_eight_ten_eight_profile width rows hc base hb entry).cut65_five

theorem caps_phase65_thirteen_eight_ten_eight_ports
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (rows.getD (base+65) []).take 5=[5,13,8,10,8]) :
    highCarryAt (rows.getD (base+65) []) (scalarCarry (base+65)) 5=1 ∧
      highCarryAt (rows.getD (base+67) []) (scalarCarry (base+67)) 5=0 ∧
      highCarryAt (rows.getD (base+68) []) (scalarCarry (base+68)) 5=1 ∧
      (rows.getD (base+69) []).take 4=[12,10,1,0] := by
  have p := caps_phase65_thirteen_eight_ten_eight_profile width rows hc base hb entry
  exact ⟨p.cut65_five,p.cut67_five,p.cut68_five,p.q69⟩

#print axioms caps_phase65_thirteen_eight_ten_eight_profile
#print axioms caps_phase65_thirteen_eight_ten_eight_cut5_one
#print axioms caps_phase65_thirteen_eight_ten_eight_ports
end W20ScalarT240.Terminal65ThirteenEightTenEightHigh
