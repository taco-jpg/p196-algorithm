import P196.W20ScalarT240.Terminal25FifteenLow31Algebra
import P196.W20ScalarT240.Terminal17ReturnSevenFourteenActual
import P196.W20ScalarT240.Terminal33NineFourClosed

namespace W20ScalarT240.Terminal25FifteenLow31
open ColumnNormalization Terminal76Boundary ActualPrefixForward
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem phase_lt (base t : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (ht : t≤34) : base+t<240 := by omega

private theorem actual_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (t : Nat) (ht : t<240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) [])=true := by
  simp only [capsB,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact List.all_eq_true.mp hc.2 t (List.mem_range.mpr ht)

private theorem take_value (q p : List Nat) (n i : Nat) (hi : i<n)
    (hq : q.take n=p) : q.getD i 0=p.getD i 0 := by
  have value : (q.take n).getD i 0=p.getD i 0 :=
    congrArg (fun t : List Nat => t.getD i 0) hq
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

private theorem actual_gate
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (t i : Nat) (ht : t<240) (hi : i<width) (value next old : Nat)
    (hv : (rows.getD t []).getD i 0=value)
    (hn : highCarryAt (rows.getD t []) (scalarCarry t) (i+1)=next)
    (ho : highCarryAt (rows.getD t []) (scalarCarry t) i=old) :
    (value+next)/10=old := by
  have ports := edge_ports width t _ _ (actual_edge width rows hc t ht)
  have rec := highCarryAt_eq (rows.getD t []) (scalarCarry t) i
    (by rw [ports.1]; exact hi)
  rw [hv,hn,ho] at rec
  exact rec.symm

theorem caps_phase30_five_nine_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw7 : 7≤width)
    (i : Fin 2)
    (entry : (rows.getD (base+30) []).take 6=[15,4,5,9,18,5+4*i.val])
    (h30 : i.val=1 →
      highCarryAt (rows.getD (base+30) []) (scalarCarry (base+30)) 6=1)
    (h31 : highCarryAt (rows.getD (base+31) []) (scalarCarry (base+31)) 6=1)
    (nine : (rows.getD (base+33) []).getD 4 0=9) : False := by
  have ports30 := edge_ports width (base+30) _ _
    (actual_edge width rows hc (base+30) (phase_lt base 30 hb (by decide)))
  let x0 := (rows.getD (base+30) []).getD 6 0
  have raw30 : (rows.getD (base+30) []).take 7=[15,4,5,9,18,5+4*i.val,x0] := by
    rw [take_succ_getD _ 6
      (by rw [ports30.1]; exact Nat.lt_of_lt_of_le (by decide : 6<7) hw7),entry]
    rfl
  have xb : x0≤18 := ports30.2.2.1 x0
    (List.mem_of_mem_take (by rw [raw30]; simp))
  let x : Fin 19 := ⟨x0,Nat.lt_succ_of_le xb⟩
  have q30 : (rows.getD (base+30) []).take 7=[15,4,5,9,18,5+4*i.val,x.val] := raw30
  obtain ⟨a,aa,forward30⟩ := caps_forward_prefix width rows hc base hb
    30 (by decide) 7 (by decide) hw7 7 (by decide)
  have acut : a.val=highCarryAt (rows.getD (base+30) []) (scalarCarry (base+30)) 7 := aa
  have q31 : (rows.getD (base+31) []).take 7=row31 i x a := by
    change (rows.getD (base+31) []).take 7=
      (step 30 ((rows.getD (base+30) []).take 7) a.val).take 7 at forward30
    change (rows.getD (base+31) []).take 7=
      (step 30 [15,4,5,9,18,5+4*i.val,x.val] a.val).take 7
    simpa only [q30] using forward30
  obtain ⟨b,bb,forward31⟩ := caps_forward_prefix width rows hc base hb
    31 (by decide) 7 (by decide) hw7 7 (by decide)
  have bcut : b.val=highCarryAt (rows.getD (base+31) []) (scalarCarry (base+31)) 7 := bb
  have q32 : (rows.getD (base+32) []).take 7=row32 i x a b := by
    change (rows.getD (base+32) []).take 7=
      (step 31 ((rows.getD (base+31) []).take 7) b.val).take 7 at forward31
    change (rows.getD (base+32) []).take 7=(step 31 (row31 i x a) b.val).take 7
    simpa only [q31] using forward31
  obtain ⟨c,cc,forward32⟩ := caps_forward_prefix width rows hc base hb
    32 (by decide) 7 (by decide) hw7 6 (by decide)
  have ccut : c.val=highCarryAt (rows.getD (base+32) []) (scalarCarry (base+32)) 7 := cc
  have q33 : (rows.getD (base+33) []).take 6=row33 i x a b c := by
    change (rows.getD (base+33) []).take 6=
      (step 32 ((rows.getD (base+32) []).take 7) c.val).take 6 at forward32
    change (rows.getD (base+33) []).take 6=(step 32 (row32 i x a b) c.val).take 6
    simpa only [q32] using forward32
  have gate30 : i.val=1 → (x.val+a.val)/10=1 := by
    intro one
    exact actual_gate width rows hc (base+30) 6
      (phase_lt base 30 hb (by decide))
      (Nat.lt_of_lt_of_le (by decide : 6<7) hw7)
      x.val a.val 1 rfl acut.symm (h30 one)
  have value31 := take_value _ _ 7 6 (by decide) q31
  have gate31 := actual_gate width rows hc (base+31) 6
    (phase_lt base 31 hb (by decide))
    (Nat.lt_of_lt_of_le (by decide : 6<7) hw7)
    ((row31 i x a).getD 6 0) b.val 1 value31 bcut.symm h31
  have pure_nine : (row33 i x a b c).getD 4 0=9 :=
    (take_value _ _ 6 4 (by decide) q33).symm.trans nine
  have small := certificate i x a b c gate30 gate31 pure_nine
  let z : Fin 4 := ⟨(row33 i x a b c).getD 5 0,Nat.lt_succ_of_le small.2⟩
  have small_entry : (rows.getD (base+33) []).take 6=[10,1,2,11,9,z.val] :=
    q33.trans small.1
  exact Terminal17ReturnSevenFourteen.caps_phase33_small_sixth_excluded
    width rows hc base hb (Nat.le_trans (by decide : 6≤7) hw7) z small_entry

structure OriginalProfile (rows : List (List Nat)) (base : Nat) (k11 : Fin 2) : Prop where
  prior : Terminal17ReturnSevenLow19.OriginalProfile rows base k11
  transport : ∃ b d f h j : Fin 2,
    Terminal25TwoSevenHighProfile.RefinedTransport rows base 1 1 b 1 d 0 f 0 h j
  cut25 : highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 7=1
  cut27 : highCarryAt (rows.getD (base+27) []) (scalarCarry (base+27)) 7=1
  cut29 : highCarryAt (rows.getD (base+29) []) (scalarCarry (base+29)) 6=0
  cut31 : highCarryAt (rows.getD (base+31) []) (scalarCarry (base+31)) 6=0
  q25 : (rows.getD (base+25) []).take 7=[8,12,10,1,1,7,15]
  q29 : (rows.getD (base+29) []).take 6=[17,11,12,9,8,15]
  q30 : (rows.getD (base+30) []).take 6=[15,4,5,9,18,10]
  q31 : (rows.getD (base+31) []).take 6=[8,10,9,15,8,10]
  q32 : (rows.getD (base+32) []).take 6=[18,1,0,11,18,0]
  q33 : (rows.getD (base+33) []).take 5=[10,1,2,11,9]

theorem caps_original_seven_low31_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=11)
    (hcut : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=1)
    (heighth : (rows.getD (base+13) []).getD 7 0=12)
    (hninth : (rows.getD (base+13) []).getD 8 0=6)
    (hsix25 : (rows.getD (base+25) []).getD 5 0=7) :
    11≤width ∧ OriginalProfile rows base k11 := by
  obtain ⟨hw,prior⟩ := Terminal17ReturnSevenLow19.caps_original_seven_low19_profile
    width rows hc base hb k11 hentry hfifth hsixth hcut heighth hninth hsix25
  have hw7 : 7≤width := Nat.le_trans (by decide : 7≤11) hw
  obtain ⟨y,a,b,c,d,e,f,g,h,j,p⟩ := prior.high.transport
  have chosen : y.val=1 ∧ a.val=1 ∧ c.val=1 ∧ e.val=0 ∧ g.val=0 := by
    rcases p.selected with arm | arm | arm | arm | arm
    · have fourteen : (rows.getD (base+25) []).getD 6 0=14 := by
        simpa only [arm.1] using p.prior.yval
      exact False.elim (Terminal33NineFourClosed.caps_original_seven_fourteen_excluded
        width rows hc base hb k11 hentry hfifth hsixth hcut heighth hninth hsix25 fourteen)
    · have fourteen : (rows.getD (base+25) []).getD 6 0=14 := by
        simpa only [arm.1] using p.prior.yval
      exact False.elim (Terminal33NineFourClosed.caps_original_seven_fourteen_excluded
        width rows hc base hb k11 hentry hfifth hsixth hcut heighth hninth hsix25 fourteen)
    · have yy : y=1 := Fin.ext arm.1
      have aa : a=1 := Fin.ext arm.2.1
      have cc : c=0 := Fin.ext arm.2.2.1
      have ee : e=1 := Fin.ext arm.2.2.2.1
      have q30 : (rows.getD (base+30) []).take 6=[15,4,5,9,18,9] := by
        have raw := p.prior.q30
        rw [yy,aa,cc,ee] at raw
        exact raw.trans (source_high_nine b d)
      have high30 := p.prior.fcut.symm.trans arm.2.2.2.2.1
      have high31 := p.prior.gcut.symm.trans arm.2.2.2.2.2
      exact False.elim (caps_phase30_five_nine_excluded width rows hc base hb hw7
        1 q30 (fun _ => high30) high31 prior.high.ninth33)
    · exact arm
    · have yy : y=1 := Fin.ext arm.1
      have aa : a=0 := Fin.ext arm.2.1
      have cc : c=0 := Fin.ext arm.2.2.1
      have ee : e=1 := Fin.ext arm.2.2.2.1
      have q30 : (rows.getD (base+30) []).take 6=[15,4,5,9,18,5] := by
        have raw := p.prior.q30
        rw [yy,aa,cc,ee] at raw
        exact raw.trans (source_high_five b d)
      have high31 := p.prior.gcut.symm.trans arm.2.2.2.2
      exact False.elim (caps_phase30_five_nine_excluded width rows hc base hb hw7
        0 q30 (fun impossible => False.elim (Nat.zero_ne_one impossible))
        high31 prior.high.ninth33)
  have yy : y=1 := Fin.ext chosen.1
  have aa : a=1 := Fin.ext chosen.2.1
  have cc : c=1 := Fin.ext chosen.2.2.1
  have ee : e=0 := Fin.ext chosen.2.2.2.1
  have gg : g=0 := Fin.ext chosen.2.2.2.2
  have retained :
      Terminal25TwoSevenHighProfile.RefinedTransport rows base 1 1 b 1 d 0 f 0 h j := by
    simpa only [yy,aa,cc,ee,gg] using p
  have fixed := source_low_rows b d f h
  exact ⟨hw,{
    prior := prior
    transport := ⟨b,d,f,h,j,retained⟩
    cut25 := retained.prior.acut.symm
    cut27 := retained.prior.ccut.symm
    cut29 := retained.prior.ecut.symm
    cut31 := retained.prior.gcut.symm
    q25 := retained.prior.q25
    q29 := retained.prior.q29.trans fixed.1
    q30 := retained.prior.q30.trans fixed.2.1
    q31 := retained.prior.q31.trans fixed.2.2.1
    q32 := retained.prior.q32.trans fixed.2.2.2.1
    q33 := retained.prior.q33.trans fixed.2.2.2.2 }⟩

theorem caps_original_seven_low31_ports
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=11)
    (hcut : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=1)
    (heighth : (rows.getD (base+13) []).getD 7 0=12)
    (hninth : (rows.getD (base+13) []).getD 8 0=6)
    (hsix25 : (rows.getD (base+25) []).getD 5 0=7) :
    11≤width ∧ OriginalProfile rows base k11 ∧
    (rows.getD (base+25) []).getD 6 0=15 ∧
    highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 7=1 ∧
    highCarryAt (rows.getD (base+27) []) (scalarCarry (base+27)) 7=1 ∧
    highCarryAt (rows.getD (base+29) []) (scalarCarry (base+29)) 6=0 ∧
    highCarryAt (rows.getD (base+31) []) (scalarCarry (base+31)) 6=0 := by
  obtain ⟨hw,p⟩ := caps_original_seven_low31_profile
    width rows hc base hb k11 hentry hfifth hsixth hcut heighth hninth hsix25
  have value : (rows.getD (base+25) []).getD 6 0=15 :=
    take_value _ _ 7 6 (by decide) p.q25
  exact ⟨hw,p,value,p.cut25,p.cut27,p.cut29,p.cut31⟩

#print axioms caps_phase30_five_nine_excluded
#print axioms caps_original_seven_low31_profile
#print axioms caps_original_seven_low31_ports
end W20ScalarT240.Terminal25FifteenLow31
