import P196.W20ScalarT240.Terminal25TwoFiveLowExcludedAlgebra
import P196.W20ScalarT240.Terminal25TwoSevenLowExcludedActual
import P196.W20ScalarT240.Terminal33OneTenFutureActual

namespace W20ScalarT240.Terminal25TwoFiveLowExcluded
open ColumnNormalization Terminal76Boundary ActualPrefixForward
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem phase_lt (base t : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (ht : t≤33) : base+t<240 := by omega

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

private theorem rebase_five (v : Nat) (lower : 10≤v) (upper : v≤14) :
    v-10<5 ∧ v=10+(v-10) := by omega

private theorem no_zero_quotient (v r : Nat) (hv : 10≤v) (eqn : (v+r)/10=0) :
    False := by omega

private theorem five_from_zero (v z : Nat) (value : v=5+z) (zero : z=0) :
    v=5 := by omega

private theorem zero_from_five (v z : Nat) (value : v=5+z) (five : v=5) :
    z=0 := by omega

private theorem seventeen_large (g : Nat) : 10≤17+g := by omega

structure CarryProfile (rows : List (List Nat)) (base : Nat)
    (y : Fin 5) (a b c d e f : Fin 2) : Prop where
  yval : (rows.getD (base+25) []).getD 6 0=10+y.val
  acut : a.val=highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 7
  bcut : b.val=highCarryAt (rows.getD (base+26) []) (scalarCarry (base+26)) 7
  ccut : c.val=highCarryAt (rows.getD (base+27) []) (scalarCarry (base+27)) 7
  dcut : d.val=highCarryAt (rows.getD (base+28) []) (scalarCarry (base+28)) 7
  ecut : e.val=highCarryAt (rows.getD (base+29) []) (scalarCarry (base+29)) 6
  fcut : f.val=highCarryAt (rows.getD (base+30) []) (scalarCarry (base+30)) 6
  q25 : (rows.getD (base+25) []).take 7=[8,12,10,1,1,5,10+y.val]
  q26 : (rows.getD (base+26) []).take 7=row26 y a
  q27 : (rows.getD (base+27) []).take 7=row27 y a b
  q28 : (rows.getD (base+28) []).take 7=row28 y a b c
  q29 : (rows.getD (base+29) []).take 6=row29 y a b c d
  q30 : (rows.getD (base+30) []).take 6=row30 y a b c d e
  selected : Selection y.val a.val c.val e.val f.val (row30 y a b c d e)

theorem caps_phase25_two_five_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw7 : 7≤width)
    (hentry : (rows.getD (base+25) []).take 6=[8,12,10,1,1,5])
    (lower : 10≤(rows.getD (base+25) []).getD 6 0)
    (upper : (rows.getD (base+25) []).getD 6 0≤14)
    (low27 : highCarryAt (rows.getD (base+27) []) (scalarCarry (base+27)) 6=0)
    (low29 : highCarryAt (rows.getD (base+29) []) (scalarCarry (base+29)) 5=0)
    (low30 : highCarryAt (rows.getD (base+30) []) (scalarCarry (base+30)) 5=0) :
    ∃ y : Fin 5, ∃ a b c d e f : Fin 2, CarryProfile rows base y a b c d e f := by
  have ports25 := edge_ports width (base+25) _ _
    (actual_edge width rows hc (base+25) (phase_lt base 25 hb (by decide)))
  have hw6 : 6≤width := Nat.le_trans (by decide : 6≤7) hw7
  let v := (rows.getD (base+25) []).getD 6 0
  have rebased := rebase_five v lower upper
  let y : Fin 5 := ⟨v-10,rebased.1⟩
  have yval : (rows.getD (base+25) []).getD 6 0=10+y.val := rebased.2
  have q25 : (rows.getD (base+25) []).take 7=[8,12,10,1,1,5,10+y.val] := by
    rw [take_succ_getD _ 6
      (by rw [ports25.1]; exact Nat.lt_of_lt_of_le (by decide : 6<7) hw7),hentry,yval]
    rfl
  obtain ⟨a,aa,forward25⟩ := caps_forward_prefix width rows hc base hb
    25 (by decide) 7 (by decide) hw7 7 (by decide)
  have acut : a.val=highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 7 := aa
  have q26 : (rows.getD (base+26) []).take 7=row26 y a := by
    change (rows.getD (base+26) []).take 7=
      (step 25 ((rows.getD (base+25) []).take 7) a.val).take 7 at forward25
    simpa only [q25,row26] using forward25
  obtain ⟨b,bb,forward26⟩ := caps_forward_prefix width rows hc base hb
    26 (by decide) 7 (by decide) hw7 7 (by decide)
  have bcut : b.val=highCarryAt (rows.getD (base+26) []) (scalarCarry (base+26)) 7 := bb
  have q27 : (rows.getD (base+27) []).take 7=row27 y a b := by
    change (rows.getD (base+27) []).take 7=
      (step 26 ((rows.getD (base+26) []).take 7) b.val).take 7 at forward26
    simpa only [q26,row27] using forward26
  obtain ⟨c,cc,forward27⟩ := caps_forward_prefix width rows hc base hb
    27 (by decide) 7 (by decide) hw7 7 (by decide)
  have ccut : c.val=highCarryAt (rows.getD (base+27) []) (scalarCarry (base+27)) 7 := cc
  have q28 : (rows.getD (base+28) []).take 7=row28 y a b c := by
    change (rows.getD (base+28) []).take 7=
      (step 27 ((rows.getD (base+27) []).take 7) c.val).take 7 at forward27
    simpa only [q27,row28] using forward27
  obtain ⟨d,dd,forward28⟩ := caps_forward_prefix width rows hc base hb
    28 (by decide) 7 (by decide) hw7 6 (by decide)
  have dcut : d.val=highCarryAt (rows.getD (base+28) []) (scalarCarry (base+28)) 7 := dd
  have q29 : (rows.getD (base+29) []).take 6=row29 y a b c d := by
    change (rows.getD (base+29) []).take 6=
      (step 28 ((rows.getD (base+28) []).take 7) d.val).take 6 at forward28
    simpa only [q28,row29] using forward28
  obtain ⟨e,ee,forward29⟩ := caps_forward_prefix width rows hc base hb
    29 (by decide) 6 (by decide) hw6 6 (by decide)
  have ecut : e.val=highCarryAt (rows.getD (base+29) []) (scalarCarry (base+29)) 6 := ee
  have q30 : (rows.getD (base+30) []).take 6=row30 y a b c d e := by
    change (rows.getD (base+30) []).take 6=
      (step 29 ((rows.getD (base+29) []).take 6) e.val).take 6 at forward29
    simpa only [q29,row30] using forward29
  have ports27 := edge_ports width (base+27) _ _
    (actual_edge width rows hc (base+27) (phase_lt base 27 hb (by decide)))
  have ports29 := edge_ports width (base+29) _ _
    (actual_edge width rows hc (base+29) (phase_lt base 29 hb (by decide)))
  have ports30 := edge_ports width (base+30) _ _
    (actual_edge width rows hc (base+30) (phase_lt base 30 hb (by decide)))
  let f : Fin 2 := ⟨highCarryAt (rows.getD (base+30) []) (scalarCarry (base+30)) 6,
    Nat.lt_succ_of_le (ports30.2.2.2.2.1 6)⟩
  have fcut : f.val=highCarryAt (rows.getD (base+30) []) (scalarCarry (base+30)) 6 := rfl
  have value27 := take_value _ _ 7 6 (by decide) q27
  have value29 := take_value _ _ 6 5 (by decide) q29
  have value30 := take_value _ _ 6 5 (by decide) q30
  have rec27 : highCarryAt (rows.getD (base+27) []) (scalarCarry (base+27)) 6=
      ((row27 y a b).getD 6 0+c.val)/10 := by
    simpa only [value27,ccut] using
      highCarryAt_eq (rows.getD (base+27) []) (scalarCarry (base+27)) 6
        (by rw [ports27.1]; exact Nat.lt_of_lt_of_le (by decide : 6<7) hw7)
  have rec29 : highCarryAt (rows.getD (base+29) []) (scalarCarry (base+29)) 5=
      ((row29 y a b c d).getD 5 0+e.val)/10 := by
    simpa only [value29,ecut] using
      highCarryAt_eq (rows.getD (base+29) []) (scalarCarry (base+29)) 5
        (by rw [ports29.1]; exact Nat.lt_of_lt_of_le (by decide : 5<7) hw7)
  have rec30 : highCarryAt (rows.getD (base+30) []) (scalarCarry (base+30)) 5=
      ((row30 y a b c d e).getD 5 0+f.val)/10 := by
    simpa only [value30,fcut] using
      highCarryAt_eq (rows.getD (base+30) []) (scalarCarry (base+30)) 5
        (by rw [ports30.1]; exact Nat.lt_of_lt_of_le (by decide : 5<7) hw7)
  have selected := certificate y a b c d e f
    (rec27.symm.trans low27) (rec29.symm.trans low29) (rec30.symm.trans low30)
  exact ⟨y,a,b,c,d,e,f,{
    yval := yval,acut := acut,bcut := bcut,ccut := ccut,dcut := dcut,ecut := ecut,fcut := fcut,
    q25 := q25,q26 := q26,q27 := q27,q28 := q28,q29 := q29,q30 := q30,selected := selected }⟩

theorem caps_phase30_three_nines_low_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw6 : 6≤width)
    (q30 : (rows.getD (base+30) []).take 6=[15,4,5,9,9,9])
    (low30 : highCarryAt (rows.getD (base+30) []) (scalarCarry (base+30)) 6=0) :
    False := by
  obtain ⟨f,ff,forward30⟩ := caps_forward_prefix width rows hc base hb
    30 (by decide) 6 (by decide) hw6 6 (by decide)
  have fcut : f.val=highCarryAt (rows.getD (base+30) []) (scalarCarry (base+30)) 6 := ff
  have fzero : f.val=0 := fcut.trans low30
  have q31 : (rows.getD (base+31) []).take 6=[8,10,9,14,18,18] := by
    change (rows.getD (base+31) []).take 6=
      (step 30 ((rows.getD (base+30) []).take 6) f.val).take 6 at forward30
    rw [q30,fzero] at forward30
    exact forward30.trans row31_fixed
  obtain ⟨g,gg,forward31⟩ := caps_forward_prefix width rows hc base hb
    31 (by decide) 6 (by decide) hw6 6 (by decide)
  have gcut : g.val=highCarryAt (rows.getD (base+31) []) (scalarCarry (base+31)) 6 := gg
  have q32 : (rows.getD (base+32) []).take 6=[18,1,0,10,18,17+g.val] := by
    change (rows.getD (base+32) []).take 6=
      (step 31 ((rows.getD (base+31) []).take 6) g.val).take 6 at forward31
    rw [q31] at forward31
    exact forward31.trans (row32_fixed g)
  obtain ⟨h,hh,forward32⟩ := caps_forward_prefix width rows hc base hb
    32 (by decide) 6 (by decide) hw6 5 (by decide)
  have hcut : h.val=highCarryAt (rows.getD (base+32) []) (scalarCarry (base+32)) 6 := hh
  have q33 : (rows.getD (base+33) []).take 5=[10,1,1,10,17+g.val] := by
    change (rows.getD (base+33) []).take 5=
      (step 32 ((rows.getD (base+32) []).take 6) h.val).take 5 at forward32
    rw [q32] at forward32
    exact forward32.trans (row33_fixed g h)
  have entry33 : (rows.getD (base+33) []).take 4=[10,1,1,10] := by
    have cropped := congrArg (List.take 4) q33
    simpa only [List.take_take] using cropped
  have actual33 := Terminal33OneTenFuture.caps_phase33_one_ten_return
    width rows hc base hb entry33
  have ports33 := edge_ports width (base+33) _ _
    (actual_edge width rows hc (base+33) (phase_lt base 33 hb (by decide)))
  have fifth33 : (rows.getD (base+33) []).getD 4 0=17+g.val :=
    take_value _ _ 5 4 (by decide) q33
  have rec33 : highCarryAt (rows.getD (base+33) []) (scalarCarry (base+33)) 4=
      (17+g.val+highCarryAt (rows.getD (base+33) []) (scalarCarry (base+33)) 5)/10 := by
    simpa only [fifth33] using
      highCarryAt_eq (rows.getD (base+33) []) (scalarCarry (base+33)) 4
        (by rw [ports33.1]; exact Nat.lt_of_lt_of_le (by decide : 4<6) hw6)
  exact no_zero_quotient (17+g.val) _
    (seventeen_large g.val)
    (rec33.symm.trans actual33.1)

theorem caps_phase25_two_five_low_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw7 : 7≤width)
    (hentry : (rows.getD (base+25) []).take 6=[8,12,10,1,1,5])
    (lower : 10≤(rows.getD (base+25) []).getD 6 0)
    (upper : (rows.getD (base+25) []).getD 6 0≤14)
    (low27 : highCarryAt (rows.getD (base+27) []) (scalarCarry (base+27)) 6=0)
    (low29 : highCarryAt (rows.getD (base+29) []) (scalarCarry (base+29)) 5=0)
    (low30 : highCarryAt (rows.getD (base+30) []) (scalarCarry (base+30)) 5=0) :
    False := by
  obtain ⟨y,a,b,c,d,e,f,p⟩ := caps_phase25_two_five_profile
    width rows hc base hb hw7 hentry lower upper low27 low29 low30
  have q30 : (rows.getD (base+30) []).take 6=[15,4,5,9,9,9] :=
    p.q30.trans p.selected.2.2.2.2.2
  have low30six : highCarryAt (rows.getD (base+30) []) (scalarCarry (base+30)) 6=0 :=
    p.fcut.symm.trans p.selected.2.2.2.2.1
  exact caps_phase30_three_nines_low_excluded width rows hc base hb
    (Nat.le_trans (by decide : 6≤7) hw7) q30 low30six

theorem caps_low11_phase13_twelve_six_five_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=11)
    (hcut : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=1)
    (heighth : (rows.getD (base+13) []).getD 7 0=12)
    (hninth : (rows.getD (base+13) []).getD 8 0=6)
    (hsix25 : (rows.getD (base+25) []).getD 5 0=5) : False := by
  obtain ⟨hw,prior⟩ := Terminal21EightReturnCarry.caps_low11_phase13_twelve_six_carry_profile
    width rows hc base hb k11 hentry hfifth hsixth hcut heighth hninth
  obtain ⟨x,A,B,C,D,E,carry⟩ := prior.five_carry hsix25
  have range : 10≤(rows.getD (base+25) []).getD 6 0 ∧
      (rows.getD (base+25) []).getD 6 0≤14 := carry.selected.2.2.2
  rcases prior.middle with zero | middle
  · have value := take_value _ _ 6 5 (by decide) zero
    change (rows.getD (base+25) []).getD 5 0=0 at value
    exact (by decide : (0 : Nat)≠5) (value.symm.trans hsix25)
  · obtain ⟨z,a,b,c,d,p⟩ := middle
    have value := take_value _ _ 6 5 (by decide) p.prior.q25
    change (rows.getD (base+25) []).getD 5 0=5+z.val at value
    have hz : z.val=0 := zero_from_five _ _ value hsix25
    have chosen := Terminal21EightReturnCarry.reduced_zero z.val c.val _ p.selected hz
    have q25 : (rows.getD (base+25) []).take 6=[8,12,10,1,1,5] := by
      simpa only [hz,Nat.add_zero] using p.prior.q25
    have low27 : highCarryAt (rows.getD (base+27) []) (scalarCarry (base+27)) 6=0 :=
      p.prior.ccut.symm.trans chosen.1
    have low := p.prior.low_branch (Or.inr chosen.2)
    exact caps_phase25_two_five_low_excluded width rows hc base hb
      (Nat.le_trans (by decide : 7≤11) hw) q25 range.1 range.2 low27 low.2.1 low.2.2.1

structure MiddleFinalProfile (rows : List (List Nat)) (base : Nat)
    (z : Fin 3) (a b c d : Fin 2) : Prop where
  prior : Terminal25TwoSevenLowExcluded.MiddleFinalProfile rows base z a b c d
  selected : FinalSelection z.val ((rows.getD (base+29) []).getD 4 0)

structure OriginalFinalProfile (rows : List (List Nat)) (base : Nat) (k11 : Fin 2) : Prop where
  prior : Terminal25TwoSevenLowExcluded.OriginalFinalProfile rows base k11
  middle : (rows.getD (base+25) []).take 6=[8,12,10,1,0,0] ∨
    ∃ z : Fin 3, ∃ a b c d : Fin 2, MiddleFinalProfile rows base z a b c d

theorem caps_low11_phase13_twelve_six_two_cases
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=11)
    (hcut : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=1)
    (heighth : (rows.getD (base+13) []).getD 7 0=12)
    (hninth : (rows.getD (base+13) []).getD 8 0=6) :
    11≤width ∧ OriginalFinalProfile rows base k11 := by
  obtain ⟨hw,prior⟩ := Terminal25TwoSevenLowExcluded.caps_low11_phase13_twelve_six_final_profile
    width rows hc base hb k11 hentry hfifth hsixth hcut heighth hninth
  refine ⟨hw,{prior := prior,middle := ?_}⟩
  rcases prior.middle with zero | middle
  · exact Or.inl zero
  · obtain ⟨z,a,b,c,d,p⟩ := middle
    have blocked : z.val=0 → False := by
      intro hz
      have value := take_value _ _ 6 5 (by decide) p.prior.prior.q25
      change (rows.getD (base+25) []).getD 5 0=5+z.val at value
      have five := five_from_zero _ _ value hz
      exact caps_low11_phase13_twelve_six_five_excluded
        width rows hc base hb k11 hentry hfifth hsixth hcut heighth hninth five
    have selected : FinalSelection z.val ((rows.getD (base+29) []).getD 4 0) :=
      remove_five z.val _ p.selected blocked
    exact Or.inr ⟨z,a,b,c,d,{prior := p,selected := selected}⟩

#print axioms caps_phase25_two_five_profile
#print axioms caps_phase30_three_nines_low_excluded
#print axioms caps_phase25_two_five_low_excluded
#print axioms caps_low11_phase13_twelve_six_five_excluded
#print axioms caps_low11_phase13_twelve_six_two_cases
end W20ScalarT240.Terminal25TwoFiveLowExcluded
