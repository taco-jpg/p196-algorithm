import P196.W20ScalarT240.Terminal33NineEightCut35Zero
import P196.W20ScalarT240.Terminal29SevenHigh33Actual
import P196.W20ScalarT240.ActualPrefixForward

namespace W20ScalarT240.Terminal33NineEightFourteen
open ColumnNormalization Terminal76Boundary ActualPrefixForward
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem middle_zero (u b c : Nat)
    (lower : 2≤u) (upper : u≤15) (hb : b≤1) (hc : c≤1)
    (gate : ((u+1)%10+(18+(u+b)/10)%10+c)/10=0) :
    u=9 ∧ b+c≤1 := by
  have quotient : (u+b)/10≤1 := by omega
  have reflected : (18+(u+b)/10)%10=8+(u+b)/10 := by omega
  rw [reflected] at gate
  have small : (u+1)%10+(u+b)/10+c≤1 := by omega
  have nine : u=9 := by
    by_cases low : u≤8
    · have remainder : (u+1)%10=u+1 := Nat.mod_eq_of_lt (by omega)
      rw [remainder] at small
      omega
    · by_cases mid : u≤9
      · omega
      · have one : (u+b)/10=1 := by omega
        have remainder : (u+1)%10=u-9 := by omega
        rw [one,remainder] at small
        omega
  have inlet : (9+b)/10=b := by omega
  constructor
  · exact nine
  · rw [nine,inlet] at small
    omega

theorem seventh_selection (s a b c : Nat)
    (lower : 11≤s) (upper : s≤17)
    (ha : a≤1) (hb : b≤1) (hc : c≤1)
    (gate : (((s%10+(s+a)%10)+1)%10+
      (18+((s%10+(s+a)%10)+b)/10)%10+c)/10=0) :
    s=14 ∧ a=1 ∧ b+c≤1 := by
  let u := s%10+(s+a)%10
  have left : s%10=s-10 := by omega
  have right : (s+a)%10=s+a-10 := by omega
  have image : u=(s-10)+(s+a-10) := by
    dsimp [u]
    rw [left,right]
  have bounds : 2≤u ∧ u≤15 := by omega
  have selected := middle_zero u b c bounds.1 bounds.2 hb hc gate
  exact ⟨by omega,by omega,selected.2⟩

private theorem row34_seventh (s a : Nat) :
    ((step 33 [10,1,2,11,9,8,s] a).take 7).getD 6 0=
      s%10+(s+a)%10 := by rfl

private theorem row35_seventh (u b : Nat) :
    ((step 34 [1,3,5,2,9,18,u] b).take 7).getD 6 0=
      (u+1)%10+(18+(u+b)/10)%10 := by rfl

private theorem row35_nine (b : Fin 2) :
    (step 34 [1,3,5,2,9,18,9] b.val).take 7=
      [6,4,8,7,12,8,8+b.val] := by
  have values : b.val=0 ∨ b.val=1 := by omega
  rcases values with zero | one
  · have eq : b=(0 : Fin 2) := Fin.ext zero
    subst b
    rfl
  · have eq : b=(1 : Fin 2) := Fin.ext one
    subst b
    rfl

private theorem phase_lt (base t : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (ht : t≤45) : base+t<240 := by omega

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

private theorem caps_extend (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (t : Nat) (ht : t<240)
    (n : Nat) (hn : n<width) (p : List Nat)
    (entry : (rows.getD t []).take n=p) :
    ∃ x : Fin 19, x.val=(rows.getD t []).getD n 0 ∧
      (rows.getD t []).take (n+1)=p ++ [x.val] := by
  have ports := edge_ports width t _ _ (actual_edge width rows hc t ht)
  have extended : (rows.getD t []).take (n+1)=p ++ [(rows.getD t []).getD n 0] := by
    rw [take_succ_getD _ n (by rw [ports.1]; exact hn),entry]
  have bound : (rows.getD t []).getD n 0≤18 := ports.2.2.1 _
    (List.mem_of_mem_take (by rw [extended]; simp))
  let x : Fin 19 := ⟨(rows.getD t []).getD n 0,Nat.lt_succ_of_le bound⟩
  exact ⟨x,rfl,extended⟩

structure ActualProfile (rows : List (List Nat)) (base : Nat) (B C : Fin 2) : Prop where
  prior : Terminal33NineEightCut35Zero.RefinedProfile rows base
  seventh33 : (rows.getD (base+33) []).getD 6 0=14
  cut33 : highCarryAt (rows.getD (base+33) []) (scalarCarry (base+33)) 7=1
  Bcut : B.val=highCarryAt (rows.getD (base+34) []) (scalarCarry (base+34)) 7
  Ccut : C.val=highCarryAt (rows.getD (base+35) []) (scalarCarry (base+35)) 7
  q33 : (rows.getD (base+33) []).take 7=[10,1,2,11,9,8,14]
  q34 : (rows.getD (base+34) []).take 7=[1,3,5,2,9,18,9]
  q35 : (rows.getD (base+35) []).take 7=[6,4,8,7,12,8,8+B.val]
  ports : B.val+C.val≤1

theorem caps_phase33_nine_eight_fourteen_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw7 : 7≤width)
    (entry : (rows.getD (base+33) []).take 6=[10,1,2,11,9,8])
    (lower : 11≤(rows.getD (base+33) []).getD 6 0)
    (upper : (rows.getD (base+33) []).getD 6 0≤17)
    (cut33 : highCarryAt (rows.getD (base+33) []) (scalarCarry (base+33)) 6=1) :
    ∃ B C : Fin 2, ActualProfile rows base B C := by
  have prior := Terminal33NineEightCut35Zero.caps_phase33_nine_eight_low35_profile
    width rows hc base hb hw7 entry
  obtain ⟨a6,b6,c6,d6,e5,f5,g5,h5,j4,transport⟩ := prior.prior.transport
  have aOne : a6=(1 : Fin 2) := Fin.ext (transport.acut.trans cut33)
  subst a6
  have q34six : (rows.getD (base+34) []).take 6=[1,3,5,2,9,18] :=
    transport.selected.1
  obtain ⟨s,sval,q33wide⟩ := caps_extend width rows hc (base+33)
    (phase_lt base 33 hb (by decide)) 6
    (Nat.lt_of_lt_of_le (by decide : 6<7) hw7) _ entry
  have q33 : (rows.getD (base+33) []).take 7=[10,1,2,11,9,8,s.val] := q33wide
  obtain ⟨A,Ahigh,out33⟩ := caps_forward_prefix width rows hc base hb
    33 (by decide) 7 (by decide) hw7 7 (by decide)
  have Acut : A.val=highCarryAt (rows.getD (base+33) []) (scalarCarry (base+33)) 7 :=
    Ahigh
  change (rows.getD (base+34) []).take 7=
    (step 33 ((rows.getD (base+33) []).take 7) A.val).take 7 at out33
  rw [q33] at out33
  have value34 : (rows.getD (base+34) []).getD 6 0=
      s.val%10+(s.val+A.val)%10 :=
    (take_value _ _ 7 6 (by decide) out33).trans (row34_seventh s.val A.val)
  obtain ⟨u,uval,q34wide⟩ := caps_extend width rows hc (base+34)
    (phase_lt base 34 hb (by decide)) 6
    (Nat.lt_of_lt_of_le (by decide : 6<7) hw7) _ q34six
  have q34 : (rows.getD (base+34) []).take 7=[1,3,5,2,9,18,u.val] := q34wide
  have image34 : u.val=s.val%10+(s.val+A.val)%10 := uval.trans value34
  obtain ⟨B,Bhigh,out34⟩ := caps_forward_prefix width rows hc base hb
    34 (by decide) 7 (by decide) hw7 7 (by decide)
  have Bcut : B.val=highCarryAt (rows.getD (base+34) []) (scalarCarry (base+34)) 7 :=
    Bhigh
  change (rows.getD (base+35) []).take 7=
    (step 34 ((rows.getD (base+34) []).take 7) B.val).take 7 at out34
  rw [q34] at out34
  have value35 : (rows.getD (base+35) []).getD 6 0=
      (u.val+1)%10+(18+(u.val+B.val)/10)%10 :=
    (take_value _ _ 7 6 (by decide) out34).trans (row35_seventh u.val B.val)
  have ports35 := edge_ports width (base+35) _ _
    (actual_edge width rows hc (base+35) (phase_lt base 35 hb (by decide)))
  let C : Fin 2 := ⟨highCarryAt (rows.getD (base+35) []) (scalarCarry (base+35)) 7,
    Nat.lt_succ_of_le (ports35.2.2.2.2.1 7)⟩
  have gate35 := actual_gate width rows hc (base+35) 6
    (phase_lt base 35 hb (by decide))
    (Nat.lt_of_lt_of_le (by decide : 6<7) hw7)
    _ C.val 0 value35 rfl prior.cut35
  have lowerS : 11≤s.val := by rw [sval]; exact lower
  have upperS : s.val≤17 := by rw [sval]; exact upper
  have chosen := seventh_selection s.val A.val B.val C.val lowerS upperS
    (Nat.le_of_lt_succ A.isLt) (Nat.le_of_lt_succ B.isLt) (Nat.le_of_lt_succ C.isLt)
    (by simpa only [image34] using gate35)
  have uNine : u.val=9 := by
    simpa only [chosen.1,chosen.2.1] using image34
  have q35 : (rows.getD (base+35) []).take 7=[6,4,8,7,12,8,8+B.val] := by
    calc
      _=(step 34 [1,3,5,2,9,18,9] B.val).take 7 := by
        simpa only [uNine] using out34
      _=[6,4,8,7,12,8,8+B.val] := row35_nine B
  exact ⟨B,C,{
    prior := prior
    seventh33 := sval.symm.trans chosen.1
    cut33 := Acut.symm.trans chosen.2.1
    Bcut := Bcut
    Ccut := rfl
    q33 := by simpa only [chosen.1] using q33
    q34 := by simpa only [uNine] using q34
    q35 := q35
    ports := chosen.2.2 }⟩

structure OriginalProfile (rows : List (List Nat)) (base : Nat) (k11 : Fin 2) : Prop where
  prior : Terminal29SevenHigh33.OriginalProfile rows base k11
  extension : ∃ B C : Fin 2, ActualProfile rows base B C

theorem caps_original_high33_fourteen_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=11)
    (hcut : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=1)
    (heighth : (rows.getD (base+13) []).getD 7 0=12)
    (hninth : (rows.getD (base+13) []).getD 8 0=6) :
    12≤width ∧ OriginalProfile rows base k11 := by
  obtain ⟨hw,prior⟩ := Terminal29SevenHigh33.caps_original_high33_profile
    width rows hc base hb k11 hentry hfifth hsixth hcut heighth hninth
  obtain ⟨b,c,d,e,f,g,h,j,transport⟩ := prior.high
  have extension := caps_phase33_nine_eight_fourteen_profile width rows hc base hb
    (Nat.le_trans (by decide : 7≤12) hw) transport.q33
    prior.lower33 prior.upper33 prior.cut33
  exact ⟨hw,{ prior := prior, extension := extension }⟩

theorem caps_original_high33_seventh_fourteen
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=11)
    (hcut : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=1)
    (heighth : (rows.getD (base+13) []).getD 7 0=12)
    (hninth : (rows.getD (base+13) []).getD 8 0=6) :
    (rows.getD (base+33) []).getD 6 0=14 ∧
      highCarryAt (rows.getD (base+33) []) (scalarCarry (base+33)) 7=1 := by
  have complete := caps_original_high33_fourteen_profile
    width rows hc base hb k11 hentry hfifth hsixth hcut heighth hninth
  obtain ⟨B,C,profile⟩ := complete.2.extension
  exact ⟨profile.seventh33,profile.cut33⟩

#print axioms seventh_selection
#print axioms caps_phase33_nine_eight_fourteen_profile
#print axioms caps_original_high33_fourteen_profile
#print axioms caps_original_high33_seventh_fourteen
end W20ScalarT240.Terminal33NineEightFourteen
