import P196.W20ScalarT240.Terminal13SevenElevenReturn
import P196.W20ScalarT240.Terminal17SixteenHighSixth
import P196.W20ScalarT240.Terminal13SevenSixthResidual

namespace W20ScalarT240.Terminal13SevenElevenHighSeventh
open ExceptionalPrefix Terminal76Boundary ActualPrefixForward ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row14 (z : Fin 19) (a : Fin 2) : List Nat :=
  (step 13 [8,6,6,8,7,11,z.val] a.val).take 7
def row15 (z : Fin 19) (a b : Fin 2) : List Nat :=
  (step 14 (row14 z a) b.val).take 7
def row16 (z : Fin 19) (a b c : Fin 2) : List Nat :=
  (step 15 (row15 z a b) c.val).take 7
def row17 (z : Fin 19) (a b c d : Fin 2) : List Nat :=
  (step 16 (row16 z a b c) d.val).take 6

def Gate (z : Fin 19) (a b c d : Fin 2) : Prop :=
  (z.val+a.val)/10=1 →
  ((row15 z a b).getD 6 0+c.val)/10=0 →
  ((row16 z a b c).getD 6 0+d.val)/10=0 →
  (row17 z a b c d).getD 5 0≤16 →
  z.val=9 ∧ a.val=1 ∧ c.val=0 ∧
  row14 z a=[17,12,12,16,15,3,0] ∧
  row15 z a b=[8,11,6,10,13,9,3] ∧
  row16 z a b c=[17,2,14,1,7,9,7] ∧
  row17 z a b c d=[10,7,6,8,16,16]

private noncomputable instance (z : Fin 19) (a b c d : Fin 2) : Decidable (Gate z a b c d) := by
  unfold Gate
  infer_instance

theorem certificate : ∀ z : Fin 19, ∀ a b c d : Fin 2, Gate z a b c d := by
  decide +kernel

private theorem phase_lt (base t : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (ht : t≤17) : base+t<240 := by omega

private theorem actual_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (t : Nat) (ht : t<240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) [])=true := by
  simp only [capsB,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact List.all_eq_true.mp hc.2 t (List.mem_range.mpr ht)

private theorem row_length (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (t : Nat) (ht : t<240) :
    (rows.getD t []).length=width :=
  (edge_ports width t _ _ (actual_edge width rows hc t ht)).1

private theorem take_value (q p : List Nat) (n i : Nat) (hi : i<n)
    (hq : q.take n=p) : q.getD i 0=p.getD i 0 := by
  have value : (q.take n).getD i 0=p.getD i 0 :=
    congrArg (fun s : List Nat => s.getD i 0) hq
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

private theorem quotient_at_six (q p : List Nat) (s c r : Nat)
    (hn : 6<q.length) (hq : q.take 7=p)
    (cut7 : highCarryAt q s 7=c) (cut6 : highCarryAt q s 6=r) :
    (p.getD 6 0+c)/10=r := by
  have value := take_value q p 7 6 (by decide) hq
  have recurrence : highCarryAt q s 6=(q.getD 6 0+highCarryAt q s 7)/10 :=
    highCarryAt_eq q s 6 hn
  rw [value,cut7,cut6] at recurrence
  exact recurrence.symm

def ActualProfile (rows : List (List Nat)) (base : Nat) : Prop :=
  Terminal13SevenElevenReturn.HighElevenProfile rows base ∧
  ∃ b d : Fin 2,
    highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 7=1 ∧
    b.val=highCarryAt (rows.getD (base+14) []) (scalarCarry (base+14)) 7 ∧
    highCarryAt (rows.getD (base+14) []) (scalarCarry (base+14)) 6=0 ∧
    highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 7=0 ∧
    d.val=highCarryAt (rows.getD (base+16) []) (scalarCarry (base+16)) 7 ∧
    (rows.getD (base+13) []).take 7=[8,6,6,8,7,11,9] ∧
    (rows.getD (base+14) []).take 7=[17,12,12,16,15,3,0] ∧
    (rows.getD (base+15) []).take 7=[8,11,6,10,13,9,3] ∧
    (rows.getD (base+16) []).take 7=[17,2,14,1,7,9,7] ∧
    (rows.getD (base+17) []).take 6=[10,7,6,8,16,16]

theorem caps_low11_phase13_seven_eleven_high_seventh_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=11)
    (hcut : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=1) :
    ActualProfile rows base := by
  have hw := Terminal13SevenSixthResidual.caps_low11_phase13_seven_width_seven
    width rows hc base hb k11 hentry hfifth
  have hw6 : 6≤width := Nat.le_trans (by decide) hw
  have prior := Terminal13SevenElevenReturn.caps_low11_phase13_seven_eleven_high_cut_profile
    width rows hc base hb k11 hentry hfifth hsixth hcut
  have retained : Terminal13SevenElevenReturn.HighElevenProfile rows base := prior
  obtain ⟨_b6,_a6,_bcut6,c15six,c16six,_q14six,_q15six,_q16six,q17five⟩ := prior
  have upper := Terminal17SixteenHighSixth.caps_phase17_sixteen_sixth_upper
    width rows hc base hb hw6 q17five
  obtain ⟨_k,v,_a5,_b5,_c5,_d5,_e4,_ka,vv,_aa5,_ba5,_ca5,_da5,_ea4,q13,_old⟩ :=
    Terminal13LowFifth.caps_phase13_low_fifth_profile
      width rows hc base hb (Nat.le_trans (by decide) hw) k11 hentry
  have v7 : v.val=7 := vv.trans hfifth
  have q13five : (rows.getD (base+13) []).take 5=[8,6,6,8,7] := by
    simpa only [v7] using q13
  have ports13 := edge_ports width (base+13) _ _
    (actual_edge width rows hc (base+13) (phase_lt base 13 hb (by decide)))
  have q13six : (rows.getD (base+13) []).take 6=[8,6,6,8,7,11] := by
    rw [take_succ_getD _ 5
      (by rw [ports13.1]; exact Nat.lt_of_lt_of_le (by decide : 5<7) hw),q13five,hsixth]
    rfl
  let z0 := (rows.getD (base+13) []).getD 6 0
  have q13seven0 : (rows.getD (base+13) []).take 7=[8,6,6,8,7,11,z0] := by
    rw [take_succ_getD _ 6
      (by rw [ports13.1]; exact Nat.lt_of_lt_of_le (by decide : 6<7) hw),q13six]
    rfl
  have zb : z0≤18 :=
    ports13.2.2.1 z0 (List.mem_of_mem_take (by rw [q13seven0]; simp))
  let Z : Fin 19 := ⟨z0,Nat.lt_succ_of_le zb⟩
  have q13seven : (rows.getD (base+13) []).take 7=[8,6,6,8,7,11,Z.val] := q13seven0
  obtain ⟨a,aa,e13⟩ := caps_forward_prefix width rows hc base hb
    13 (by decide) 7 (by decide) hw 7 (by decide)
  have acut : a.val=highCarryAt (rows.getD (base+13) [])
      (scalarCarry (base+13)) 7 := aa
  have q14 : (rows.getD (base+14) []).take 7=row14 Z a := by
    change (rows.getD (base+14) []).take 7=
      (step 13 ((rows.getD (base+13) []).take 7) a.val).take 7 at e13
    simpa only [q13seven,row14] using e13
  obtain ⟨b,ba,e14⟩ := caps_forward_prefix width rows hc base hb
    14 (by decide) 7 (by decide) hw 7 (by decide)
  have bcut : b.val=highCarryAt (rows.getD (base+14) [])
      (scalarCarry (base+14)) 7 := ba
  have q15 : (rows.getD (base+15) []).take 7=row15 Z a b := by
    change (rows.getD (base+15) []).take 7=
      (step 14 ((rows.getD (base+14) []).take 7) b.val).take 7 at e14
    simpa only [q14,row15] using e14
  obtain ⟨c,ca,e15⟩ := caps_forward_prefix width rows hc base hb
    15 (by decide) 7 (by decide) hw 7 (by decide)
  have ccut : c.val=highCarryAt (rows.getD (base+15) [])
      (scalarCarry (base+15)) 7 := ca
  have q16 : (rows.getD (base+16) []).take 7=row16 Z a b c := by
    change (rows.getD (base+16) []).take 7=
      (step 15 ((rows.getD (base+15) []).take 7) c.val).take 7 at e15
    simpa only [q15,row16] using e15
  obtain ⟨d,da,e16⟩ := caps_forward_prefix width rows hc base hb
    16 (by decide) 7 (by decide) hw 6 (by decide)
  have dcut : d.val=highCarryAt (rows.getD (base+16) [])
      (scalarCarry (base+16)) 7 := da
  have q17 : (rows.getD (base+17) []).take 6=row17 Z a b c d := by
    change (rows.getD (base+17) []).take 6=
      (step 16 ((rows.getD (base+16) []).take 7) d.val).take 6 at e16
    simpa only [q16,row17] using e16
  have gate13 : (Z.val+a.val)/10=1 :=
    quotient_at_six _ [8,6,6,8,7,11,Z.val] _ _ _
      (by rw [ports13.1]; exact Nat.lt_of_lt_of_le (by decide : 6<7) hw)
      q13seven acut.symm hcut
  have gate15 : ((row15 Z a b).getD 6 0+c.val)/10=0 :=
    quotient_at_six _ (row15 Z a b) _ _ _
      (by rw [row_length width rows hc (base+15) (phase_lt base 15 hb (by decide))]
          exact Nat.lt_of_lt_of_le (by decide : 6<7) hw)
      q15 ccut.symm c15six
  have gate16 : ((row16 Z a b c).getD 6 0+d.val)/10=0 :=
    quotient_at_six _ (row16 Z a b c) _ _ _
      (by rw [row_length width rows hc (base+16) (phase_lt base 16 hb (by decide))]
          exact Nat.lt_of_lt_of_le (by decide : 6<7) hw)
      q16 dcut.symm c16six
  have value17 : (rows.getD (base+17) []).getD 5 0=(row17 Z a b c d).getD 5 0 :=
    take_value _ (row17 Z a b c d) 6 5 (by decide) q17
  have selected := certificate Z a b c d gate13 gate15 gate16
    (by simpa only [value17] using upper)
  obtain ⟨z9,a1,c0,r14,r15,r16,r17⟩ := selected
  have q14literal : (rows.getD (base+14) []).take 7=[17,12,12,16,15,3,0] := q14.trans r14
  have gate14 : (0+b.val)/10=
      highCarryAt (rows.getD (base+14) []) (scalarCarry (base+14)) 6 :=
    quotient_at_six _ [17,12,12,16,15,3,0] _ _ _
      (by rw [row_length width rows hc (base+14) (phase_lt base 14 hb (by decide))]
          exact Nat.lt_of_lt_of_le (by decide : 6<7) hw)
      q14literal bcut.symm rfl
  have bdiv : b.val/10=0 := Nat.div_eq_of_lt (Nat.lt_trans b.isLt (by decide : 2<10))
  have cut14six : highCarryAt (rows.getD (base+14) [])
      (scalarCarry (base+14)) 6=0 := by
    simpa only [Nat.zero_add,bdiv] using gate14.symm
  refine ⟨retained,b,d,acut.symm.trans a1,bcut,cut14six,ccut.symm.trans c0,dcut,
    ?_,q14literal,q15.trans r15,q16.trans r16,q17.trans r17⟩
  simpa only [z9] using q13seven

theorem caps_low11_phase13_seven_eleven_high_seventh_return
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=11)
    (hcut : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=1) :
    (rows.getD (base+13) []).getD 6 0=9 ∧
    highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 7=1 ∧
    (rows.getD (base+17) []).take 6=[10,7,6,8,16,16] := by
  have result := caps_low11_phase13_seven_eleven_high_seventh_profile
    width rows hc base hb k11 hentry hfifth hsixth hcut
  obtain ⟨_b,_d,a1,_ba,_b6,_c0,_da,q13,_q14,_q15,_q16,q17⟩ := result.2
  exact ⟨take_value _ [8,6,6,8,7,11,9] 7 6 (by decide) q13,a1,q17⟩

#print axioms certificate
#print axioms caps_low11_phase13_seven_eleven_high_seventh_profile
#print axioms caps_low11_phase13_seven_eleven_high_seventh_return
end W20ScalarT240.Terminal13SevenElevenHighSeventh
