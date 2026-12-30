import P196.W20ScalarT240.Terminal17SixEightElevenClosed
import P196.W20ScalarT240.Terminal17FourteenExcluded

namespace W20ScalarT240.Terminal20TenFourExcluded
open ExceptionalPrefix Terminal76Boundary ActualPrefixForward ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def moving20 (x : Fin 19) (a : Fin 2) : List Nat :=
  (step 20 [12,15,9,3,10,x.val] a.val).take 5

theorem moving_zero_input : ∀ x : Fin 19, ∀ a : Fin 2,
    (moving20 x a).getD 4 0=0 → x.val=9 ∧ a.val=0 := by
  decide +kernel

def row18 (a : Fin 2) : List Nat := (step 17 [10,7,6,8,17] a.val).take 5
def row19 (a b : Fin 2) : List Nat := (step 18 (row18 a) b.val).take 5
def row20 (a b c : Fin 2) : List Nat := (step 19 (row19 a b) c.val).take 5
def row21 (a b c d : Fin 2) : List Nat := (step 20 (row20 a b c) d.val).take 4

theorem seventeen_trace : ∀ a b c d : Fin 2,
    (row21 a b c d).take 3=[9,5,13] ∧
    ((row21 a b c d).getD 3 0≤9 →
      a.val=1 ∧ c.val=1 ∧
      row18 a=[1,15,12,17,15] ∧
      row19 a b=[6,7,9,11,14] ∧
      row20 a b c=[12,15,9,3,10] ∧
      row21 a b c d=[9,5,13,4]) := by
  decide +kernel

private theorem phase_lt (base t : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (ht : t≤25) : base+t<240 := by omega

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

private theorem bit_zero (a : Nat) (ha : a≤1) (hne : a≠1) : a=0 := by omega
private theorem zero_quotient_upper (x a : Nat) (h : (x+a)/10=0) : x≤9 := by omega

private theorem caps_phase21_thirteen_fourth_upper
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 4≤width)
    (q21 : (rows.getD (base+21) []).take 3=[9,5,13]) :
    (rows.getD (base+21) []).getD 3 0≤9 := by
  have ports := edge_ports width (base+21) _ _
    (actual_edge width rows hc (base+21) (phase_lt base 21 hb (by decide)))
  have zero : highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 3=0 :=
    bit_zero _ (ports.2.2.2.2.1 3)
      (fun h => Terminal21ThirteenHigh.caps_phase21_thirteen_high_excluded
        width rows hc base hb hw q21 h)
  have rec21 : highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 3=
      ((rows.getD (base+21) []).getD 3 0+
        highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 4)/10 :=
    highCarryAt_eq _ _ 3
      (by rw [ports.1]; exact Nat.lt_of_lt_of_le (by decide : 3<4) hw)
  exact zero_quotient_upper _ _ (rec21.symm.trans zero)

theorem caps_phase20_ten_phase21_four_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 6≤width)
    (q20 : (rows.getD (base+20) []).take 5=[12,15,9,3,10])
    (q21 : (rows.getD (base+21) []).take 4=[9,5,13,4]) : False := by
  have zero := Terminal21FourZeroFifth.caps_phase21_four_fifth_zero
    width rows hc base hb (Nat.le_trans (by decide) hw) q21
  have ports := edge_ports width (base+20) _ _
    (actual_edge width rows hc (base+20) (phase_lt base 20 hb (by decide)))
  let x : Nat := (rows.getD (base+20) []).getD 5 0
  have q20six : (rows.getD (base+20) []).take 6=[12,15,9,3,10,x] := by
    rw [take_succ_getD _ 5
      (by rw [ports.1]; exact Nat.lt_of_lt_of_le (by decide : 5<6) hw),q20]
    rfl
  have xb : x≤18 := ports.2.2.1 x (List.mem_of_mem_take (by rw [q20six]; simp))
  let X : Fin 19 := ⟨x,Nat.lt_succ_of_le xb⟩
  obtain ⟨a,aa,e20⟩ := caps_forward_prefix width rows hc base hb
    20 (by decide) 6 (by decide) hw 5 (by decide)
  have acut : a.val=highCarryAt (rows.getD (base+20) [])
      (scalarCarry (base+20)) 6 := aa
  have q21five : (rows.getD (base+21) []).take 5=moving20 X a := by
    change (rows.getD (base+21) []).take 5=
      (step 20 ((rows.getD (base+20) []).take 6) a.val).take 5 at e20
    simpa only [q20six,moving20] using e20
  have value21 : (rows.getD (base+21) []).getD 4 0=(moving20 X a).getD 4 0 :=
    take_value _ _ 5 4 (by decide) q21five
  have selected := moving_zero_input X a (value21.symm.trans zero.1)
  have x9 : x=9 := selected.1
  have fixed20 : (rows.getD (base+20) []).take 6=[12,15,9,3,10,9] := by
    simpa only [x9] using q20six
  have cut20 : highCarryAt (rows.getD (base+20) []) (scalarCarry (base+20)) 6=0 :=
    acut.symm.trans selected.2
  exact Terminal17FourteenExcluded.caps_phase20_dual_nine_excluded
    width rows hc base hb hw fixed20 cut20 zero.2.1

def SeventeenProfile (rows : List (List Nat)) (base : Nat) : Prop :=
  ∃ b d : Fin 2,
    b.val=highCarryAt (rows.getD (base+18) []) (scalarCarry (base+18)) 5 ∧
    d.val=highCarryAt (rows.getD (base+20) []) (scalarCarry (base+20)) 5 ∧
    highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 5=1 ∧
    highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 5=1 ∧
    (rows.getD (base+18) []).take 5=[1,15,12,17,15] ∧
    (rows.getD (base+19) []).take 5=[6,7,9,11,14] ∧
    (rows.getD (base+20) []).take 5=[12,15,9,3,10] ∧
    (rows.getD (base+21) []).take 4=[9,5,13,4]

theorem caps_phase17_six_eight_seventeen_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 5≤width)
    (q17 : (rows.getD (base+17) []).take 5=[10,7,6,8,17]) :
    SeventeenProfile rows base := by
  obtain ⟨a,aa,e17⟩ := caps_forward_prefix width rows hc base hb
    17 (by decide) 5 (by decide) hw 5 (by decide)
  have acut : a.val=highCarryAt (rows.getD (base+17) [])
      (scalarCarry (base+17)) 5 := aa
  have q18 : (rows.getD (base+18) []).take 5=row18 a := by
    change (rows.getD (base+18) []).take 5=
      (step 17 ((rows.getD (base+17) []).take 5) a.val).take 5 at e17
    simpa only [q17,row18] using e17
  obtain ⟨b,ba,e18⟩ := caps_forward_prefix width rows hc base hb
    18 (by decide) 5 (by decide) hw 5 (by decide)
  have bcut : b.val=highCarryAt (rows.getD (base+18) [])
      (scalarCarry (base+18)) 5 := ba
  have q19 : (rows.getD (base+19) []).take 5=row19 a b := by
    change (rows.getD (base+19) []).take 5=
      (step 18 ((rows.getD (base+18) []).take 5) b.val).take 5 at e18
    simpa only [q18,row19] using e18
  obtain ⟨c,ca,e19⟩ := caps_forward_prefix width rows hc base hb
    19 (by decide) 5 (by decide) hw 5 (by decide)
  have ccut : c.val=highCarryAt (rows.getD (base+19) [])
      (scalarCarry (base+19)) 5 := ca
  have q20 : (rows.getD (base+20) []).take 5=row20 a b c := by
    change (rows.getD (base+20) []).take 5=
      (step 19 ((rows.getD (base+19) []).take 5) c.val).take 5 at e19
    simpa only [q19,row20] using e19
  obtain ⟨d,da,e20⟩ := caps_forward_prefix width rows hc base hb
    20 (by decide) 5 (by decide) hw 4 (by decide)
  have dcut : d.val=highCarryAt (rows.getD (base+20) [])
      (scalarCarry (base+20)) 5 := da
  have q21 : (rows.getD (base+21) []).take 4=row21 a b c d := by
    change (rows.getD (base+21) []).take 4=
      (step 20 ((rows.getD (base+20) []).take 5) d.val).take 4 at e20
    simpa only [q20,row21] using e20
  have checked := seventeen_trace a b c d
  have triple : (rows.getD (base+21) []).take 3=[9,5,13] := by
    have h := congrArg (fun q : List Nat => q.take 3) q21
    simpa only [List.take_take] using h.trans checked.1
  have upper := caps_phase21_thirteen_fourth_upper
    width rows hc base hb (Nat.le_trans (by decide) hw) triple
  have value21 : (rows.getD (base+21) []).getD 3 0=(row21 a b c d).getD 3 0 :=
    take_value _ _ 4 3 (by decide) q21
  rw [value21] at upper
  obtain ⟨a1,c1,fixed18,fixed19,fixed20,fixed21⟩ := checked.2 upper
  exact ⟨b,d,bcut,dcut,acut.symm.trans a1,ccut.symm.trans c1,
    q18.trans fixed18,q19.trans fixed19,q20.trans fixed20,q21.trans fixed21⟩

theorem caps_phase17_six_eight_seventeen_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 6≤width)
    (q17 : (rows.getD (base+17) []).take 5=[10,7,6,8,17]) : False := by
  obtain ⟨_b,_d,_ba,_da,_cut17,_cut19,_q18,_q19,q20,q21⟩ :=
    caps_phase17_six_eight_seventeen_profile
      width rows hc base hb (Nat.le_trans (by decide) hw) q17
  exact caps_phase20_ten_phase21_four_excluded width rows hc base hb hw q20 q21

#print axioms moving_zero_input
#print axioms seventeen_trace
#print axioms caps_phase20_ten_phase21_four_excluded
#print axioms caps_phase17_six_eight_seventeen_profile
#print axioms caps_phase17_six_eight_seventeen_excluded
end W20ScalarT240.Terminal20TenFourExcluded
