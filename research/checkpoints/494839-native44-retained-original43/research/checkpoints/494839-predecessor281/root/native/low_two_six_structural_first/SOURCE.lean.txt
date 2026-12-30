import P196.W20ScalarT240.Terminal13LowTwoSixSixthAlgebra
import P196.W20ScalarT240.Terminal13LowFourthThreeExcluded

/-! SAME-row sixth inverse and high dead-end attachment at nonadvancing14.
The width6 endpoint is handled by the actual normalization exits. -/
namespace W20ScalarT240.Terminal13LowTwoSixSixth
open ExceptionalPrefix Terminal76Boundary ActualPrefixForward ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem actual_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (t : Nat) (ht : t<240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) [])=true := by
  simp only [capsB,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact List.all_eq_true.mp hc.2 t (List.mem_range.mpr ht)

private theorem take_getD (q : List Nat) (n i : Nat) (hi : i<n) :
    (q.take n).getD i 0=q.getD i 0 := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte]

private theorem take_six_from_five (q : List Nat) (hq : 6≤q.length) :
    q.take 6=q.take 5 ++ [q.getD 5 0] := by
  cases q with
  | nil => simp at hq
  | cons a q =>
    cases q with
    | nil => simp at hq
    | cons b q =>
      cases q with
      | nil => simp at hq
      | cons c q =>
        cases q with
        | nil => simp at hq
        | cons d q =>
          cases q with
          | nil => simp at hq
          | cons e q =>
            cases q with
            | nil => simp at hq
            | cons f q => rfl

private theorem take_seven_from_six (q : List Nat) (hq : 7≤q.length) :
    q.take 7=q.take 6 ++ [q.getD 6 0] := by
  cases q with
  | nil => simp at hq
  | cons a q =>
    cases q with
    | nil => simp at hq
    | cons b q =>
      cases q with
      | nil => simp at hq
      | cons c q =>
        cases q with
        | nil => simp at hq
        | cons d q =>
          cases q with
          | nil => simp at hq
          | cons e q =>
            cases q with
            | nil => simp at hq
            | cons f q =>
              cases q with
              | nil => simp at hq
              | cons g q => rfl

private theorem getD_bound (q : List Nat) :
    (∀ x ∈ q,x≤18) → ∀ i,q.getD i 0≤18 := by
  induction q with
  | nil => intro _ i; simp
  | cons x q ih =>
      intro hq i
      cases i with
      | zero => exact hq x (by simp)
      | succ i => exact ih (fun y hy => hq y (by simp [hy])) i

private theorem base_phase_lt (base phase : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (hp : phase≤17) :
    base+phase<240 := by omega

private theorem seven_of_six_ne (width : Nat)
    (hw : 6≤width) (hne : width≠6) : 7≤width := by omega

private theorem other_two_six (v j : Nat) (hj : j<2)
    (hv : v=1 ∨ v=3 ∨ v=4 ∨ v=7 ∨ v=8 ∨ v=12 ∨ v=13 ∨ v=17)
    (vj : v=2+4*j) : False := by omega

private theorem two_index (v j : Nat) (hv : v=2) (vj : v=2+4*j) :
    j=0 := by omega

private theorem six_index (v j : Nat) (hv : v=6) (vj : v=2+4*j) :
    j=1 := by omega

private theorem six_of_index_one (v j : Nat) (vj : v=2+4*j) (hj : j=1) :
    v=6 := by omega

private theorem six_value_conflict (v : Nat) (hs : v=6)
    (hv : v=1 ∨ v=2 ∨ v=3 ∨ v=4 ∨ v=7 ∨ v=8 ∨ v=12 ∨ v=13 ∨ v=17) :
    False := by omega

private theorem prefix_value (q r : List Nat) (n i : Nat) (hi : i<n)
    (h : q.take n=r) : q.getD i 0=r.getD i 0 := by
  have hv : (q.take n).getD i 0=r.getD i 0 :=
    congrArg (fun u : List Nat => u.getD i 0) h
  rw [take_getD q n i hi] at hv
  exact hv

private theorem carry_gate (q : List Nat) (input i oldCut newCut value : Nat)
    (hi : i<q.length)
    (hold : highCarryAt q input i=oldCut)
    (hnext : highCarryAt q input (i+1)=newCut)
    (hvalue : q.getD i 0=value) :
    (value+newCut)/10=oldCut := by
  have h := highCarryAt_eq q input i hi
  rw [hold,hnext,hvalue] at h
  exact h.symm

private theorem exits_zero_one (q : List Nat) (left stock : Nat)
    (hlow : lowCarryAt q left 6=0)
    (hhigh : highCarryAt q stock 6=1)
    (hloExit : lowCarryAt q left 6=stock)
    (hhiExit : highCarryAt q stock 6=stock) : False := by
  have impossible : (0 : Nat)=1 :=
    hlow.symm.trans (hloExit.trans (hhiExit.symm.trans hhigh))
  cases impossible

private theorem retained_two_six (j : Fin 2) (k v a b c d e : Nat)
    (q14 q15 q16 q17 : List Nat)
    (p : Terminal13LowFifth.Profile k v a b c d e q14 q15 q16 q17)
    (vj : v=2+4*j.val) (four : q17.getD 3 0=4) :
    k=0 ∧ a=j.val ∧ c=0 ∧ e=0 := by
  have jbound : j.val<2 := j.isLt
  rcases p with p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p
  · have hv : v=1 := p.2.1
    exact False.elim (other_two_six v j.val jbound (Or.inl hv) vj)
  · rcases p with ⟨hk,hv,ha,hc,he,_,_,_,_⟩
    have hj : j.val=0 := two_index v j.val hv vj
    exact ⟨hk,ha.trans hj.symm,hc,he⟩
  · have hv : v=3 := p.2.1
    exact False.elim (other_two_six v j.val jbound (Or.inr (Or.inl hv)) vj)
  · have hv : v=3 := p.2.1
    exact False.elim (other_two_six v j.val jbound (Or.inr (Or.inl hv)) vj)
  · have hv : v=4 := p.2.1
    exact False.elim (other_two_six v j.val jbound (Or.inr (Or.inr (Or.inl hv))) vj)
  · have hv : v=4 := p.2.1
    exact False.elim (other_two_six v j.val jbound (Or.inr (Or.inr (Or.inl hv))) vj)
  · rcases p with ⟨_,_,_,_,_,_,_,_,hq⟩
    rw [hq] at four
    change (3 : Nat)=4 at four
    cases four
  · rcases p with ⟨hk,hv,ha,hc,he,_,_,_,_⟩
    have hj : j.val=1 := six_index v j.val hv vj
    exact ⟨hk,ha.trans hj.symm,hc,he⟩
  · have hv : v=7 := p.2.1
    exact False.elim (other_two_six v j.val jbound (Or.inr (Or.inr (Or.inr (Or.inl hv)))) vj)
  · have hv : v=7 := p.2.1
    exact False.elim (other_two_six v j.val jbound (Or.inr (Or.inr (Or.inr (Or.inl hv)))) vj)
  · have hv : v=8 := p.2.1
    exact False.elim (other_two_six v j.val jbound (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hv))))) vj)
  · have hv : v=8 := p.2.1
    exact False.elim (other_two_six v j.val jbound (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hv))))) vj)
  · have hv : v=12 := p.2.1
    exact False.elim (other_two_six v j.val jbound (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hv)))))) vj)
  · have hv : v=13 := p.2.1
    exact False.elim (other_two_six v j.val jbound (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hv))))))) vj)
  · have hv : v=17 := p.2.1
    exact False.elim (other_two_six v j.val jbound (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hv))))))) vj)
  · have hv : v=17 := p.2.1
    exact False.elim (other_two_six v j.val jbound (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hv))))))) vj)

private theorem caps_two_six_inputs
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 5≤width)
    (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (j : Fin 2) (hfifth : (rows.getD (base+13) []).getD 4 0=2+4*j.val)
    (four : (rows.getD (base+17) []).getD 3 0=4) :
    (rows.getD (base+13) []).take 5=[8,6,6,8,2+4*j.val] ∧
    highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 5=j.val ∧
    highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 5=0 ∧
    highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 4=0 := by
  obtain ⟨k,v,a,b,c,d,e,_ka,vv,aa,_ba,ca,_da,ea,q13,p⟩ :=
    Terminal13LowFifth.caps_phase13_low_fifth_profile width rows hc base hb hw k11 hentry
  have vj : v.val=2+4*j.val := vv.trans hfifth
  have four' : ((rows.getD (base+17) []).take 4).getD 3 0=4 := by
    rw [take_getD _ 4 3 (by decide)]
    exact four
  have selected := retained_two_six j k.val v.val a.val b.val c.val d.val e.val
    _ _ _ _ p vj four'
  refine ⟨?_,aa.symm.trans selected.2.1,ca.symm.trans selected.2.2.1,
    ea.symm.trans selected.2.2.2⟩
  simpa only [vj] using q13

def ActualProfile (rows : List (List Nat)) (base : Nat)
    (j : Fin 2) (x : Fin 19) (a b c d e : Fin 2) : Prop :=
  x.val=(rows.getD (base+13) []).getD 5 0 ∧
  a.val=highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6 ∧
  b.val=highCarryAt (rows.getD (base+14) []) (scalarCarry (base+14)) 6 ∧
  c.val=highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 6 ∧
  d.val=highCarryAt (rows.getD (base+16) []) (scalarCarry (base+16)) 6 ∧
  e.val=highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 5 ∧
  (rows.getD (base+13) []).take 6=[8,6,6,8,2+4*j.val,x.val] ∧
  (rows.getD (base+14) []).take 6=row14 j x a ∧
  (rows.getD (base+15) []).take 6=row15 j x a b ∧
  (rows.getD (base+16) []).take 6=row16 j x a b c ∧
  (rows.getD (base+17) []).take 5=row17 j x a b c d ∧
  (x.val+a.val)/10=j.val ∧
  ((row15 j x a b).getD 5 0+c.val)/10=0 ∧
  ((row17 j x a b c d).getD 4 0+e.val)/10=0 ∧
  SixthCover j.val x.val a.val

theorem caps_low11_two_six_sixth_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (j : Fin 2) (hfifth : (rows.getD (base+13) []).getD 4 0=2+4*j.val)
    (four : (rows.getD (base+17) []).getD 3 0=4) :
    ∃ x : Fin 19, ∃ a b c d e : Fin 2, ActualProfile rows base j x a b c d e := by
  have hw := Terminal11LowWidthBoundary.caps_low11_width_six width rows hc base hb k11 hentry
  have inputs := caps_two_six_inputs width rows hc base hb
    (Nat.le_trans (by decide) hw) k11 hentry j hfifth four
  have ports13 := edge_ports width (base+13) _ _
    (actual_edge width rows hc (base+13) (base_phase_lt base 13 hb (by decide)))
  have ports15 := edge_ports width (base+15) _ _
    (actual_edge width rows hc (base+15) (base_phase_lt base 15 hb (by decide)))
  have ports17 := edge_ports width (base+17) _ _
    (actual_edge width rows hc (base+17) (base_phase_lt base 17 hb (by decide)))
  let x := (rows.getD (base+13) []).getD 5 0
  have xb : x≤18 := getD_bound _ ports13.2.2.1 5
  let X : Fin 19 := ⟨x,Nat.lt_succ_of_le xb⟩
  have q13 : (rows.getD (base+13) []).take 6=[8,6,6,8,2+4*j.val,X.val] := by
    rw [take_six_from_five _ (by rw [ports13.1]; exact hw),inputs.1]
    rfl
  obtain ⟨a,aa,e13⟩ := caps_forward_prefix width rows hc base hb
    13 (by decide) 6 (by decide) hw 6 (by decide)
  have acut : a.val=highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6 := aa
  have q14 : (rows.getD (base+14) []).take 6=row14 j X a := by
    change (rows.getD (base+14) []).take 6=
      (step 13 ((rows.getD (base+13) []).take 6) a.val).take 6 at e13
    rw [q13] at e13
    exact e13
  obtain ⟨b,ba,e14⟩ := caps_forward_prefix width rows hc base hb
    14 (by decide) 6 (by decide) hw 6 (by decide)
  have bcut : b.val=highCarryAt (rows.getD (base+14) []) (scalarCarry (base+14)) 6 := ba
  have q15 : (rows.getD (base+15) []).take 6=row15 j X a b := by
    change (rows.getD (base+15) []).take 6=
      (step 14 ((rows.getD (base+14) []).take 6) b.val).take 6 at e14
    rw [q14] at e14
    exact e14
  obtain ⟨c,ca,e15⟩ := caps_forward_prefix width rows hc base hb
    15 (by decide) 6 (by decide) hw 6 (by decide)
  have ccut : c.val=highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 6 := ca
  have q16 : (rows.getD (base+16) []).take 6=row16 j X a b c := by
    change (rows.getD (base+16) []).take 6=
      (step 15 ((rows.getD (base+15) []).take 6) c.val).take 6 at e15
    rw [q15] at e15
    exact e15
  obtain ⟨d,da,e16⟩ := caps_forward_prefix width rows hc base hb
    16 (by decide) 6 (by decide) hw 5 (by decide)
  have dcut : d.val=highCarryAt (rows.getD (base+16) []) (scalarCarry (base+16)) 6 := da
  have q17 : (rows.getD (base+17) []).take 5=row17 j X a b c d := by
    change (rows.getD (base+17) []).take 5=
      (step 16 ((rows.getD (base+16) []).take 6) d.val).take 5 at e16
    rw [q16] at e16
    exact e16
  let e0 := highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 5
  have eb : e0≤1 := ports17.2.2.2.2.1 5
  let E : Fin 2 := ⟨e0,Nat.lt_succ_of_le eb⟩
  have ecut : E.val=highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 5 := rfl
  have gate13 : (X.val+a.val)/10=j.val :=
    carry_gate (rows.getD (base+13) []) (scalarCarry (base+13)) 5 j.val a.val X.val
      (by rw [ports13.1]; exact Nat.lt_of_lt_of_le (by decide) hw)
      inputs.2.1 acut.symm rfl
  have gate15 : ((row15 j X a b).getD 5 0+c.val)/10=0 :=
    carry_gate (rows.getD (base+15) []) (scalarCarry (base+15)) 5 0 c.val _
      (by rw [ports15.1]; exact Nat.lt_of_lt_of_le (by decide) hw)
      inputs.2.2.1 ccut.symm (prefix_value _ _ 6 5 (by decide) q15)
  have gate17 : ((row17 j X a b c d).getD 4 0+E.val)/10=0 :=
    carry_gate (rows.getD (base+17) []) (scalarCarry (base+17)) 4 0 E.val _
      (by rw [ports17.1]; exact Nat.lt_of_lt_of_le (by decide) hw)
      inputs.2.2.2 ecut.symm (prefix_value _ _ 5 4 (by decide) q17)
  refine ⟨X,a,b,c,d,E,rfl,acut,bcut,ccut,dcut,ecut,q13,q14,q15,q16,q17,
    gate13,gate15,gate17,?_⟩
  exact certificate j X a b c d E gate13 gate15 gate17

private theorem caps_nine_high_tail
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 6≤width)
    (literal13 : (rows.getD (base+13) []).take 6=[8,6,6,8,6,9])
    (literal14 : (rows.getD (base+14) []).take 6=[17,12,12,16,13,9])
    (high13 : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=1)
    (high14 : highCarryAt (rows.getD (base+14) []) (scalarCarry (base+14)) 6=1)
    (high15 : highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 6=1) : False := by
  have ports13 := edge_ports width (base+13) _ _
    (actual_edge width rows hc (base+13) (base_phase_lt base 13 hb (by decide)))
  have ports14 := edge_ports width (base+14) _ _
    (actual_edge width rows hc (base+14) (base_phase_lt base 14 hb (by decide)))
  have ports15 := edge_ports width (base+15) _ _
    (actual_edge width rows hc (base+15) (base_phase_lt base 15 hb (by decide)))
  have low13 : lowCarryAt (rows.getD (base+13) []) (leftLow (base+13) (cut (base+13))) 6=0 := by
    unfold lowCarryAt
    rw [literal13]
    rcases hb with rfl | rfl | rfl <;> decide
  by_cases hw6 : width=6
  · rcases ports13 with ⟨_len13,_len14,_bound13,_low13,_high13,_zero13,loExit,_start13,hiExit⟩
    rw [hw6] at loExit hiExit
    exact exits_zero_one (rows.getD (base+13) [])
      (leftLow (base+13) (cut (base+13))) (scalarCarry (base+13))
      low13 high13 loExit hiExit
  · have hw7 : 7≤width := seven_of_six_ne width hw hw6
    let x7 := (rows.getD (base+13) []).getD 6 0
    let y7 := (rows.getD (base+14) []).getD 6 0
    let z7 := (rows.getD (base+15) []).getD 6 0
    have q13seven : (rows.getD (base+13) []).take 7=[8,6,6,8,6,9,x7] := by
      rw [take_seven_from_six _ (by rw [ports13.1]; exact hw7),literal13]
      rfl
    have q14seven : (rows.getD (base+14) []).take 7=[17,12,12,16,13,9,y7] := by
      rw [take_seven_from_six _ (by rw [ports14.1]; exact hw7),literal14]
      rfl
    obtain ⟨A,aa7,e13⟩ := caps_forward_prefix width rows hc base hb
      13 (by decide) 7 (by decide) hw7 7 (by decide)
    have Acut : A.val=highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 7 := aa7
    change (rows.getD (base+14) []).take 7=
      (step 13 ((rows.getD (base+13) []).take 7) A.val).take 7 at e13
    have ab : y7=x7%10+(x7+A.val)%10 := by
      have h : ((rows.getD (base+14) []).take 7).getD 6 0=
          ((step 13 ((rows.getD (base+13) []).take 7) A.val).take 7).getD 6 0 :=
        congrArg (fun q : List Nat => q.getD 6 0) e13
      rw [take_getD (rows.getD (base+14) []) 7 6 (by decide),
        take_getD (step 13 ((rows.getD (base+13) []).take 7) A.val) 7 6 (by decide),
        q13seven,step13_seventh] at h
      exact h
    have ga : (x7+A.val)/10=1 :=
      carry_gate (rows.getD (base+13) []) (scalarCarry (base+13)) 6 1 A.val x7
        (by rw [ports13.1]; exact Nat.lt_of_lt_of_le (by decide) hw7)
        high13 Acut.symm rfl
    obtain ⟨B,ba7,e14⟩ := caps_forward_prefix width rows hc base hb
      14 (by decide) 7 (by decide) hw7 7 (by decide)
    have Bcut : B.val=highCarryAt (rows.getD (base+14) []) (scalarCarry (base+14)) 7 := ba7
    have gb : (y7+B.val)/10=1 :=
      carry_gate (rows.getD (base+14) []) (scalarCarry (base+14)) 6 1 B.val y7
        (by rw [ports14.1]; exact Nat.lt_of_lt_of_le (by decide) hw7)
        high14 Bcut.symm rfl
    change (rows.getD (base+15) []).take 7=
      (step 14 ((rows.getD (base+14) []).take 7) B.val).take 7 at e14
    have bc : z7=(y7+1)%10 := by
      have h : ((rows.getD (base+15) []).take 7).getD 6 0=
          ((step 14 ((rows.getD (base+14) []).take 7) B.val).take 7).getD 6 0 :=
        congrArg (fun q : List Nat => q.getD 6 0) e14
      rw [take_getD (rows.getD (base+15) []) 7 6 (by decide),
        take_getD (step 14 ((rows.getD (base+14) []).take 7) B.val) 7 6 (by decide),
        q14seven,step14_seventh] at h
      simpa only [gb] using h
    let c7 := highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 7
    have c7b : c7≤1 := ports15.2.2.2.2.1 7
    let C : Fin 2 := ⟨c7,Nat.lt_succ_of_le c7b⟩
    have Ccut : C.val=highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 7 := rfl
    have gc : (z7+C.val)/10=1 :=
      carry_gate (rows.getD (base+15) []) (scalarCarry (base+15)) 6 1 C.val z7
        (by rw [ports15.1]; exact Nat.lt_of_lt_of_le (by decide) hw7)
        high15 Ccut.symm rfl
    exact high_next_impossible x7 y7 z7 A.val B.val C.val
      (getD_bound _ ports13.2.2.1 6) (getD_bound _ ports14.2.2.1 6) (getD_bound _ ports15.2.2.1 6)
      (Nat.le_of_lt_succ A.isLt) (Nat.le_of_lt_succ B.isLt) (Nat.le_of_lt_succ C.isLt)
      ga ab gb bc gc

private theorem caps_six_nine_at_four
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=6)
    (hsixth : (rows.getD (base+13) []).getD 5 0=9)
    (four : (rows.getD (base+17) []).getD 3 0=4) : False := by
  have hw := Terminal11LowWidthBoundary.caps_low11_width_six width rows hc base hb k11 hentry
  obtain ⟨x,a,b,c,d,e,p⟩ :=
    caps_low11_two_six_sixth_profile width rows hc base hb k11 hentry 1 hfifth four
  rcases p with ⟨xx,acut,bcut,ccut,_dcut,_ecut,q13,q14,q15,_q16,_q17,
    gate13,gate15,gate17,_cover⟩
  have xe : x=9 := Fin.ext (xx.trans hsixth)
  have entry := nine_entry a b c d e
    (by simpa only [xe] using gate13)
    (by simpa only [xe] using gate15)
    (by simpa only [xe] using gate17)
  have high13 : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=1 :=
    acut.symm.trans entry.1
  have high14 : highCarryAt (rows.getD (base+14) []) (scalarCarry (base+14)) 6=1 :=
    bcut.symm.trans entry.2.1
  have high15 : highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 6=1 :=
    ccut.symm.trans entry.2.2.1
  have literal13 : (rows.getD (base+13) []).take 6=[8,6,6,8,6,9] := by
    simpa only [xe] using q13
  have literal14 : (rows.getD (base+14) []).take 6=[17,12,12,16,13,9] := by
    have h : (rows.getD (base+14) []).take 6=row14 1 9 a := by
      simpa only [xe] using q14
    exact h.trans entry.2.2.2.1
  exact caps_nine_high_tail width rows hc base hb hw
    literal13 literal14 high13 high14 high15

private theorem retained_six_fourth (k v a b c d e : Nat)
    (q14 q15 q16 q17 : List Nat)
    (p : Terminal13LowFifth.Profile k v a b c d e q14 q15 q16 q17)
    (six : v=6) : q17.getD 3 0=3 ∨ q17.getD 3 0=4 := by
  rcases p with p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p
  · have hv : v=1 := p.2.1
    exact False.elim (six_value_conflict v six (Or.inl hv))
  · have hv : v=2 := p.2.1
    exact False.elim (six_value_conflict v six (Or.inr (Or.inl hv)))
  · have hv : v=3 := p.2.1
    exact False.elim (six_value_conflict v six (Or.inr (Or.inr (Or.inl hv))))
  · have hv : v=3 := p.2.1
    exact False.elim (six_value_conflict v six (Or.inr (Or.inr (Or.inl hv))))
  · have hv : v=4 := p.2.1
    exact False.elim (six_value_conflict v six (Or.inr (Or.inr (Or.inr (Or.inl hv)))))
  · have hv : v=4 := p.2.1
    exact False.elim (six_value_conflict v six (Or.inr (Or.inr (Or.inr (Or.inl hv)))))
  · rcases p with ⟨_,_,_,_,_,_,_,_,hq⟩
    left
    rw [hq]
    rfl
  · rcases p with ⟨_,_,_,_,_,_,_,_,hq⟩
    right
    rw [hq]
    rfl
  · have hv : v=7 := p.2.1
    exact False.elim (six_value_conflict v six (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hv))))))
  · have hv : v=7 := p.2.1
    exact False.elim (six_value_conflict v six (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hv))))))
  · have hv : v=8 := p.2.1
    exact False.elim (six_value_conflict v six (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hv)))))))
  · have hv : v=8 := p.2.1
    exact False.elim (six_value_conflict v six (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hv)))))))
  · have hv : v=12 := p.2.1
    exact False.elim (six_value_conflict v six (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hv))))))))
  · have hv : v=13 := p.2.1
    exact False.elim (six_value_conflict v six (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hv)))))))))
  · have hv : v=17 := p.2.1
    exact False.elim (six_value_conflict v six (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hv)))))))))
  · have hv : v=17 := p.2.1
    exact False.elim (six_value_conflict v six (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hv)))))))))

theorem caps_low11_low13_six_nine_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=6)
    (hsixth : (rows.getD (base+13) []).getD 5 0=9) : False := by
  have hw := Terminal11LowWidthBoundary.caps_low11_width_six width rows hc base hb k11 hentry
  obtain ⟨k,v,a,b,c,d,e,_ka,vv,_aa,_ba,_ca,_da,_ea,_q13,p⟩ :=
    Terminal13LowFifth.caps_phase13_low_fifth_profile width rows hc base hb
      (Nat.le_trans (by decide) hw) k11 hentry
  have alternatives := retained_six_fourth k.val v.val a.val b.val c.val d.val e.val
    _ _ _ _ p (vv.trans hfifth)
  rw [take_getD _ 4 3 (by decide)] at alternatives
  rcases alternatives with three | four
  · exact Terminal13LowFourthThree.caps_low11_phase17_fourth_three_excluded
      width rows hc base hb k11 hentry three
  · exact caps_six_nine_at_four width rows hc base hb k11 hentry hfifth hsixth four

def RefinedSixthCover (j x a : Nat) : Prop :=
  (j=0 ∧ ((x=0 ∧ a=0) ∨ (x=0 ∧ a=1) ∨
    (x=1 ∧ a=0) ∨ (x=1 ∧ a=1) ∨
    (x=5 ∧ a=0) ∨ (x=5 ∧ a=1) ∨ (x=6 ∧ a=0))) ∨
  (j=1 ∧ ((x=10 ∧ a=0) ∨ (x=10 ∧ a=1) ∨
    (x=11 ∧ a=0) ∨ (x=11 ∧ a=1) ∨ (x=14 ∧ a=1) ∨
    (x=15 ∧ a=0) ∨ (x=15 ∧ a=1) ∨ (x=16 ∧ a=0)))

private theorem cover_nine_index (j a : Nat) (h : SixthCover j 9 a) :
    j=1 := by
  unfold SixthCover at h
  omega

private theorem cover_remove_nine (j x a : Nat)
    (h : SixthCover j x a) (hne : x≠9) : RefinedSixthCover j x a := by
  unfold SixthCover at h
  unfold RefinedSixthCover
  rcases h with ⟨hj,low⟩ | ⟨hj,high⟩
  · exact Or.inl ⟨hj,low⟩
  · rcases high with bad | rest
    · exact False.elim (hne bad.1)
    · exact Or.inr ⟨hj,rest⟩

theorem caps_low11_two_six_refined_cover
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (j : Fin 2) (hfifth : (rows.getD (base+13) []).getD 4 0=2+4*j.val)
    (four : (rows.getD (base+17) []).getD 3 0=4) :
    RefinedSixthCover j.val ((rows.getD (base+13) []).getD 5 0)
      (highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6) := by
  obtain ⟨x,a,b,c,d,e,p⟩ :=
    caps_low11_two_six_sixth_profile width rows hc base hb k11 hentry j hfifth four
  rcases p with ⟨xx,aa,_ba,_ca,_da,_ea,_q13,_q14,_q15,_q16,_q17,
    _g13,_g15,_g17,cover⟩
  have actualCover : SixthCover j.val ((rows.getD (base+13) []).getD 5 0)
      (highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6) := by
    simpa only [xx,aa] using cover
  have notNine : (rows.getD (base+13) []).getD 5 0≠9 := by
    intro nine
    have jone : j.val=1 :=
      cover_nine_index j.val
        (highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6)
        (by simpa only [nine] using actualCover)
    have six : (rows.getD (base+13) []).getD 4 0=6 :=
      six_of_index_one _ j.val hfifth jone
    exact caps_low11_low13_six_nine_excluded width rows hc base hb k11 hentry six nine
  exact cover_remove_nine _ _ _ actualCover notNine

#print axioms caps_low11_two_six_sixth_profile
#print axioms caps_low11_low13_six_nine_excluded
#print axioms caps_low11_two_six_refined_cover
end W20ScalarT240.Terminal13LowTwoSixSixth
