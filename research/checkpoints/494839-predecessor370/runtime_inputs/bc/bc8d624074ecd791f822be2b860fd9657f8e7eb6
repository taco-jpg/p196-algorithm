import P196.W20ScalarT240.Terminal25ZeroSixthAlgebra
import P196.W20ScalarT240.Terminal25TenZeroReturn

namespace W20ScalarT240.Terminal25ZeroSixth
open ExceptionalPrefix ColumnNormalization Terminal76Boundary ActualPrefixForward
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem actual_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (t : Nat) (ht : t<240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) [])=true := by
  simp only [capsB,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact List.all_eq_true.mp hc.2 t (List.mem_range.mpr ht)

private theorem phase_lt (base t : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (ht : t≤28) : base+t<240 := by omega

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

private theorem take_getD (q : List Nat) (n i : Nat) (hi : i<n) :
    (q.take n).getD i 0=q.getD i 0 := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte]

private theorem fifth_quotient (q : List Nat) (s a : Nat)
    (hn : 5<q.length) (ha : a=highCarryAt q s 6) :
    highCarryAt q s 5=((q.take 6).getD 5 0+a)/10 := by
  have rec := highCarryAt_eq q s 5 hn
  rw [←ha] at rec
  rw [take_getD q 6 5 (by decide)]
  exact rec

private theorem zero_last_bounds (a c : Fin 2) :
    6≤6+2*a.val+c.val ∧ 6+2*a.val+c.val≤9 := by
  have ab := a.isLt
  have cb := c.isLt
  omega

/-- Every field refers to the same original caps rows and base. In particular,
the inherited phase33 and phase35 cuts are not independently selected. -/
structure ReturnProfile (rows : List (List Nat)) (base : Nat)
    (x : Fin 19) (a b c d : Fin 2) : Prop where
  prior : Terminal25TenZeroReturn.ZeroReturnProfile rows base
  xval : x.val=(rows.getD (base+25) []).getD 5 0
  acut : a.val=highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 6
  bcut : b.val=highCarryAt (rows.getD (base+26) []) (scalarCarry (base+26)) 6
  ccut : c.val=highCarryAt (rows.getD (base+27) []) (scalarCarry (base+27)) 6
  dcut : d.val=highCarryAt (rows.getD (base+28) []) (scalarCarry (base+28)) 6
  xcases : x.val=0 ∨ x.val=9
  q25 : (rows.getD (base+25) []).take 6=[8,12,10,1,0,x.val]
  q26 : (rows.getD (base+26) []).take 6=six26 x.val a
  q27 : (rows.getD (base+27) []).take 6=six27 x.val a b
  q28 : (rows.getD (base+28) []).take 6=six28 x.val a b c
  q29 : (rows.getD (base+29) []).take 5=five29 x.val a b c d
  quotient25 : highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 5=
    (x.val+a.val)/10
  quotient26 : highCarryAt (rows.getD (base+26) []) (scalarCarry (base+26)) 5=
    (((rows.getD (base+26) []).take 6).getD 5 0+b.val)/10
  quotient27 : highCarryAt (rows.getD (base+27) []) (scalarCarry (base+27)) 5=
    (((rows.getD (base+27) []).take 6).getD 5 0+c.val)/10
  quotient28 : highCarryAt (rows.getD (base+28) []) (scalarCarry (base+28)) 5=
    (((rows.getD (base+28) []).take 6).getD 5 0+d.val)/10
  selected : Rows x.val a.val b.val c.val d.val
    ((rows.getD (base+26) []).take 6)
    ((rows.getD (base+27) []).take 6)
    ((rows.getD (base+28) []).take 6)
    ((rows.getD (base+29) []).take 5)

theorem caps_phase25_zero_sixth_return_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 6≤width)
    (hpref : (rows.getD (base+25) []).take 5=[8,12,10,1,0])
    (hx : (rows.getD (base+25) []).getD 5 0=0 ∨
      (rows.getD (base+25) []).getD 5 0=9) :
    ∃ x : Fin 19, ∃ a b c d : Fin 2, ReturnProfile rows base x a b c d := by
  have hw5 : 5≤width := Nat.le_trans (by decide : 5≤6) hw
  have prior := Terminal25TenZeroReturn.caps_phase25_ten_one_zero_return
    width rows hc base hb hw5 hpref
  have ports25 := edge_ports width (base+25) _ _
    (actual_edge width rows hc _ (phase_lt base 25 hb (by decide)))
  have lt5 : 5<width := Nat.lt_of_lt_of_le (by decide : 5<6) hw
  let x0 := (rows.getD (base+25) []).getD 5 0
  have q25six0 : (rows.getD (base+25) []).take 6=[8,12,10,1,0,x0] := by
    calc
      _ = (rows.getD (base+25) []).take 5 ++ [x0] :=
        take_succ_getD _ 5 (by rw [ports25.1]; exact lt5)
      _ = [8,12,10,1,0,x0] := congrArg (fun s : List Nat => s ++ [x0]) hpref
  have xb : x0≤18 := ports25.2.2.1 x0
    (List.mem_of_mem_take (by rw [q25six0]; simp))
  let x : Fin 19 := ⟨x0,Nat.lt_succ_of_le xb⟩
  have xval : x.val=(rows.getD (base+25) []).getD 5 0 := rfl
  have xcases : x.val=0 ∨ x.val=9 := by simpa only [xval] using hx
  have q25 : (rows.getD (base+25) []).take 6=[8,12,10,1,0,x.val] := q25six0
  obtain ⟨a,aa,e25⟩ := caps_forward_prefix width rows hc base hb
    25 (by decide) 6 (by decide) hw 6 (by decide)
  have acut : a.val=highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 6 := aa
  have q26 : (rows.getD (base+26) []).take 6=six26 x.val a := by
    change (rows.getD (base+26) []).take 6=
      (step 25 ((rows.getD (base+25) []).take 6) a.val).take 6 at e25
    simpa only [q25,six26] using e25
  obtain ⟨b,ba,e26⟩ := caps_forward_prefix width rows hc base hb
    26 (by decide) 6 (by decide) hw 6 (by decide)
  have bcut : b.val=highCarryAt (rows.getD (base+26) []) (scalarCarry (base+26)) 6 := ba
  have q27 : (rows.getD (base+27) []).take 6=six27 x.val a b := by
    change (rows.getD (base+27) []).take 6=
      (step 26 ((rows.getD (base+26) []).take 6) b.val).take 6 at e26
    simpa only [q26,six27] using e26
  obtain ⟨c,ca,e27⟩ := caps_forward_prefix width rows hc base hb
    27 (by decide) 6 (by decide) hw 6 (by decide)
  have ccut : c.val=highCarryAt (rows.getD (base+27) []) (scalarCarry (base+27)) 6 := ca
  have q28 : (rows.getD (base+28) []).take 6=six28 x.val a b c := by
    change (rows.getD (base+28) []).take 6=
      (step 27 ((rows.getD (base+27) []).take 6) c.val).take 6 at e27
    simpa only [q27,six28] using e27
  obtain ⟨d,da,e28⟩ := caps_forward_prefix width rows hc base hb
    28 (by decide) 6 (by decide) hw 5 (by decide)
  have dcut : d.val=highCarryAt (rows.getD (base+28) []) (scalarCarry (base+28)) 6 := da
  have q29 : (rows.getD (base+29) []).take 5=five29 x.val a b c d := by
    change (rows.getD (base+29) []).take 5=
      (step 28 ((rows.getD (base+28) []).take 6) d.val).take 5 at e28
    simpa only [q28,five29] using e28
  have quotient25 := highCarryAt_eq (rows.getD (base+25) [])
    (scalarCarry (base+25)) 5 (by rw [ports25.1]; exact lt5)
  rw [←xval,←acut] at quotient25
  have ports26 := edge_ports width (base+26) _ _
    (actual_edge width rows hc _ (phase_lt base 26 hb (by decide)))
  have ports27 := edge_ports width (base+27) _ _
    (actual_edge width rows hc _ (phase_lt base 27 hb (by decide)))
  have ports28 := edge_ports width (base+28) _ _
    (actual_edge width rows hc _ (phase_lt base 28 hb (by decide)))
  have quotient26 := fifth_quotient (rows.getD (base+26) [])
    (scalarCarry (base+26)) b.val (by rw [ports26.1]; exact lt5) bcut
  have quotient27 := fifth_quotient (rows.getD (base+27) [])
    (scalarCarry (base+27)) c.val (by rw [ports27.1]; exact lt5) ccut
  have quotient28 := fifth_quotient (rows.getD (base+28) [])
    (scalarCarry (base+28)) d.val (by rw [ports28.1]; exact lt5) dcut
  have selected : Rows x.val a.val b.val c.val d.val
      ((rows.getD (base+26) []).take 6)
      ((rows.getD (base+27) []).take 6)
      ((rows.getD (base+28) []).take 6)
      ((rows.getD (base+29) []).take 5) := by
    simpa only [q26,q27,q28,q29] using rows_certificate x.val a b c d xcases
  refine ⟨x,a,b,c,d,?_⟩
  exact {
    prior := prior
    xval := xval
    acut := acut
    bcut := bcut
    ccut := ccut
    dcut := dcut
    xcases := xcases
    q25 := q25
    q26 := q26
    q27 := q27
    q28 := q28
    q29 := q29
    quotient25 := quotient25
    quotient26 := quotient26
    quotient27 := quotient27
    quotient28 := quotient28
    selected := selected }

theorem caps_phase25_zero_sixth_fourth_cover
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 6≤width)
    (hpref : (rows.getD (base+25) []).take 5=[8,12,10,1,0])
    (hx : (rows.getD (base+25) []).getD 5 0=0 ∨
      (rows.getD (base+25) []).getD 5 0=9) :
    (rows.getD (base+29) []).getD 3 0=14 ∨
      (rows.getD (base+29) []).getD 3 0=15 ∨
      (rows.getD (base+29) []).getD 3 0=17 := by
  obtain ⟨x,a,b,c,d,p⟩ :=
    caps_phase25_zero_sixth_return_profile width rows hc base hb hw hpref hx
  have out := fourth_values _ _ _ _ _ _ _ _ _ p.selected
  simpa only [take_getD (rows.getD (base+29) []) 5 3 (by decide)] using out

theorem caps_phase25_zero_sixth_zero_future
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 6≤width)
    (hpref : (rows.getD (base+25) []).take 5=[8,12,10,1,0])
    (hx : (rows.getD (base+25) []).getD 5 0=0) :
    Terminal25TenZeroReturn.ZeroReturnProfile rows base ∧
    (rows.getD (base+29) []).take 4=[17,11,12,14] ∧
    6≤(rows.getD (base+29) []).getD 4 0 ∧
    (rows.getD (base+29) []).getD 4 0≤9 ∧
    highCarryAt (rows.getD (base+28) []) (scalarCarry (base+28)) 5=0 := by
  obtain ⟨x,a,b,c,d,p⟩ :=
    caps_phase25_zero_sixth_return_profile width rows hc base hb hw hpref (Or.inl hx)
  have zero : x.val=0 := p.xval.trans hx
  have future := zero_return _ _ _ _ _ _ _ _ _ p.selected zero
  have q29four : (rows.getD (base+29) []).take 4=[17,11,12,14] := by
    have crop := congrArg (List.take 4) future.1
    simpa only [List.take_take] using crop
  have value : (rows.getD (base+29) []).getD 4 0=6+2*a.val+c.val :=
    take_value _ _ 5 4 (by decide) future.1
  have bounds := zero_last_bounds a c
  refine ⟨p.prior,q29four,?_,?_,p.quotient28.trans future.2⟩
  · rw [value]
    exact bounds.1
  · rw [value]
    exact bounds.2

#print axioms caps_phase25_zero_sixth_return_profile
#print axioms caps_phase25_zero_sixth_fourth_cover
#print axioms caps_phase25_zero_sixth_zero_future
end W20ScalarT240.Terminal25ZeroSixth
