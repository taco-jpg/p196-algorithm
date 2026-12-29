import P196.W20ScalarT240.Terminal21ThirteenNineExcluded

namespace W20ScalarT240.Terminal17SixteenHighSixth
open ExceptionalPrefix Terminal76Boundary ActualPrefixForward ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row18 (p a : Fin 2) : List Nat :=
  (step 17 [10,7,6,8,16,17+p.val] a.val).take 6
def row19 (p a b : Fin 2) : List Nat := (step 18 (row18 p a) b.val).take 6
def row20 (p a b c : Fin 2) : List Nat := (step 19 (row19 p a b) c.val).take 6
def row21 (p a b c d : Fin 2) : List Nat := (step 20 (row20 p a b c) d.val).take 5

theorem trace_certificate : ∀ p a b c d : Fin 2,
    row18 p a=[1,15,12,17,13,15+2*p.val+a.val] ∧
    row19 p a b=[6,7,9,11,12,10+2*p.val+a.val] ∧
    row20 p a b c=[12,15,9,3,6,1+4*p.val+2*a.val+c.val] ∧
    row21 p a b c d=[9,5,13,9,7+4*p.val+2*a.val+c.val] := by
  decide +kernel

private theorem phase_lt (base t : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (ht : t≤21) : base+t<240 := by omega

private theorem actual_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (t : Nat) (ht : t<240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) [])=true := by
  simp only [capsB,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact List.all_eq_true.mp hc.2 t (List.mem_range.mpr ht)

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

def ActualProfile (rows : List (List Nat)) (base : Nat) (p : Fin 2) : Prop :=
  ∃ a b c d : Fin 2,
    a.val=highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 6 ∧
    b.val=highCarryAt (rows.getD (base+18) []) (scalarCarry (base+18)) 6 ∧
    c.val=highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 6 ∧
    d.val=highCarryAt (rows.getD (base+20) []) (scalarCarry (base+20)) 6 ∧
    (rows.getD (base+18) []).take 6=[1,15,12,17,13,15+2*p.val+a.val] ∧
    (rows.getD (base+19) []).take 6=[6,7,9,11,12,10+2*p.val+a.val] ∧
    (rows.getD (base+20) []).take 6=[12,15,9,3,6,1+4*p.val+2*a.val+c.val] ∧
    (rows.getD (base+21) []).take 5=[9,5,13,9,7+4*p.val+2*a.val+c.val]

theorem caps_phase17_sixteen_high_sixth_return
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 6≤width) (p : Fin 2)
    (q17 : (rows.getD (base+17) []).take 6=[10,7,6,8,16,17+p.val]) :
    ActualProfile rows base p := by
  obtain ⟨a,aa,e17⟩ := caps_forward_prefix width rows hc base hb
    17 (by decide) 6 (by decide) hw 6 (by decide)
  have acut : a.val=highCarryAt (rows.getD (base+17) [])
      (scalarCarry (base+17)) 6 := aa
  have q18 : (rows.getD (base+18) []).take 6=row18 p a := by
    change (rows.getD (base+18) []).take 6=
      (step 17 ((rows.getD (base+17) []).take 6) a.val).take 6 at e17
    simpa only [q17,row18] using e17
  obtain ⟨b,ba,e18⟩ := caps_forward_prefix width rows hc base hb
    18 (by decide) 6 (by decide) hw 6 (by decide)
  have bcut : b.val=highCarryAt (rows.getD (base+18) [])
      (scalarCarry (base+18)) 6 := ba
  have q19 : (rows.getD (base+19) []).take 6=row19 p a b := by
    change (rows.getD (base+19) []).take 6=
      (step 18 ((rows.getD (base+18) []).take 6) b.val).take 6 at e18
    simpa only [q18,row19] using e18
  obtain ⟨c,ca,e19⟩ := caps_forward_prefix width rows hc base hb
    19 (by decide) 6 (by decide) hw 6 (by decide)
  have ccut : c.val=highCarryAt (rows.getD (base+19) [])
      (scalarCarry (base+19)) 6 := ca
  have q20 : (rows.getD (base+20) []).take 6=row20 p a b c := by
    change (rows.getD (base+20) []).take 6=
      (step 19 ((rows.getD (base+19) []).take 6) c.val).take 6 at e19
    simpa only [q19,row20] using e19
  obtain ⟨d,da,e20⟩ := caps_forward_prefix width rows hc base hb
    20 (by decide) 6 (by decide) hw 5 (by decide)
  have dcut : d.val=highCarryAt (rows.getD (base+20) [])
      (scalarCarry (base+20)) 6 := da
  have q21 : (rows.getD (base+21) []).take 5=row21 p a b c d := by
    change (rows.getD (base+21) []).take 5=
      (step 20 ((rows.getD (base+20) []).take 6) d.val).take 5 at e20
    simpa only [q20,row21] using e20
  have result := trace_certificate p a b c d
  exact ⟨a,b,c,d,acut,bcut,ccut,dcut,q18.trans result.1,
    q19.trans result.2.1,q20.trans result.2.2.1,q21.trans result.2.2.2⟩

theorem caps_phase17_sixteen_high_sixth_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 6≤width) (p : Fin 2)
    (q17 : (rows.getD (base+17) []).take 6=[10,7,6,8,16,17+p.val]) : False := by
  obtain ⟨a,_b,c,_d,_acut,_bcut,_ccut,_dcut,_q18,_q19,_q20,q21⟩ :=
    caps_phase17_sixteen_high_sixth_return width rows hc base hb hw p q17
  have q21four : (rows.getD (base+21) []).take 4=[9,5,13,9] := by
    have cropped : ((rows.getD (base+21) []).take 5).take 4=[9,5,13,9] :=
      congrArg (List.take 4) q21
    simpa only [List.take_take] using cropped
  exact Terminal21ThirteenNine.caps_phase21_95139_excluded
    width rows hc base hb (Nat.le_trans (by decide) hw) q21four

theorem caps_phase17_sixteen_sixth_upper
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 6≤width)
    (q17 : (rows.getD (base+17) []).take 5=[10,7,6,8,16]) :
    (rows.getD (base+17) []).getD 5 0≤16 := by
  have ports := edge_ports width (base+17) _ _
    (actual_edge width rows hc (base+17) (phase_lt base 17 hb (by decide)))
  let x := (rows.getD (base+17) []).getD 5 0
  have q17six : (rows.getD (base+17) []).take 6=[10,7,6,8,16,x] := by
    rw [take_succ_getD _ 5
      (by rw [ports.1]; exact Nat.lt_of_lt_of_le (by decide : 5<6) hw),q17]
    rfl
  have xb : x≤18 :=
    ports.2.2.1 x (List.mem_of_mem_take (by rw [q17six]; simp))
  have values : x≤16 ∨ x=17 ∨ x=18 := by omega
  rcases values with small | seventeen | eighteen
  · exact small
  · have bad : (rows.getD (base+17) []).take 6=[10,7,6,8,16,17] := by
      simpa only [seventeen] using q17six
    exact False.elim (caps_phase17_sixteen_high_sixth_excluded
      width rows hc base hb hw 0 bad)
  · have bad : (rows.getD (base+17) []).take 6=[10,7,6,8,16,18] := by
      simpa only [eighteen] using q17six
    exact False.elim (caps_phase17_sixteen_high_sixth_excluded
      width rows hc base hb hw 1 bad)

#print axioms trace_certificate
#print axioms caps_phase17_sixteen_high_sixth_return
#print axioms caps_phase17_sixteen_high_sixth_excluded
#print axioms caps_phase17_sixteen_sixth_upper
end W20ScalarT240.Terminal17SixteenHighSixth
