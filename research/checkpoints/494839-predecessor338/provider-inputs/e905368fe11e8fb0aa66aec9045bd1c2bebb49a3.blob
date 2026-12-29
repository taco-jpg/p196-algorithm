import P196.W20ScalarT240.Terminal21EightFourteenActual

namespace W20ScalarT240.Terminal21EightFourteenSixth
open ExceptionalPrefix Terminal76Boundary ActualPrefixForward ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row22 (z : Fin 19) (a : Fin 2) : List Nat :=
  (step 21 [9,5,13,8,14,z.val] a.val).take 6
def row23 (z : Fin 19) (a b : Fin 2) : List Nat := (step 22 (row22 z a) b.val).take 6
def row24 (z : Fin 19) (a b c : Fin 2) : List Nat := (step 23 (row23 z a b) c.val).take 6
def row25 (z : Fin 19) (a b c d : Fin 2) : List Nat := (step 24 (row24 z a b c) d.val).take 5

def Gate (z : Fin 19) (a b c d : Fin 2) : Prop :=
  (z.val+a.val)/10=1 →
  ((row22 z a).getD 5 0+b.val)/10=1 →
  ((row23 z a b).getD 5 0+c.val)/10=0 →
  ((row24 z a b c).getD 5 0+d.val)/10=1 →
  16≤z.val

private instance (z : Fin 19) (a b c d : Fin 2) : Decidable (Gate z a b c d) := by
  unfold Gate
  infer_instance

theorem certificate : ∀ z : Fin 19, ∀ a b c d : Fin 2, Gate z a b c d := by
  decide +kernel

private theorem phase_lt (base t : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (ht : t≤25) : base+t<240 := by omega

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
    congrArg (fun t : List Nat => t.getD i 0) hq
  simpa only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte] using value

private theorem take_succ_getD (q : List Nat) (n : Nat) (hn : n<q.length) :
    q.take (n+1)=q.take n ++ [q.getD n 0] := by
  induction q generalizing n with
  | nil => simp at hn
  | cons x xs ih =>
    cases n with
    | zero => rfl
    | succ n =>
      exact congrArg (fun p : List Nat => x::p)
        (ih n (by simpa only [List.length_cons,Nat.succ_lt_succ_iff] using hn))

private theorem quotient_at_five (q p : List Nat) (s c r : Nat)
    (hn : 5<q.length) (hq : q.take 6=p)
    (cut6 : highCarryAt q s 6=c) (cut5 : highCarryAt q s 5=r) :
    (p.getD 5 0+c)/10=r := by
  have value := take_value q p 6 5 (by decide) hq
  have recurrence : highCarryAt q s 5=(q.getD 5 0+highCarryAt q s 6)/10 :=
    highCarryAt_eq q s 5 hn
  rw [value,cut6,cut5] at recurrence
  exact recurrence.symm

def ActualProfile (rows : List (List Nat)) (base : Nat) : Prop :=
  Terminal21EightFourteen.ActualProfile rows base ∧
  ∃ z : Fin 19, ∃ a b c d : Fin 2,
    z.val=(rows.getD (base+21) []).getD 5 0 ∧
    a.val=highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 6 ∧
    b.val=highCarryAt (rows.getD (base+22) []) (scalarCarry (base+22)) 6 ∧
    c.val=highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 6 ∧
    d.val=highCarryAt (rows.getD (base+24) []) (scalarCarry (base+24)) 6 ∧
    (rows.getD (base+21) []).take 6=[9,5,13,8,14,z.val] ∧
    (rows.getD (base+22) []).take 6=row22 z a ∧
    (rows.getD (base+23) []).take 6=row23 z a b ∧
    (rows.getD (base+24) []).take 6=row24 z a b c ∧
    (rows.getD (base+25) []).take 5=row25 z a b c d ∧
    16≤z.val

theorem caps_phase21_eight_fourteen_sixth_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 6≤width)
    (q21five : (rows.getD (base+21) []).take 5=[9,5,13,8,14]) :
    ActualProfile rows base := by
  have prior := (Terminal21EightFourteen.caps_phase21_eight_thirteen_fifteen_profile
    width rows hc base hb (Nat.le_trans (by decide) hw)
    14 (Or.inr (Or.inl rfl)) q21five).2
  have retained : Terminal21EightFourteen.ActualProfile rows base := prior
  obtain ⟨_earlier,_later,cut21,cut22,cut23,cut24,_q21,_q22,_q23,_q24,_q25⟩ := prior
  have ports21 := edge_ports width (base+21) _ _
    (actual_edge width rows hc (base+21) (phase_lt base 21 hb (by decide)))
  let z0 := (rows.getD (base+21) []).getD 5 0
  have q21six : (rows.getD (base+21) []).take 6=[9,5,13,8,14,z0] := by
    rw [take_succ_getD _ 5
      (by rw [ports21.1]; exact Nat.lt_of_lt_of_le (by decide : 5<6) hw),q21five]
    rfl
  have zb : z0≤18 :=
    ports21.2.2.1 z0 (List.mem_of_mem_take (by rw [q21six]; simp))
  let Z : Fin 19 := ⟨z0,Nat.lt_succ_of_le zb⟩
  have zval : Z.val=(rows.getD (base+21) []).getD 5 0 := rfl
  have q21 : (rows.getD (base+21) []).take 6=[9,5,13,8,14,Z.val] := q21six
  obtain ⟨a,aa,e21⟩ := caps_forward_prefix width rows hc base hb
    21 (by decide) 6 (by decide) hw 6 (by decide)
  have acut : a.val=highCarryAt (rows.getD (base+21) [])
      (scalarCarry (base+21)) 6 := aa
  have q22 : (rows.getD (base+22) []).take 6=row22 Z a := by
    change (rows.getD (base+22) []).take 6=
      (step 21 ((rows.getD (base+21) []).take 6) a.val).take 6 at e21
    simpa only [q21,row22] using e21
  obtain ⟨b,ba,e22⟩ := caps_forward_prefix width rows hc base hb
    22 (by decide) 6 (by decide) hw 6 (by decide)
  have bcut : b.val=highCarryAt (rows.getD (base+22) [])
      (scalarCarry (base+22)) 6 := ba
  have q23 : (rows.getD (base+23) []).take 6=row23 Z a b := by
    change (rows.getD (base+23) []).take 6=
      (step 22 ((rows.getD (base+22) []).take 6) b.val).take 6 at e22
    simpa only [q22,row23] using e22
  obtain ⟨c,ca,e23⟩ := caps_forward_prefix width rows hc base hb
    23 (by decide) 6 (by decide) hw 6 (by decide)
  have ccut : c.val=highCarryAt (rows.getD (base+23) [])
      (scalarCarry (base+23)) 6 := ca
  have q24 : (rows.getD (base+24) []).take 6=row24 Z a b c := by
    change (rows.getD (base+24) []).take 6=
      (step 23 ((rows.getD (base+23) []).take 6) c.val).take 6 at e23
    simpa only [q23,row24] using e23
  obtain ⟨d,da,e24⟩ := caps_forward_prefix width rows hc base hb
    24 (by decide) 6 (by decide) hw 5 (by decide)
  have dcut : d.val=highCarryAt (rows.getD (base+24) [])
      (scalarCarry (base+24)) 6 := da
  have q25 : (rows.getD (base+25) []).take 5=row25 Z a b c d := by
    change (rows.getD (base+25) []).take 5=
      (step 24 ((rows.getD (base+24) []).take 6) d.val).take 5 at e24
    simpa only [q24,row25] using e24
  have gate21 : (Z.val+a.val)/10=1 :=
    quotient_at_five _ ([9,5,13,8,14,Z.val]) _ _ _
      (by rw [row_length width rows hc (base+21) (phase_lt base 21 hb (by decide))]
          exact Nat.lt_of_lt_of_le (by decide : 5<6) hw)
      q21 acut.symm cut21
  have gate22 : ((row22 Z a).getD 5 0+b.val)/10=1 :=
    quotient_at_five _ (row22 Z a) _ _ _
      (by rw [row_length width rows hc (base+22) (phase_lt base 22 hb (by decide))]
          exact Nat.lt_of_lt_of_le (by decide : 5<6) hw)
      q22 bcut.symm cut22
  have gate23 : ((row23 Z a b).getD 5 0+c.val)/10=0 :=
    quotient_at_five _ (row23 Z a b) _ _ _
      (by rw [row_length width rows hc (base+23) (phase_lt base 23 hb (by decide))]
          exact Nat.lt_of_lt_of_le (by decide : 5<6) hw)
      q23 ccut.symm cut23
  have gate24 : ((row24 Z a b c).getD 5 0+d.val)/10=1 :=
    quotient_at_five _ (row24 Z a b c) _ _ _
      (by rw [row_length width rows hc (base+24) (phase_lt base 24 hb (by decide))]
          exact Nat.lt_of_lt_of_le (by decide : 5<6) hw)
      q24 dcut.symm cut24
  exact ⟨retained,Z,a,b,c,d,zval,acut,bcut,ccut,dcut,q21,q22,q23,q24,q25,
    certificate Z a b c d gate21 gate22 gate23 gate24⟩

theorem caps_phase21_eight_fourteen_sixth_lower
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 6≤width)
    (q21 : (rows.getD (base+21) []).take 5=[9,5,13,8,14]) :
    16≤(rows.getD (base+21) []).getD 5 0 := by
  have result := caps_phase21_eight_fourteen_sixth_profile width rows hc base hb hw q21
  obtain ⟨z,_a,_b,_c,_d,zval,_aa,_ba,_ca,_da,_q21,_q22,_q23,_q24,_q25,lower⟩ := result.2
  simpa only [zval] using lower

#print axioms certificate
#print axioms caps_phase21_eight_fourteen_sixth_profile
#print axioms caps_phase21_eight_fourteen_sixth_lower
end W20ScalarT240.Terminal21EightFourteenSixth
