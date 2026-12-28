import P196.W20ScalarT240.Terminal13LowFifthActual
import P196.W20ScalarT240.Terminal11LowWidthBoundary

/-! Four new same-row low13 fifth/sixth exclusions.
The old fifth Profile is used structurally; only the new six-cell trace is certified. -/
namespace W20ScalarT240.Terminal13LowThreeSevenSixth
open ExceptionalPrefix Terminal76Boundary ActualPrefixForward ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem phase_lt (base t : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (ht : t≤17) : base+t<240 := by omega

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

private theorem take_value (q p : List Nat) (n i : Nat) (hi : i<n)
    (hp : q.take n=p) : q.getD i 0=p.getD i 0 := by
  have value : (q.take n).getD i 0=p.getD i 0 :=
    congrArg (fun s : List Nat => s.getD i 0) hp
  simpa only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte] using value

private theorem zero_upper (x a : Nat) (h : (x+a)/10=0) : x≤9 := by omega

private theorem trace_lower (r a c : Nat) (hr : r≤1) :
    11≤13-2*r+2*a+c := by omega

private theorem profile_nine_zero (k v a b c d e : Nat)
    (q14 q15 q16 q17 : List Nat)
    (p : Terminal13LowFifth.Profile k v a b c d e q14 q15 q16 q17)
    (nine : q17=[10,7,6,9]) : e=0 := by
  rcases p with p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p
  · rcases p with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    simp_all
  · rcases p with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    simp_all
  · rcases p with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    simp_all
  · rcases p with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    simp_all
  · rcases p with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    simp_all
  · rcases p with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    simp_all
  · rcases p with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    simp_all
  · rcases p with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    simp_all
  · rcases p with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    simp_all
  · rcases p with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    simp_all
  · rcases p with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    simp_all
  · rcases p with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    simp_all
  · rcases p with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    simp_all
  · rcases p with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    simp_all
  · rcases p with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    simp_all
  · rcases p with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    simp_all

def next14 (j r a : Fin 2) : List Nat :=
  (step 13 [8,6,6,8,3+4*j.val,3+4*r.val+10*j.val] a.val).take 6
def next15 (j r a b : Fin 2) : List Nat :=
  (step 14 (next14 j r a) b.val).take 6
def next16 (j r a b c : Fin 2) : List Nat :=
  (step 15 (next15 j r a b) c.val).take 6
def next17 (j r a b c d : Fin 2) : List Nat :=
  (step 16 (next16 j r a b c) d.val).take 5

theorem three_seven_trace : ∀ j r a b c d : Fin 2,
    next17 j r a b c d=[10,7,6,9,13-2*r.val+2*a.val+c.val] := by
  decide +kernel

theorem caps_low11_phase13_three_seven_sixth_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 j r : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=3+4*j.val)
    (hsixth : (rows.getD (base+13) []).getD 5 0=3+4*r.val+10*j.val) : False := by
  have hw := Terminal11LowWidthBoundary.caps_low11_width_six
    width rows hc base hb k11 hentry
  obtain ⟨k,v,a5,b5,c5,d5,e4,_ka,vv,_aa,_ba,_ca,_da,ea,q13,p⟩ :=
    Terminal13LowFifth.caps_phase13_low_fifth_profile width rows hc base hb
      (Nat.le_trans (by decide) hw) k11 hentry
  have q13five : (rows.getD (base+13) []).take 5=[8,6,6,8,3+4*j.val] := by
    simpa only [vv,hfifth] using q13
  have ports13 := edge_ports width (base+13) _ _
    (actual_edge width rows hc (base+13) (phase_lt base 13 hb (by decide)))
  have ports17 := edge_ports width (base+17) _ _
    (actual_edge width rows hc (base+17) (phase_lt base 17 hb (by decide)))
  have q13six : (rows.getD (base+13) []).take 6=
      [8,6,6,8,3+4*j.val,3+4*r.val+10*j.val] := by
    rw [take_succ_getD _ 5
      (by rw [ports13.1]; exact Nat.lt_of_lt_of_le (by decide) hw),q13five,hsixth]
    rfl

  obtain ⟨a,aa,e13⟩ := caps_forward_prefix width rows hc base hb
    13 (by decide) 6 (by decide) hw 6 (by decide)
  have acut : a.val=highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6 := aa
  change (rows.getD (base+14) []).take 6=
    (step 13 ((rows.getD (base+13) []).take 6) a.val).take 6 at e13
  rw [q13six] at e13
  change (rows.getD (base+14) []).take 6=next14 j r a at e13
  obtain ⟨b,ba,e14⟩ := caps_forward_prefix width rows hc base hb
    14 (by decide) 6 (by decide) hw 6 (by decide)
  have bcut : b.val=highCarryAt (rows.getD (base+14) []) (scalarCarry (base+14)) 6 := ba
  change (rows.getD (base+15) []).take 6=
    (step 14 ((rows.getD (base+14) []).take 6) b.val).take 6 at e14
  rw [e13] at e14
  change (rows.getD (base+15) []).take 6=next15 j r a b at e14
  obtain ⟨c,ca,e15⟩ := caps_forward_prefix width rows hc base hb
    15 (by decide) 6 (by decide) hw 6 (by decide)
  have ccut : c.val=highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 6 := ca
  change (rows.getD (base+16) []).take 6=
    (step 15 ((rows.getD (base+15) []).take 6) c.val).take 6 at e15
  rw [e14] at e15
  change (rows.getD (base+16) []).take 6=next16 j r a b c at e15
  obtain ⟨d,da,e16⟩ := caps_forward_prefix width rows hc base hb
    16 (by decide) 6 (by decide) hw 5 (by decide)
  have dcut : d.val=highCarryAt (rows.getD (base+16) []) (scalarCarry (base+16)) 6 := da
  change (rows.getD (base+17) []).take 5=
    (step 16 ((rows.getD (base+16) []).take 6) d.val).take 5 at e16
  rw [e15] at e16
  change (rows.getD (base+17) []).take 5=next17 j r a b c d at e16
  have q17five : (rows.getD (base+17) []).take 5=
      [10,7,6,9,13-2*r.val+2*a.val+c.val] :=
    e16.trans (three_seven_trace j r a b c d)
  have q17four : (rows.getD (base+17) []).take 4=[10,7,6,9] := by
    have h := congrArg (fun q : List Nat => q.take 4) q17five
    simpa only [List.take_take] using h
  have cut17 : highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 4=0 :=
    ea.symm.trans (profile_nine_zero k.val v.val a5.val b5.val c5.val d5.val e4.val
      _ _ _ _ p q17four)
  have value17 : (rows.getD (base+17) []).getD 4 0=13-2*r.val+2*a.val+c.val :=
    take_value _ _ 5 4 (by decide) q17five
  have recurrence := highCarryAt_eq (rows.getD (base+17) []) (scalarCarry (base+17)) 4
    (by rw [ports17.1]; exact Nat.lt_of_lt_of_le (by decide) hw)
  change highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 4=
    ((rows.getD (base+17) []).getD 4 0+
      highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 5)/10 at recurrence
  have upper := zero_upper _ _ (recurrence.symm.trans cut17)
  rw [value17] at upper
  have lower := trace_lower r.val a.val c.val (Nat.le_of_lt_succ r.isLt)
  exact Nat.not_le_of_lt (Nat.lt_of_lt_of_le (by decide : 9<11) lower) upper

#print axioms three_seven_trace
#print axioms caps_low11_phase13_three_seven_sixth_excluded
end W20ScalarT240.Terminal13LowThreeSevenSixth
