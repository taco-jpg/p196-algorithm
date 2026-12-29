import P196.W20ScalarT240.Terminal56SixSixteenSeventeenClosedAlgebra
import P196.W20ScalarT240.Terminal56SixSixteenSeventeenLateNextActual

namespace W20ScalarT240.Terminal56SixSixteenSeventeenClosed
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

private theorem phase_lt (base s : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (hs : s≤73) : base+s<240 := by
  omega

private theorem phase_facts (base s : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (hs : s≤72) :
    base+s<240 ∧ (base+s+1)%240=base+(s+1) ∧ (base+s)%4=s%4 := by
  omega

private theorem shifted_checker (base s : Nat) (q z : List Nat) (inward : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (hs : s<80) :
    partialEdgeB (base+s) q z inward=partialEdgeB s q z inward := by
  rcases hb with rfl | rfl | rfl
  · simp only [Nat.zero_add]
  · simpa only [Nat.add_comm] using partialEdgeB_add80 s q z inward (by omega)
  · simpa only [Nat.add_comm] using partialEdgeB_add160 s q z inward hs

private theorem actual_forward
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (s : Nat) (hs : s≤72) (k : Nat) (hk : 0<k) (hkw : k≤width)
    (r : Nat) (hr : r≤k-advance s) :
    ∃ a : Fin 2,
      a.val=highCarryAt (rows.getD (base+s) []) (scalarCarry (base+s)) k ∧
      (rows.getD (base+(s+1)) []).take r=
        forwardPrefix s ((rows.getD (base+s) []).take k) a.val r := by
  have facts := phase_facts base s hb hs
  have he := actual_edge width rows hc (base+s) facts.1
  have hp := edge_partial_prefix width (base+s) (rows.getD (base+s) [])
    (rows.getD ((base+s+1)%240) []) k he facts.1 hk hkw
  have ha : advance (base+s)=advance s := by
    simp only [advance,facts.2.2]
  rw [facts.2.1,ha] at hp
  rw [shifted_checker base s _ _ _ hb (Nat.lt_of_le_of_lt hs (by decide))] at hp
  let inward := highCarryAt (rows.getD (base+s) []) (scalarCarry (base+s)) k
  have hf := partial_edge_forward s _ _ inward hp
  refine ⟨⟨inward,Nat.lt_succ_of_le hf.1⟩,rfl,?_⟩
  have cropped := congrArg (List.take r) hf.2
  simpa only [forwardPrefix,List.take_take,Nat.min_eq_left hr] using cropped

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

private theorem actual_cut
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (t : Nat) (ht : t<240) (n : Nat) (hw : n+1≤width)
    (p : List Nat) (hp : (rows.getD t []).take (n+1)=p)
    (a : Fin 2) (ha : a.val=highCarryAt (rows.getD t []) (scalarCarry t) (n+1)) :
    highCarryAt (rows.getD t []) (scalarCarry t) n=(p.getD n 0+a.val)/10 := by
  have ports := edge_ports width t _ _ (actual_edge width rows hc t ht)
  have hi : n<(rows.getD t []).length := by
    rw [ports.1]
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self n) hw
  calc
    highCarryAt (rows.getD t []) (scalarCarry t) n =
        ((rows.getD t []).getD n 0+
          highCarryAt (rows.getD t []) (scalarCarry t) (n+1))/10 :=
      highCarryAt_eq _ _ n hi
    _ = (p.getD n 0+a.val)/10 := by
      rw [take_value _ _ (n+1) n (Nat.lt_succ_self n) hp,←ha]

private theorem actual_extend
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (t : Nat) (ht : t<240) (n : Nat) (hw : n+1≤width)
    (p : List Nat) (hp : (rows.getD t []).take n=p) :
    ∃ v : Fin 19, v.val=(rows.getD t []).getD n 0 ∧
      (rows.getD t []).take (n+1)=p ++ [v.val] := by
  have ports := edge_ports width t _ _ (actual_edge width rows hc t ht)
  let v0 := (rows.getD t []).getD n 0
  have raw : (rows.getD t []).take (n+1)=p ++ [v0] := by
    calc
      _ = (rows.getD t []).take n ++ [v0] := take_succ_getD _ n (by
        rw [ports.1]
        exact Nat.lt_of_lt_of_le (Nat.lt_succ_self n) hw)
      _ = p ++ [v0] := congrArg (fun q : List Nat => q ++ [v0]) hp
  have vb : v0≤18 := ports.2.2.1 v0
    (List.mem_of_mem_take (by rw [raw]; simp))
  exact ⟨⟨v0,Nat.lt_succ_of_le vb⟩,rfl,raw⟩

structure SourceProfile (rows : List (List Nat)) (base : Nat)
    (y z v : Fin 19) (a c d : Fin 2) : Prop where
  yval : y.val=(rows.getD (base+62) []).getD 6 0
  zval : z.val=(rows.getD (base+63) []).getD 6 0
  vval : v.val=(rows.getD (base+64) []).getD 6 0
  acut : a.val=highCarryAt (rows.getD (base+62) []) (scalarCarry (base+62)) 7
  ccut : c.val=highCarryAt (rows.getD (base+63) []) (scalarCarry (base+63)) 7
  dcut : d.val=highCarryAt (rows.getD (base+64) []) (scalarCarry (base+64)) 7
  q62 : (rows.getD (base+62) []).take 7=[15,12,17,13,5,13,y.val]
  q63 : (rows.getD (base+63) []).take 7=[7,9,11,12,9,9,z.val]
  q64 : (rows.getD (base+64) []).take 7=[15,9,3,5,9,9,v.val]
  forward62 : (rows.getD (base+63) []).take 7=
    (step 62 [15,12,17,13,5,13,y.val] a.val).take 7
  forward63 : (rows.getD (base+64) []).take 7=
    (step 63 [7,9,11,12,9,9,z.val] c.val).take 7
  forward64 : (rows.getD (base+65) []).take 6=
    (step 64 [15,9,3,5,9,9,v.val] d.val).take 6
  cut63 : (z.val+c.val)/10=0
  cut64 : (v.val+d.val)/10=0
  lower63 : 3≤z.val
  lower64 : 7≤v.val
  value65 : (rows.getD (base+65) []).getD 5 0=v.val+9
  lower65 : 16≤(rows.getD (base+65) []).getD 5 0

/-- Three SAME actual edges. The old actual62cut6 remains free, and each
new seventh-column inlet stays attached to its own actual row. -/
theorem caps_phase62_seventh_source_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw7 : 7≤width)
    (entry62 : (rows.getD (base+62) []).take 6=[15,12,17,13,5,13])
    (entry63 : (rows.getD (base+63) []).take 6=[7,9,11,12,9,9])
    (entry64 : (rows.getD (base+64) []).take 6=[15,9,3,5,9,9])
    (zero63 : highCarryAt (rows.getD (base+63) []) (scalarCarry (base+63)) 6=0)
    (zero64 : highCarryAt (rows.getD (base+64) []) (scalarCarry (base+64)) 6=0) :
    ∃ y z v : Fin 19, ∃ a c d : Fin 2, SourceProfile rows base y z v a c d := by
  obtain ⟨y,yval,q62⟩ := actual_extend width rows hc (base+62)
    (phase_lt base 62 hb (by decide)) 6 hw7 _ entry62
  change (rows.getD (base+62) []).take 7=[15,12,17,13,5,13,y.val] at q62
  obtain ⟨z,zval,q63⟩ := actual_extend width rows hc (base+63)
    (phase_lt base 63 hb (by decide)) 6 hw7 _ entry63
  change (rows.getD (base+63) []).take 7=[7,9,11,12,9,9,z.val] at q63
  obtain ⟨v,vval,q64⟩ := actual_extend width rows hc (base+64)
    (phase_lt base 64 hb (by decide)) 6 hw7 _ entry64
  change (rows.getD (base+64) []).take 7=[15,9,3,5,9,9,v.val] at q64
  obtain ⟨a,acut,out62⟩ := actual_forward width rows hc base hb
    62 (by decide) 7 (by decide) hw7 7 (by decide)
  change (rows.getD (base+63) []).take 7=
    (step 62 ((rows.getD (base+62) []).take 7) a.val).take 7 at out62
  rw [q62] at out62
  have value63 := take_value _ _ 7 6 (by decide) out62
  have lower63 : 3≤z.val := by
    rw [zval,value63]
    exact coordinate62_lower y a
  obtain ⟨c,ccut,out63⟩ := actual_forward width rows hc base hb
    63 (by decide) 7 (by decide) hw7 7 (by decide)
  change (rows.getD (base+64) []).take 7=
    (step 63 ((rows.getD (base+63) []).take 7) c.val).take 7 at out63
  rw [q63] at out63
  have value64 := take_value _ _ 7 6 (by decide) out63
  have image64 : v.val=(z.val+1)%10+(z.val+c.val)%10 :=
    vval.trans (value64.trans (coordinate63 z c))
  have rec63 := actual_cut width rows hc (base+63)
    (phase_lt base 63 hb (by decide)) 6 hw7 _ q63 c ccut
  change highCarryAt (rows.getD (base+63) []) (scalarCarry (base+63)) 6=
    (z.val+c.val)/10 at rec63
  have gate63 : (z.val+c.val)/10=0 := rec63.symm.trans zero63
  have lower64 : 7≤v.val :=
    seventh_lower z v c lower63 (Nat.le_of_lt_succ c.isLt) gate63 image64
  obtain ⟨d,dcut,out64⟩ := actual_forward width rows hc base hb
    64 (by decide) 7 (by decide) hw7 6 (by decide)
  change (rows.getD (base+65) []).take 6=
    (step 64 ((rows.getD (base+64) []).take 7) d.val).take 6 at out64
  rw [q64] at out64
  have rec64 := actual_cut width rows hc (base+64)
    (phase_lt base 64 hb (by decide)) 6 hw7 _ q64 d dcut
  change highCarryAt (rows.getD (base+64) []) (scalarCarry (base+64)) 6=
    (v.val+d.val)/10 at rec64
  have gate64 : (v.val+d.val)/10=0 := rec64.symm.trans zero64
  have observed65 := take_value _ _ 6 5 (by decide) out64
  have value65 : (rows.getD (base+65) []).getD 5 0=v.val+9 :=
    observed65.trans (coordinate64 v d gate64)
  have lower65 : 16≤(rows.getD (base+65) []).getD 5 0 := by
    rw [value65]
    omega
  exact ⟨y,z,v,a,c,d,{
    yval := yval
    zval := zval
    vval := vval
    acut := acut
    ccut := ccut
    dcut := dcut
    q62 := q62
    q63 := q63
    q64 := q64
    forward62 := out62
    forward63 := out63
    forward64 := out64
    cut63 := gate63
    cut64 := gate64
    lower63 := lower63
    lower64 := lower64
    value65 := value65
    lower65 := lower65 }⟩

theorem caps_phase62_three_rows_sixth65_ge_sixteen
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw7 : 7≤width)
    (entry62 : (rows.getD (base+62) []).take 6=[15,12,17,13,5,13])
    (entry63 : (rows.getD (base+63) []).take 6=[7,9,11,12,9,9])
    (entry64 : (rows.getD (base+64) []).take 6=[15,9,3,5,9,9])
    (zero63 : highCarryAt (rows.getD (base+63) []) (scalarCarry (base+63)) 6=0)
    (zero64 : highCarryAt (rows.getD (base+64) []) (scalarCarry (base+64)) 6=0) :
    16≤(rows.getD (base+65) []).getD 5 0 := by
  obtain ⟨y,z,v,a,c,d,p⟩ := caps_phase62_seventh_source_profile
    width rows hc base hb hw7 entry62 entry63 entry64 zero63 zero64
  exact p.lower65

/-- Whole original17 contradiction, with no additional width or carry premise. -/
theorem caps_phase56_six_sixteen_seventeen_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16)
    (h17 : (rows.getD (base+56) []).getD 5 0=17) : False := by
  have p := Terminal56SixSixteenSeventeenLateNext.caps_phase56_six_sixteen_seventeen_late_next_profile
    width rows hc base hb h56 h16 h17
  have lower := caps_phase62_three_rows_sixth65_ge_sixteen width rows hc base hb
    (Nat.le_trans (by decide : 7≤8) p.prior.prior.width_eight)
    p.prior.prior.q62 p.prior.prior.q63 p.prior.prior.q64
    p.prior.prior.cut63six p.prior.prior.cut64six
  have cover := p.values65
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cover
  omega

#print axioms caps_phase62_seventh_source_profile
#print axioms caps_phase62_three_rows_sixth65_ge_sixteen
#print axioms caps_phase56_six_sixteen_seventeen_excluded
end W20ScalarT240.Terminal56SixSixteenSeventeenClosed
