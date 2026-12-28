import P196.W20ScalarT240.Terminal17ElevenNineClosedAlgebra
import P196.W20ScalarT240.Terminal17ElevenWidth
import P196.W20ScalarT240.Terminal17ElevenEarlySixthActual

namespace W20ScalarT240.Terminal17ElevenNineClosed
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

private theorem take_value (q p : List Nat) (n i : Nat) (hi : i<n)
    (hp : q.take n=p) : q.getD i 0=p.getD i 0 := by
  have h : (q.take n).getD i 0=p.getD i 0 :=
    congrArg (fun s : List Nat => s.getD i 0) hp
  simpa only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte] using h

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

private theorem image_lower (z a : Nat) : 5≤(z+1)%10+5+(z+a)/10 := by omega

private theorem small_conflict (z : Nat) (small : z=0 ∨ z=2) (large : 5≤z) : False := by
  omega

private theorem index_eight (k : Nat) (hk : k≤1) (hne : 8+k≠9) : k=0 := by omega

theorem caps_low11_high13_eleven_sixth_nine_predecessor
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (h13one : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4=1)
    (hv : (rows.getD (base+17) []).getD 4 0=11)
    (h9 : (rows.getD (base+17) []).getD 5 0=9) :
    highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 7=0 ∧
    (rows.getD (base+15) []).take 7=[8,11,6,11,13,11,7] ∧
    (rows.getD (base+16) []).take 7=[17,2,14,3,8,3,15] := by
  obtain ⟨i,y,e,b,c,d,p⟩ :=
    Terminal17ElevenEarlySixth.caps_low11_high13_eleven_early_seventh_profile
      width rows hc base hb k11 hentry h13one hv
  have selected := nine_source_profile i y e b c d p.gate13 p.gate15
    ((take_value _ _ 6 5 (by decide) p.q17).symm.trans h9)
  exact ⟨p.ccut.symm.trans selected.1,p.q15.trans selected.2.1,p.q16.trans selected.2.2⟩

theorem caps_phase16_seventh_fifteen_link
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 8≤width)
    (q16seven : (rows.getD (base+16) []).take 7=[17,2,14,3,8,3,15]) :
    ∃ z : Fin 19, ∃ a : Fin 2,
      z.val=(rows.getD (base+16) []).getD 7 0 ∧
      a.val=highCarryAt (rows.getD (base+16) []) (scalarCarry (base+16)) 8 ∧
      highCarryAt (rows.getD (base+16) []) (scalarCarry (base+16)) 7=(z.val+a.val)/10 ∧
      (rows.getD (base+16) []).take 8=[17,2,14,3,8,3,15,z.val] ∧
      (rows.getD (base+17) []).take 7=(step 16 [17,2,14,3,8,3,15,z.val] a.val).take 7 ∧
      (rows.getD (base+17) []).getD 6 0=(z.val+1)%10+5+(z.val+a.val)/10 ∧
      5≤(rows.getD (base+17) []).getD 6 0 := by
  have ports16 := edge_ports width (base+16) _ _
    (actual_edge width rows hc (base+16) (phase_lt base 16 hb (by decide)))
  have lt7 : 7<width := Nat.lt_of_lt_of_le (by decide : 7<8) hw
  let z0 := (rows.getD (base+16) []).getD 7 0
  have q16eight0 : (rows.getD (base+16) []).take 8=[17,2,14,3,8,3,15,z0] := by
    calc
      _ = (rows.getD (base+16) []).take 7 ++ [z0] :=
        take_succ_getD _ 7 (by rw [ports16.1]; exact lt7)
      _ = [17,2,14,3,8,3,15,z0] := congrArg (fun p : List Nat => p ++ [z0]) q16seven
  have zb : z0≤18 := ports16.2.2.1 z0
    (List.mem_of_mem_take (by rw [q16eight0]; simp))
  let z : Fin 19 := ⟨z0,Nat.lt_succ_of_le zb⟩
  have zval : z.val=(rows.getD (base+16) []).getD 7 0 := rfl
  have q16eight : (rows.getD (base+16) []).take 8=[17,2,14,3,8,3,15,z.val] := q16eight0
  obtain ⟨a,araw,e16⟩ := caps_forward_prefix width rows hc base hb
    16 (by decide) 8 (by decide) hw 7 (by decide)
  have acut : a.val=highCarryAt (rows.getD (base+16) []) (scalarCarry (base+16)) 8 := araw
  have recurrence := highCarryAt_eq (rows.getD (base+16) [])
    (scalarCarry (base+16)) 7 (by rw [ports16.1]; exact lt7)
  rw [←zval,←acut] at recurrence
  change (rows.getD (base+17) []).take 7=
    (step 16 ((rows.getD (base+16) []).take 8) a.val).take 7 at e16
  rw [q16eight] at e16
  have value : (rows.getD (base+17) []).getD 6 0=
      (step 16 [17,2,14,3,8,3,15,z.val] a.val).getD 6 0 := by
    have h := congrArg (fun p : List Nat => p.getD 6 0) e16
    simpa only [List.getD_eq_getElem?_getD,List.getElem?_take,
      show 6<7 from by decide,↓reduceIte] using h
  have image := value.trans
    (step16_seventh z.val a.val (Nat.le_of_lt_succ z.isLt) (Nat.le_of_lt_succ a.isLt))
  refine ⟨z,a,zval,acut,recurrence,q16eight,e16,image,?_⟩
  rw [image]
  exact image_lower z.val a.val

theorem caps_low11_high13_eleven_sixth_nine_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (h13one : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4=1)
    (hv : (rows.getD (base+17) []).getD 4 0=11)
    (h9 : (rows.getD (base+17) []).getD 5 0=9) : False := by
  have hw := Terminal17ElevenWidth.caps_low11_high13_eleven_width_eight
    width rows hc base hb k11 hentry h13one hv
  have predecessor := caps_low11_high13_eleven_sixth_nine_predecessor
    width rows hc base hb k11 hentry h13one hv h9
  obtain ⟨z,a,_zval,_acut,_recurrence,_q16,_q17,_image,lower⟩ :=
    caps_phase16_seventh_fifteen_link width rows hc base hb hw predecessor.2.2
  have small := Terminal17ElevenSeventh.caps_low11_high13_eleven_nine_seventh
    width rows hc base hb k11 hentry h13one hv h9
  exact small_conflict _ small.1 lower

theorem caps_low11_high13_eleven_sixth_eight
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (h13one : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4=1)
    (hv : (rows.getD (base+17) []).getD 4 0=11) :
    (rows.getD (base+17) []).getD 5 0=8 ∧
      highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 6=1 := by
  obtain ⟨k,z,u,v,a,b,c,d,p⟩ :=
    Terminal17ElevenSeventh.caps_low11_high13_eleven_seventh_profile
      width rows hc base hb k11 hentry h13one hv
  have no9 : (rows.getD (base+17) []).getD 5 0≠9 :=
    caps_low11_high13_eleven_sixth_nine_excluded width rows hc base hb k11 hentry h13one hv
  have k0 := index_eight k.val (Nat.le_of_lt_succ k.isLt)
    (fun h => no9 (p.index.trans h))
  refine ⟨?_,?_⟩
  · simpa only [k0,Nat.add_zero] using p.index
  · simpa only [k0,Nat.sub_zero] using p.cut17

#print axioms caps_low11_high13_eleven_sixth_nine_predecessor
#print axioms caps_phase16_seventh_fifteen_link
#print axioms caps_low11_high13_eleven_sixth_nine_excluded
#print axioms caps_low11_high13_eleven_sixth_eight
end W20ScalarT240.Terminal17ElevenNineClosed
