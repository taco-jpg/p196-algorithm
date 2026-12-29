import P196.W20ScalarT240.Terminal33NineEightFutureActual
import P196.W20ScalarT240.Terminal13NineTenClosedActual

namespace W20ScalarT240.Terminal33NineEightCut35Zero
open ColumnNormalization Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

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

private theorem drop_one_getD (q : List Nat) (i : Nat) :
    (q.drop 1).getD i 0=q.getD (i+1) 0 := by cases q <;> rfl

private theorem moving_cell (width t : Nat) (src dst : List Nat)
    (he : edgeB width t src dst=true) (hg : clock t=1) (ha : advance t=1)
    (i : Nat) (hi : i+1<width) :
    dst.getD i 0=lowDigitAt src (leftLow t (cut t)) (i+1)+
      highDigitAt src (scalarCarry t) i := by
  have h := he
  simp only [edgeB,Bool.and_eq_true,decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨_,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,hout⟩
  simp only [ha,↓reduceIte,Bool.and_eq_true,decide_eq_true_eq] at hout
  have ht : ((rawWindow width t src).drop 1).getD i 0=dst.getD i 0 :=
    congrArg (fun q : List Nat => q.getD i 0) hout.2
  rw [drop_one_getD] at ht
  have hr := rawWindow_getD width t (i+1) src hi
  simp only [hg,Nat.one_ne_zero,show i+1≠0 by omega,
    ↓reduceIte,Nat.add_sub_cancel] at hr
  exact ht.symm.trans hr

private theorem high_profile_fields
    (a c e g h j : Nat) (q34 q35 q36 q37 q38 q39 q40 q41 : List Nat)
    (p : Terminal33NineEightFuture.Profile a c e g h j
      q34 q35 q36 q37 q38 q39 q40 q41) (hc : c=1) :
    q36=[13,8,16,15,4,18] ∧ q37=[12,15,13,10,13] ∧ e=0 ∧ g=0 := by
  obtain ⟨_,_,q36row,q37row,branches⟩ := p
  rcases branches with one | two | three | four | five
  · exact False.elim (Nat.zero_ne_one (one.2.1.symm.trans hc))
  · exact False.elim (Nat.zero_ne_one (two.2.1.symm.trans hc))
  · exact False.elim (Nat.zero_ne_one (three.2.1.symm.trans hc))
  · exact False.elim (Nat.zero_ne_one (four.2.1.symm.trans hc))
  · exact ⟨by simpa only [five.1,hc] using q36row,
      by simpa only [five.1,hc] using q37row,
      five.2.2.1,five.2.2.2.1⟩

private theorem eighteen_digit_lower (d : Nat) (hd : d≤1) :
    8≤(18+d)%10 := by omega

private theorem zero_gate_upper (v e : Nat) (gate : (v+e)/10=0) :
    v≤9 := by omega

private theorem bit_values (v : Nat) (hv : v≤1) : v=0 ∨ v=1 := by omega

private theorem eight_nine_index (v : Nat) (hl : 8≤v) (hu : v≤9) :
    ∃ d : Fin 2, v=8+d.val := by
  refine ⟨⟨v-8,by omega⟩,?_⟩
  dsimp
  omega

private theorem moving_sixth_lower
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw7 : 7≤width)
    (q36 : (rows.getD (base+36) []).take 6=[13,8,16,15,4,18]) :
    8≤(rows.getD (base+37) []).getD 5 0 := by
  have edge36 := actual_edge width rows hc (base+36)
    (phase_lt base 36 hb (by decide))
  have next36 : (base+36+1)%240=base+37 := by
    simpa only [Nat.add_assoc] using
      Nat.mod_eq_of_lt (phase_lt base 37 hb (by decide))
  rw [next36] at edge36
  have ports36 := edge_ports width (base+36) _ _ edge36
  have clock36 : clock (base+36)=1 := by
    rcases hb with rfl | rfl | rfl <;> decide
  have advance36 : advance (base+36)=1 := by
    rcases hb with rfl | rfl | rfl <;> decide
  have image := moving_cell width (base+36) _ _ edge36 clock36 advance36 5
    (Nat.lt_of_lt_of_le (by decide : 6<7) hw7)
  have value36 : (rows.getD (base+36) []).getD 5 0=18 :=
    take_value _ _ 6 5 (by decide) q36
  have reflected := highDigitAt_eq (rows.getD (base+36) [])
    (scalarCarry (base+36)) 5
    (by rw [ports36.1]; exact Nat.lt_of_lt_of_le (by decide : 5<7) hw7)
  rw [value36] at reflected
  have bound := eighteen_digit_lower
    (highCarryAt (rows.getD (base+36) []) (scalarCarry (base+36)) 6)
    (ports36.2.2.2.2.1 6)
  rw [←reflected] at bound
  calc
    8≤highDigitAt (rows.getD (base+36) []) (scalarCarry (base+36)) 5 := bound
    _≤lowDigitAt (rows.getD (base+36) []) (leftLow (base+36) (cut (base+36))) 6+
      highDigitAt (rows.getD (base+36) []) (scalarCarry (base+36)) 5 :=
        Nat.le_add_left _ _
    _=(rows.getD (base+37) []).getD 5 0 := image.symm

private theorem cut37_sixth_upper
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw7 : 7≤width)
    (cut37 : highCarryAt (rows.getD (base+37) []) (scalarCarry (base+37)) 5=0) :
    (rows.getD (base+37) []).getD 5 0≤9 := by
  have ports37 := edge_ports width (base+37) _ _
    (actual_edge width rows hc (base+37) (phase_lt base 37 hb (by decide)))
  have gate := highCarryAt_eq (rows.getD (base+37) []) (scalarCarry (base+37)) 5
    (by rw [ports37.1]; exact Nat.lt_of_lt_of_le (by decide : 5<7) hw7)
  rw [cut37] at gate
  exact zero_gate_upper _ _ gate.symm

private theorem high35_excluded_of_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw7 : 7≤width)
    (prior : Terminal33NineEightFuture.ActualProfile rows base)
    (high35 : highCarryAt (rows.getD (base+35) []) (scalarCarry (base+35)) 6=1) :
    False := by
  obtain ⟨a,b,c,d,e,f,g,h,j,history⟩ := prior.transport
  have c_one : c.val=1 := history.ccut.trans high35
  have fields := high_profile_fields a.val c.val e.val g.val h.val j.val
    _ _ _ _ _ _ _ _ history.selected c_one
  have q36 : (rows.getD (base+36) []).take 6=[13,8,16,15,4,18] := fields.1
  have q37five : (rows.getD (base+37) []).take 5=[12,15,13,10,13] := fields.2.1
  have cut37 : highCarryAt (rows.getD (base+37) []) (scalarCarry (base+37)) 5=0 :=
    history.ecut.symm.trans fields.2.2.1
  have cut39 : highCarryAt (rows.getD (base+39) []) (scalarCarry (base+39)) 5=0 :=
    history.gcut.symm.trans fields.2.2.2
  have lower := moving_sixth_lower width rows hc base hb hw7 q36
  have upper := cut37_sixth_upper width rows hc base hb hw7 cut37
  obtain ⟨k,value⟩ := eight_nine_index
    ((rows.getD (base+37) []).getD 5 0) lower upper
  have ports37 := edge_ports width (base+37) _ _
    (actual_edge width rows hc (base+37) (phase_lt base 37 hb (by decide)))
  have q37six : (rows.getD (base+37) []).take 6=[12,15,13,10,13,8+k.val] := by
    simpa only [q37five,value] using
      (take_succ_getD (rows.getD (base+37) []) 5
        (by rw [ports37.1]; exact Nat.lt_of_lt_of_le (by decide : 5<7) hw7))
  exact Terminal13NineTenClosed.caps_phase37_eight_nine_excluded
    width rows hc base hb (Nat.le_trans (by decide : 6≤7) hw7)
    k q37six cut37 cut39

structure RefinedProfile (rows : List (List Nat)) (base : Nat) : Prop where
  prior : Terminal33NineEightFuture.ActualProfile rows base
  cut35 : highCarryAt (rows.getD (base+35) []) (scalarCarry (base+35)) 6=0

theorem caps_phase33_nine_eight_high35_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw7 : 7≤width)
    (entry : (rows.getD (base+33) []).take 6=[10,1,2,11,9,8])
    (high35 : highCarryAt (rows.getD (base+35) []) (scalarCarry (base+35)) 6=1) :
    False := by
  have prior := Terminal33NineEightFuture.caps_phase33_nine_eight_profile
    width rows hc base hb (Nat.le_trans (by decide : 6≤7) hw7) entry
  exact high35_excluded_of_profile width rows hc base hb hw7 prior high35

theorem caps_phase33_nine_eight_low35_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw7 : 7≤width)
    (entry : (rows.getD (base+33) []).take 6=[10,1,2,11,9,8]) :
    RefinedProfile rows base := by
  have prior := Terminal33NineEightFuture.caps_phase33_nine_eight_profile
    width rows hc base hb (Nat.le_trans (by decide : 6≤7) hw7) entry
  have ports35 := edge_ports width (base+35) _ _
    (actual_edge width rows hc (base+35) (phase_lt base 35 hb (by decide)))
  have cut35 : highCarryAt (rows.getD (base+35) []) (scalarCarry (base+35)) 6=0 := by
    rcases bit_values _ (ports35.2.2.2.2.1 6) with zero | one
    · exact zero
    · exact False.elim (high35_excluded_of_profile width rows hc base hb hw7 prior one)
  exact { prior := prior, cut35 := cut35 }

theorem caps_phase33_nine_eight_cut35_zero
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw7 : 7≤width)
    (entry : (rows.getD (base+33) []).take 6=[10,1,2,11,9,8]) :
    highCarryAt (rows.getD (base+35) []) (scalarCarry (base+35)) 6=0 := by
  exact (caps_phase33_nine_eight_low35_profile width rows hc base hb hw7 entry).cut35

#print axioms caps_phase33_nine_eight_high35_excluded
#print axioms caps_phase33_nine_eight_low35_profile
#print axioms caps_phase33_nine_eight_cut35_zero
end W20ScalarT240.Terminal33NineEightCut35Zero
