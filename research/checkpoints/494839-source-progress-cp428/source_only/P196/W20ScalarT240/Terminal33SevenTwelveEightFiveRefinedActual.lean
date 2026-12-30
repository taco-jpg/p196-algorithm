import P196.W20ScalarT240.Terminal33SevenTwelveEightFiveRefinedAlgebra
import P196.W20ScalarT240.Terminal33SevenTwelveEightFiveFutureActual
import P196.W20ScalarT240.WidthFive

namespace W20ScalarT240.Terminal33SevenTwelveEightFiveRefined
open ExceptionalPrefix Terminal76Boundary ActualPrefixForward ColumnNormalization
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

private theorem take_getD (q : List Nat) (n i : Nat) (hi : i<n) :
    (q.take n).getD i 0=q.getD i 0 := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte]

private theorem take_value (q p : List Nat) (n i : Nat) (hi : i<n)
    (hp : q.take n=p) : q.getD i 0=p.getD i 0 := by
  have value : (q.take n).getD i 0=p.getD i 0 :=
    congrArg (fun s : List Nat => s.getD i 0) hp
  simpa only [take_getD q n i hi] using value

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

theorem caps_phase38_three_nine_eighteen_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (rows.getD (base+38) []).take 4=[6,3,9,18]) : False := by
  have hw:=caps_width_five width rows hc
  have p38:=edge_ports width (base+38) _ _
    (actual_edge width rows hc (base+38) (phase_lt base 38 hb (by decide)))
  have p41:=edge_ports width (base+41) _ _
    (actual_edge width rows hc (base+41) (phase_lt base 41 hb (by decide)))
  let raw := (rows.getD (base+38) []).getD 4 0
  have q38raw : (rows.getD (base+38) []).take 5=[6,3,9,18,raw] := by
    calc
      _ = (rows.getD (base+38) []).take 4 ++ [raw] :=
        take_succ_getD _ 4 (by rw [p38.1]; omega)
      _ = [6,3,9,18,raw] := congrArg (fun q : List Nat => q ++ [raw]) entry
  have bound : raw≤18 := p38.2.2.1 raw (List.mem_of_mem_take (by rw [q38raw]; simp))
  let U : Fin 19 := ⟨raw,Nat.lt_succ_of_le bound⟩
  have q38 : (rows.getD (base+38) []).take 5=[6,3,9,18,U.val] := q38raw
  obtain ⟨a,acut,e38⟩:=caps_forward_prefix width rows hc base hb
    38 (by decide) 5 (by decide) hw 5 (by decide)
  have q39step : (rows.getD (base+39) []).take 5=row39 U.val a.val := by
    change (rows.getD (base+39) []).take 5=
      (step 38 ((rows.getD (base+38) []).take 5) a.val).take 5 at e38
    simpa only [q38,row39] using e38
  have middle_bounds:=middle5_bounds U.val a.val
    (Nat.le_of_lt_succ U.isLt) (Nat.le_of_lt_succ a.isLt)
  let V : Fin 19 := ⟨middle5 U.val a.val,Nat.lt_succ_of_le middle_bounds.2⟩
  have q39 : (rows.getD (base+39) []).take 5=[10,9,13,8,V.val] :=
    q39step.trans (row39_literal U a)
  obtain ⟨b,bcut,e39⟩:=caps_forward_prefix width rows hc base hb
    39 (by decide) 5 (by decide) hw 5 (by decide)
  have q40step : (rows.getD (base+40) []).take 5=row40 V.val b.val := by
    change (rows.getD (base+40) []).take 5=
      (step 39 ((rows.getD (base+39) []).take 5) b.val).take 5 at e39
    simpa only [q39,row40] using e39
  have quotient_bound : (V.val+b.val)/10≤1 := by
    have vb:=V.isLt
    have bb:=b.isLt
    omega
  let K : Fin 2 := ⟨(V.val+b.val)/10,Nat.lt_succ_of_le quotient_bound⟩
  let W : Fin 19 := ⟨next5 V.val b.val,Nat.lt_succ_of_le (next5_bound V.val b.val)⟩
  have q40 : (rows.getD (base+40) []).take 5=[2,0,7,17+K.val,W.val] :=
    q40step.trans (row40_literal V b)
  obtain ⟨d,dcut,e40⟩:=caps_forward_prefix width rows hc base hb
    40 (by decide) 5 (by decide) hw 4 (by decide)
  have q41step : (rows.getD (base+41) []).take 4=row41 K.val W.val d.val := by
    change (rows.getD (base+41) []).take 4=
      (step 40 ((rows.getD (base+40) []).take 5) d.val).take 4 at e40
    simpa only [q40,row41] using e40
  have q41 : (rows.getD (base+41) []).take 4=
      [2,7,15+K.val,last4 K.val W.val d.val] :=
    q41step.trans (row41_literal K W d)
  obtain ⟨u41,w43,x41,a41,b41,c41,d41,h47,old⟩:=
    Terminal41TripleFuture.caps_phase41_triple_profile width rows hc base hb
  have second : (rows.getD (base+41) []).getD 1 0=7 :=
    take_value _ _ 4 1 (by decide) q41
  have old_second : (rows.getD (base+41) []).getD 1 0=3+4*u41.val+w43.val :=
    take_value _ _ 3 1 (by decide) old.q41
  have ports : u41.val=1 ∧ w43.val=0 := by
    have ub:=u41.isLt
    have wb:=w43.isLt
    omega
  have xx : x41.val=15+K.val :=
    old.xval.trans (take_value _ _ 4 2 (by decide) q41)
  have tail : Terminal41TripleFuture.TailProfile 1 0 (15+K.val)
      a41.val b41.val c41.val h47.val _ _ _ := by
    simpa only [ports.1,ports.2,xx] using old.reduced.2.2
  have forced:=late_fifteen_ports K.val a41.val b41.val c41.val h47.val
    _ _ _ (Nat.le_of_lt_succ K.isLt) tail
  have gate : (V.val+b.val)/10=0 := forced.1
  have v_lower : 8≤V.val := middle_bounds.1
  have lower0:=large_next V.val b.val d.val v_lower
    (Nat.le_of_lt_succ b.isLt) (Nat.le_of_lt_succ d.isLt) gate
  have lower : 15≤last4 K.val W.val d.val := by
    simpa only [forced.1] using lower0
  have actual_lower : 15≤(rows.getD (base+41) []).getD 3 0 := by
    rw [take_value _ _ 4 3 (by decide) q41]
    exact lower
  have high_zero : highCarryAt (rows.getD (base+41) []) (scalarCarry (base+41)) 3=0 :=
    old.acut.symm.trans forced.2
  have recurrence:=highCarryAt_eq (rows.getD (base+41) []) (scalarCarry (base+41))
    3 (by rw [p41.1]; omega)
  rw [high_zero] at recurrence
  omega

structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (z : Fin 19) : Prop where
  prior : ∃ A B C D E : Fin 2, ∃ t : Fin 10, ∃ a b c d : Fin 2,
    Terminal33SevenTwelveEightFiveFuture.ActualProfile width rows base z A B C D E t a b c d
  cut37_four : highCarryAt (rows.getD (base+37) []) (scalarCarry (base+37)) 4=0
  selected :
    ((rows.getD (base+37) []).getD 3 0=7 ∧
      (rows.getD (base+41) []).getD 2 0=
        9+highCarryAt (rows.getD (base+39) []) (scalarCarry (base+39)) 4) ∨
    ((rows.getD (base+37) []).getD 3 0=8 ∧
      highCarryAt (rows.getD (base+39) []) (scalarCarry (base+39)) 4=1 ∧
      (rows.getD (base+41) []).getD 2 0=14)
  third41 : (rows.getD (base+41) []).getD 2 0=9 ∨
    (rows.getD (base+41) []).getD 2 0=10 ∨ (rows.getD (base+41) []).getD 2 0=14

private theorem refine_actual
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (z : Fin 19) (A B C D E : Fin 2) (t : Fin 10) (a b c d : Fin 2)
    (p : Terminal33SevenTwelveEightFiveFuture.ActualProfile
      width rows base z A B C D E t a b c d) : ActualProfile width rows base z := by
  have no_high : ¬(t.val=8 ∧ a.val=1) := by
    intro high
    have entry:=p.q38
    rw [high.1,high.2,eight_high_row] at entry
    exact caps_phase38_three_nine_eighteen_excluded width rows hc base hb entry
  have refined:=reduced_selection t.val a.val c.val
    ((rows.getD (base+41) []).getD 2 0) p.selected no_high
  refine {
    prior:=⟨A,B,C,D,E,t,a,b,c,d,p⟩
    cut37_four:=p.acut.symm.trans refined.1
    selected:=?_
    third41:=reduced_values _ _ _ (Nat.le_of_lt_succ c.isLt) refined.2 }
  simpa only [p.tval,p.ccut] using refined.2

theorem caps_phase33_seven_twelve_eight_five_refined_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (z : Fin 19) (small_z : z.val=2 ∨ z.val=3 ∨ z.val=4)
    (entry : (rows.getD (base+33) []).take 5=[10,7,12,8,z.val]) :
    ActualProfile width rows base z := by
  obtain ⟨A,B,C,D,E,t,a,b,c,d,old⟩:=
    Terminal33SevenTwelveEightFiveFuture.caps_phase33_seven_twelve_eight_five_future_profile
      width rows hc base hb z small_z entry
  exact refine_actual width rows hc base hb z A B C D E t a b c d old

structure ExceptionalProfile (width : Nat) (rows : List (List Nat)) (base : Nat) : Prop where
  prior : Terminal33SevenTwelveEightFiveFuture.ExceptionalProfile width rows base
  refined : ActualProfile width rows base (3 : Fin 19)

structure OriginalProfile (width : Nat) (rows : List (List Nat)) (base : Nat) (k11 : Fin 2) : Prop where
  prior : Terminal33SevenTwelveEightFiveFuture.OriginalProfile width rows base k11
  exceptional : (rows.getD (base+25) []).getD 4 0=9 →
    highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 5=1 →
    ((rows.getD (base+17) []).getD 9 0=4 ∨ (rows.getD (base+17) []).getD 9 0=9) →
    ExceptionalProfile width rows base

theorem caps_low11_phase13_five_zero_forty_one_refined_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=10)
    (cut13 : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=0)
    (cut15 : highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 6=0)
    (sixth17 : (rows.getD (base+17) []).getD 5 0=13) :
    OriginalProfile width rows base k11 := by
  have prior:=Terminal33SevenTwelveEightFiveFuture.caps_low11_phase13_five_zero_forty_one_profile
    width rows hc base hb k11 hentry hfifth hsixth cut13 cut15 sixth17
  refine { prior:=prior,exceptional:=?_ }
  intro fifth25 cut25 large
  have old:=prior.exceptional fifth25 cut25 large
  obtain ⟨A,B,C,D,E,t,a,b,c,d,p⟩:=old.future
  exact {
    prior:=old
    refined:=refine_actual width rows hc base hb 3 A B C D E t a b c d p }

theorem caps_low11_phase13_five_zero_forty_one_refined_ports
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=10)
    (cut13 : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=0)
    (cut15 : highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 6=0)
    (sixth17 : (rows.getD (base+17) []).getD 5 0=13)
    (fifth25 : (rows.getD (base+25) []).getD 4 0=9)
    (cut25 : highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 5=1)
    (large : (rows.getD (base+17) []).getD 9 0=4 ∨ (rows.getD (base+17) []).getD 9 0=9) :
    highCarryAt (rows.getD (base+37) []) (scalarCarry (base+37)) 4=0 ∧
    ((rows.getD (base+41) []).getD 2 0=9 ∨
      (rows.getD (base+41) []).getD 2 0=10 ∨ (rows.getD (base+41) []).getD 2 0=14) ∧
    highCarryAt (rows.getD (base+43) []) (scalarCarry (base+43)) 2=0 ∧
    ((rows.getD (base+45) []).take 2=[4,5] ∨ (rows.getD (base+45) []).take 2=[4,7]) := by
  have p:=caps_low11_phase13_five_zero_forty_one_refined_profile
    width rows hc base hb k11 hentry hfifth hsixth cut13 cut15 sixth17
  have q:=p.exceptional fifth25 cut25 large
  exact ⟨q.refined.cut37_four,q.refined.third41,q.prior.cut43two,q.prior.pair45⟩

#print axioms caps_phase38_three_nine_eighteen_excluded
#print axioms caps_phase33_seven_twelve_eight_five_refined_profile
#print axioms caps_low11_phase13_five_zero_forty_one_refined_profile
#print axioms caps_low11_phase13_five_zero_forty_one_refined_ports
end W20ScalarT240.Terminal33SevenTwelveEightFiveRefined
