import P196.W20ScalarT240.Terminal56SixThreeFutureAlgebra
import P196.W20ScalarT240.Terminal56SixSixthActual
import P196.W20ScalarT240.Terminal57SevenNineBoundedActual

namespace W20ScalarT240.Terminal56SixThreeFuture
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
    (hb : base=0 ∨ base=80 ∨ base=160) (hs : s≤65) : base+s<240 := by
  omega

private theorem phase_facts (base s : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (hs : s≤64) :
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
    (s : Nat) (hs : s≤64) (k : Nat) (hk : 0<k) (hkw : k≤width)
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

structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (i : Fin 2) (y z u : Fin 19) (g A B C D h : Fin 2) : Prop where
  prior : Terminal56SixSixth.ActualProfile rows base i y z g A B C D
  three : y.val=3
  width_seven : 7≤width
  uval : u.val=(rows.getD (base+56) []).getD 6 0
  hcut : h.val=highCarryAt (rows.getD (base+56) []) (scalarCarry (base+56)) 7
  q56seven : (rows.getD (base+56) []).take 7=[14,12,6,10,6+9*i.val,3,u.val]
  q57six : (rows.getD (base+57) []).take 6=row57 i u h
  upper57 : (rows.getD (base+57) []).getD 5 0≤13
  q57five : (rows.getD (base+57) []).take 5=[8,9,7,7,9]
  cut58 : highCarryAt (rows.getD (base+58) []) (scalarCarry (base+58)) 5=0
  cut59 : highCarryAt (rows.getD (base+59) []) (scalarCarry (base+59)) 5=1
  q58 : (rows.getD (base+58) []).take 5=[16,18,14,15,9]
  q59 : (rows.getD (base+59) []).take 5=[15,16,14,11,5]
  q60 : (rows.getD (base+60) []).take 5=[11,14,10,3,12]
  q61 : (rows.getD (base+61) []).take 4=[7,6,4,6]
  cut64 : highCarryAt (rows.getD (base+64) []) (scalarCarry (base+64)) 3=0

/-- The original56 caller supplies all widths and suffix gates internally.
The full incoming56 and later57/61 profiles remain retained. -/
theorem caps_phase56_six_sixth_three_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (hx : (rows.getD (base+56) []).getD 4 0=6 ∨
      (rows.getD (base+56) []).getD 4 0=15)
    (hthree : (rows.getD (base+56) []).getD 5 0=3) :
    ∃ i : Fin 2, ∃ y z u : Fin 19, ∃ g A B C D h : Fin 2,
      ActualProfile width rows base i y z u g A B C D h := by
  have hw7 := Terminal56SixSixth.caps_phase56_six_sixth_width_seven
    width rows hc base hb h56 hx
  obtain ⟨i,y,z,g,A,B,C,D,p⟩ :=
    Terminal56SixSixth.caps_phase56_six_sixth_profile width rows hc base hb h56 hx
  have y3 : y.val=3 := p.yval.trans hthree
  have six56 : (rows.getD (base+56) []).take 6=[14,12,6,10,6+9*i.val,3] := by
    simpa only [y3] using p.q56
  have fixed57 : (rows.getD (base+57) []).take 5=[8,9,7,7,9] :=
    p.q57.trans (profile_three _ _ _ _ p.scalar y3).2
  have ports56 := edge_ports width (base+56) _ _
    (actual_edge width rows hc _ (phase_lt base 56 hb (by decide)))
  let value := (rows.getD (base+56) []).getD 6 0
  have sevenRaw : (rows.getD (base+56) []).take 7=
      [14,12,6,10,6+9*i.val,3,value] := by
    calc
      _ = (rows.getD (base+56) []).take 6 ++ [value] :=
        take_succ_getD _ 6 (by
          rw [ports56.1]
          exact Nat.lt_of_lt_of_le (by decide : 6<7) hw7)
      _ = [14,12,6,10,6+9*i.val,3,value] :=
        congrArg (fun q : List Nat => q ++ [value]) six56
  have valueBound : value≤18 := ports56.2.2.1 value
    (List.mem_of_mem_take (by rw [sevenRaw]; simp))
  let u : Fin 19 := ⟨value,Nat.lt_succ_of_le valueBound⟩
  have q56seven : (rows.getD (base+56) []).take 7=
      [14,12,6,10,6+9*i.val,3,u.val] := sevenRaw
  obtain ⟨h,hcut,out56⟩ := actual_forward width rows hc base hb
    56 (by decide) 7 (by decide) hw7 6 (by decide)
  have q57six : (rows.getD (base+57) []).take 6=row57 i u h := by
    change (rows.getD (base+57) []).take 6=
      (step 56 ((rows.getD (base+56) []).take 7) h.val).take 6 at out56
    simpa only [q56seven,row57] using out56
  have upper57 : (rows.getD (base+57) []).getD 5 0≤13 := by
    rw [take_value _ _ 6 5 (by decide) q57six]
    exact moving_bound i u h
  have future := Terminal57SevenNineBounded.caps_phase57_seven_nine_bounded_future
    width rows hc base hb fixed57 upper57
  exact ⟨i,y,z,u,g,A,B,C,D,h,{
    prior := p
    three := y3
    width_seven := hw7
    uval := rfl
    hcut := hcut
    q56seven := q56seven
    q57six := q57six
    upper57 := upper57
    q57five := fixed57
    cut58 := future.1
    cut59 := future.2.1
    q58 := future.2.2.1
    q59 := future.2.2.2.1
    q60 := future.2.2.2.2.1
    q61 := future.2.2.2.2.2.1
    cut64 := future.2.2.2.2.2.2 }⟩

theorem caps_phase56_six_sixth_three_future
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (hx : (rows.getD (base+56) []).getD 4 0=6 ∨
      (rows.getD (base+56) []).getD 4 0=15)
    (hthree : (rows.getD (base+56) []).getD 5 0=3) :
    (rows.getD (base+57) []).getD 5 0≤13 ∧
    highCarryAt (rows.getD (base+58) []) (scalarCarry (base+58)) 5=0 ∧
    highCarryAt (rows.getD (base+59) []) (scalarCarry (base+59)) 5=1 ∧
    (rows.getD (base+61) []).take 4=[7,6,4,6] ∧
    highCarryAt (rows.getD (base+64) []) (scalarCarry (base+64)) 3=0 := by
  obtain ⟨i,y,z,u,g,A,B,C,D,h,p⟩ :=
    caps_phase56_six_sixth_three_profile width rows hc base hb h56 hx hthree
  exact ⟨p.upper57,p.cut58,p.cut59,p.q61,p.cut64⟩

#print axioms caps_phase56_six_sixth_three_profile
#print axioms caps_phase56_six_sixth_three_future
end W20ScalarT240.Terminal56SixThreeFuture
