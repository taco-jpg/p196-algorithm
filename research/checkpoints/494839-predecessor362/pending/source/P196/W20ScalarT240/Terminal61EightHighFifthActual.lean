import P196.W20ScalarT240.Terminal61EightHighFifthAlgebra
import P196.W20ScalarT240.Terminal57EightFifthActual
import P196.W20ScalarT240.ShiftedColumnDualTrap
import P196.W20ScalarT240.MovingColumnDualTrap

namespace W20ScalarT240.Terminal61EightHighFifth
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
    (hb : base=0 ∨ base=80 ∨ base=160) (hs : s≤69) : base+s<240 := by
  omega

private theorem phase_facts (base s : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (hs : s≤68) :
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
    (s : Nat) (hs : s≤68) (k : Nat) (hk : 0<k) (hkw : k≤width)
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

private theorem head_domains (base : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) :
    headDomain (base+61)=[7] ∧ headDomain (base+62)=[15] ∧
    headDomain (base+63)=[7] ∧ headDomain (base+64)=[15] ∧
    headDomain (base+65)=[5] := by
  rcases hb with rfl | rfl | rfl <;> decide +kernel

private theorem actual_heads (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (base : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) :
    (rows.getD (base+61) []).getD 0 0=7 ∧
    (rows.getD (base+62) []).getD 0 0=15 ∧
    (rows.getD (base+63) []).getD 0 0=7 ∧
    (rows.getD (base+64) []).getD 0 0=15 ∧
    (rows.getD (base+65) []).getD 0 0=5 := by
  have domains := head_domains base hb
  have h61 := caps_head_domain width rows hc (base+61) (phase_lt base 61 hb (by decide))
  have h62 := caps_head_domain width rows hc (base+62) (phase_lt base 62 hb (by decide))
  have h63 := caps_head_domain width rows hc (base+63) (phase_lt base 63 hb (by decide))
  have h64 := caps_head_domain width rows hc (base+64) (phase_lt base 64 hb (by decide))
  have h65 := caps_head_domain width rows hc (base+65) (phase_lt base 65 hb (by decide))
  rw [domains.1] at h61
  rw [domains.2.1] at h62
  rw [domains.2.2.1] at h63
  rw [domains.2.2.2.1] at h64
  rw [domains.2.2.2.2] at h65
  exact ⟨by simpa only [headDigit,List.mem_singleton] using h61,
    by simpa only [headDigit,List.mem_singleton] using h62,
    by simpa only [headDigit,List.mem_singleton] using h63,
    by simpa only [headDigit,List.mem_singleton] using h64,
    by simpa only [headDigit,List.mem_singleton] using h65⟩


private theorem three_prefix (q : List Nat) (hq : 3≤q.length) :
    q.take 3=[q.getD 0 0,q.getD 1 0,q.getD 2 0] := by
  cases q with
  | nil => simp at hq
  | cons x xs =>
    cases xs with
    | nil => simp at hq
    | cons y ys =>
      cases ys with
      | nil => simp at hq
      | cons z zs => rfl

private theorem high_projection (y a w C v r : Nat)
    (p : Terminal57EightFifth.Port y a 8 w C v r) :
    w∈[13,14,15,16,17] ∧ v=13 ∧ r∈[4,6,7,8] := by
  rcases p.2 with h | h
  · exact ⟨h.2.2.1,h.2.2.2.1,h.2.2.2.2⟩
  · have bad : (8 : Nat)=9 := h.1
    omega

private theorem actual_cut_two_five
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (t : Nat) (ht : t<240) (hw5 : 5≤width)
    (p : List Nat) (hp : (rows.getD t []).take 5=p)
    (a : Fin 2) (ha : a.val=highCarryAt (rows.getD t []) (scalarCarry t) 5) :
    highCarryAt (rows.getD t []) (scalarCarry t) 2=CutTwo p a.val := by
  have ports := edge_ports width t _ _ (actual_edge width rows hc t ht)
  have i2 : 2<(rows.getD t []).length := by rw [ports.1]; omega
  have i3 : 3<(rows.getD t []).length := by rw [ports.1]; omega
  have r2 := highCarryAt_eq (rows.getD t []) (scalarCarry t) 2 i2
  have r3 := highCarryAt_eq (rows.getD t []) (scalarCarry t) 3 i3
  have r4 := actual_cut width rows hc t ht 4 hw5 p hp a ha
  rw [take_value _ _ 5 2 (by decide) hp,r3,
    take_value _ _ 5 3 (by decide) hp,r4] at r2
  exact r2

private theorem no_shift62
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw5 : 5≤width)
    (q : List Nat) (hq : (rows.getD (base+62) []).take 5=q)
    (b c : Fin 2)
    (hbcut : b.val=highCarryAt (rows.getD (base+62) []) (scalarCarry (base+62)) 5)
    (hccut : c.val=highCarryAt (rows.getD (base+63) []) (scalarCarry (base+63)) 5) :
    NoDual 62 q b.val c.val := by
  intro lo hb0 hc0 previous
  have before := phase_facts base 61 hb (by decide)
  have after := phase_facts base 62 hb (by decide)
  have edgeBefore := actual_edge width rows hc (base+61) before.1
  have edgeAfter := actual_edge width rows hc (base+62) after.1
  rw [before.2.1] at edgeBefore
  rw [after.2.1] at edgeAfter
  have previousPhase : base+62-1=base+61 := by omega
  have edgeA : edgeB width (base+62-1) (rows.getD (base+61) [])
      (rows.getD (base+62) [])=true := by
    simpa only [previousPhase] using edgeBefore
  have inlet : leftLow (base+62) (cut (base+62))=leftLow 62 (cut 62) := by
    rcases hb with rfl | rfl | rfl <;> decide +kernel
  have low : lowCarryAt (rows.getD (base+62) [])
      (leftLow (base+62) (cut (base+62))) 5=1 := by
    simpa only [lowCarryAt,hq,inlet] using lo
  have ports := edge_ports width (base+62) _ _ edgeAfter
  have i4 : 4<(rows.getD (base+62) []).length := by rw [ports.1]; omega
  have high : highCarryAt (rows.getD (base+62) []) (scalarCarry (base+62)) 5=0 :=
    hbcut.symm.trans hb0
  have target : highCarryAt (rows.getD (base+63) [])
      (scalarCarry ((base+62+1)%240)) 5=0 := by
    simpa only [after.2.1] using hccut.symm.trans hc0
  have previousActual : highDigitAt (rows.getD (base+62) [])
      (scalarCarry (base+62)) 4=9 := by
    rw [highDigitAt_eq _ _ 4 i4,take_value _ _ 5 4 (by decide) hq,←hbcut]
    exact previous
  exact ShiftedColumnDualTrap.shifted_no_dual_trap width (base+62)
    (rows.getD (base+61) []) (rows.getD (base+62) []) (rows.getD (base+63) [])
    edgeA edgeAfter
    (by rcases hb with rfl | rfl | rfl <;> decide)
    (by rcases hb with rfl | rfl | rfl <;> decide)
    (by rcases hb with rfl | rfl | rfl <;> decide)
    (by rcases hb with rfl | rfl | rfl <;> decide)
    5 (by decide) hw5 low high target previousActual

private theorem no_move64
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw5 : 5≤width)
    (q : List Nat) (hq : (rows.getD (base+64) []).take 5=q)
    (b c : Fin 2)
    (hbcut : b.val=highCarryAt (rows.getD (base+64) []) (scalarCarry (base+64)) 5)
    (hccut : c.val=highCarryAt (rows.getD (base+65) []) (scalarCarry (base+65)) 4) :
    NoDual 64 q b.val c.val := by
  intro lo hb0 hc0 previous
  have before := phase_facts base 63 hb (by decide)
  have after := phase_facts base 64 hb (by decide)
  have edgeBefore := actual_edge width rows hc (base+63) before.1
  have edgeAfter := actual_edge width rows hc (base+64) after.1
  rw [before.2.1] at edgeBefore
  rw [after.2.1] at edgeAfter
  have previousPhase : base+64-1=base+63 := by omega
  have edgeA : edgeB width (base+64-1) (rows.getD (base+63) [])
      (rows.getD (base+64) [])=true := by
    simpa only [previousPhase] using edgeBefore
  have inlet : leftLow (base+64) (cut (base+64))=leftLow 64 (cut 64) := by
    rcases hb with rfl | rfl | rfl <;> decide +kernel
  have low : lowCarryAt (rows.getD (base+64) [])
      (leftLow (base+64) (cut (base+64))) 5=1 := by
    simpa only [lowCarryAt,hq,inlet] using lo
  have ports := edge_ports width (base+64) _ _ edgeAfter
  have i4 : 4<(rows.getD (base+64) []).length := by rw [ports.1]; omega
  have high : highCarryAt (rows.getD (base+64) []) (scalarCarry (base+64)) 5=0 :=
    hbcut.symm.trans hb0
  have target : highCarryAt (rows.getD (base+65) [])
      (scalarCarry ((base+64+1)%240)) 4=0 := by
    simpa only [after.2.1] using hccut.symm.trans hc0
  have previousActual : highDigitAt (rows.getD (base+64) [])
      (scalarCarry (base+64)) 4=9 := by
    rw [highDigitAt_eq _ _ 4 i4,take_value _ _ 5 4 (by decide) hq,←hbcut]
    exact previous
  exact MovingColumnDualTrap.moving_no_dual_trap width (base+64)
    (rows.getD (base+63) []) (rows.getD (base+64) []) (rows.getD (base+65) [])
    edgeA edgeAfter
    (by rcases hb with rfl | rfl | rfl <;> decide)
    (by rcases hb with rfl | rfl | rfl <;> decide)
    (by rcases hb with rfl | rfl | rfl <;> decide)
    (by rcases hb with rfl | rfl | rfl <;> decide)
    5 (by decide) hw5 low high target previousActual

structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (w x : Fin 19) (a b c d k : Fin 2) : Prop where
  prior : ∃ u y : Fin 19, ∃ t A B C D E F G H : Fin 2,
    Terminal57EightFifth.ActualProfile width rows base u y t A B C D E F G H
  later65 : Terminal65ThirteenFourthPorts.ActualProfile rows base
    ((rows.getD (base+65) []).getD 2 0)
  width_seven : 7≤width
  wval : w.val=(rows.getD (base+61) []).getD 3 0
  xval : x.val=(rows.getD (base+61) []).getD 4 0
  acut : a.val=highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 5
  bcut : b.val=highCarryAt (rows.getD (base+62) []) (scalarCarry (base+62)) 5
  ccut : c.val=highCarryAt (rows.getD (base+63) []) (scalarCarry (base+63)) 5
  dcut : d.val=highCarryAt (rows.getD (base+64) []) (scalarCarry (base+64)) 5
  kcut : k.val=highCarryAt (rows.getD (base+65) []) (scalarCarry (base+65)) 4
  q61 : (rows.getD (base+61) []).take 5=[7,6,8,w.val,x.val]
  q62 : (rows.getD (base+62) []).take 5=row62 w x a
  q63 : (rows.getD (base+63) []).take 5=row63 w x a b
  q64 : (rows.getD (base+64) []).take 5=row64 w x a b c
  q65 : (rows.getD (base+65) []).take 4=row65 w x a b c d
  cut61four : highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 4=
    (x.val+a.val)/10
  selected : Selection ((rows.getD (base+61) []).getD 3 0)
    (highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 4)
    ((rows.getD (base+65) []).getD 2 0)

/-- Original16 high61 caller only. All fifth-column inlets, accepted65
ports 和 both dual exclusions are derived on the same actual rows. -/
theorem caps_phase56_six_sixteen_high61_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (hvalue : (rows.getD (base+56) []).getD 4 0=16)
    (hthird : (rows.getD (base+61) []).getD 2 0=8) :
    ∃ w x : Fin 19, ∃ a b c d k : Fin 2,
      ActualProfile width rows base w x a b c d k := by
  obtain ⟨u,y,t,A,B,C,D,E,F,G,H,old⟩ :=
    Terminal57EightFifth.caps_phase56_six_sixteen_future_profile
      width rows hc base hb h56 hvalue
  have oldPort : Terminal57EightFifth.Port y.val A.val 8
      ((rows.getD (base+61) []).getD 3 0)
      (highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 3)
      ((rows.getD (base+65) []).getD 1 0)
      ((rows.getD (base+65) []).getD 2 0) := by
    simpa only [hthird] using old.port
  have high := high_projection _ _ _ _ _ _ oldPort
  obtain ⟨i,k53,p53,A53,B53,C54,source⟩ := old.prior
  obtain ⟨w56,x56,D56,E56,A57,B55,incoming,cover,xvalue⟩ := source.prior
  have second61 : (rows.getD (base+61) []).getD 1 0=6 :=
    (Terminal56SixProfile.future_values _ _ _ _ _ _ _
      incoming.original.future_selection).2.1
  obtain ⟨Y61,Z61,A61,B62,C63,D64,third61⟩ := old.future.later61.earlier61
  obtain ⟨e2,f2,g2,h2,two61⟩ := third61.earlier61
  have hw7 := old.width_seven
  have hw5 : 5≤width := Nat.le_trans (by decide : 5≤7) hw7
  have hw4 : 4≤width := Nat.le_trans (by decide : 4≤7) hw7
  have entry61 : (rows.getD (base+61) []).take 3=[7,6,8] := by
    simpa only [third61.second61_eq,third61.third61_eq,second61,hthird]
      using third61.prefix61
  have ports61 := edge_ports width (base+61) _ _
    (actual_edge width rows hc _ (phase_lt base 61 hb (by decide)))
  have len61 : (rows.getD (base+61) []).length=width := ports61.1
  let w0 := (rows.getD (base+61) []).getD 3 0
  let x0 := (rows.getD (base+61) []).getD 4 0
  have raw4 : (rows.getD (base+61) []).take 4=[7,6,8,w0] := by
    calc
      _ = (rows.getD (base+61) []).take 3 ++ [w0] :=
        take_succ_getD _ 3 (by rw [len61]; omega)
      _ = [7,6,8,w0] := by rw [entry61]; rfl
  have raw5 : (rows.getD (base+61) []).take 5=[7,6,8,w0,x0] := by
    calc
      _ = (rows.getD (base+61) []).take 4 ++ [x0] :=
        take_succ_getD _ 4 (by rw [len61]; omega)
      _ = [7,6,8,w0,x0] := by rw [raw4]; rfl
  have wb : w0≤18 := ports61.2.2.1 w0
    (List.mem_of_mem_take (by rw [raw4]; simp))
  have xb : x0≤18 := ports61.2.2.1 x0
    (List.mem_of_mem_take (by rw [raw5]; simp))
  let w : Fin 19 := ⟨w0,Nat.lt_succ_of_le wb⟩
  let x : Fin 19 := ⟨x0,Nat.lt_succ_of_le xb⟩
  have wval : w.val=(rows.getD (base+61) []).getD 3 0 := rfl
  have q61 : (rows.getD (base+61) []).take 5=[7,6,8,w.val,x.val] := raw5
  have wcover : w.val∈[13,14,15,16,17] := high.1
  obtain ⟨a,acut,out61⟩ := actual_forward width rows hc base hb
    61 (by decide) 5 (by decide) hw5 5 (by decide)
  have q62 : (rows.getD (base+62) []).take 5=row62 w x a := by
    change (rows.getD (base+62) []).take 5=
      (step 61 ((rows.getD (base+61) []).take 5) a.val).take 5 at out61
    rw [q61] at out61
    exact out61
  obtain ⟨b,bcut,out62⟩ := actual_forward width rows hc base hb
    62 (by decide) 5 (by decide) hw5 5 (by decide)
  have q63 : (rows.getD (base+63) []).take 5=row63 w x a b := by
    change (rows.getD (base+63) []).take 5=
      (step 62 ((rows.getD (base+62) []).take 5) b.val).take 5 at out62
    rw [q62] at out62
    exact out62
  obtain ⟨c,ccut,out63⟩ := actual_forward width rows hc base hb
    63 (by decide) 5 (by decide) hw5 5 (by decide)
  have q64 : (rows.getD (base+64) []).take 5=row64 w x a b c := by
    change (rows.getD (base+64) []).take 5=
      (step 63 ((rows.getD (base+63) []).take 5) c.val).take 5 at out63
    rw [q63] at out63
    exact out63
  obtain ⟨d,dcut,out64⟩ := actual_forward width rows hc base hb
    64 (by decide) 5 (by decide) hw5 4 (by decide)
  have q65 : (rows.getD (base+65) []).take 4=row65 w x a b c d := by
    change (rows.getD (base+65) []).take 4=
      (step 64 ((rows.getD (base+64) []).take 5) d.val).take 4 at out64
    rw [q64] at out64
    exact out64
  have ports65 := edge_ports width (base+65) _ _
    (actual_edge width rows hc _ (phase_lt base 65 hb (by decide)))
  let k0 := highCarryAt (rows.getD (base+65) []) (scalarCarry (base+65)) 4
  have kb : k0≤1 := ports65.2.2.2.2.1 4
  let k : Fin 2 := ⟨k0,Nat.lt_succ_of_le kb⟩
  have kcut : k.val=highCarryAt (rows.getD (base+65) []) (scalarCarry (base+65)) 4 := rfl
  have heads := actual_heads width rows hc base hb
  have entry65 : (rows.getD (base+65) []).take 3=
      [5,13,(rows.getD (base+65) []).getD 2 0] := by
    have raw := three_prefix (rows.getD (base+65) []) (by rw [ports65.1]; omega)
    simpa only [heads.2.2.2.2,high.2.1] using raw
  have later65 := Terminal65ThirteenFourthPorts.caps_phase65_thirteen_fourth_profile
    width rows hc base hb ((rows.getD (base+65) []).getD 2 0) high.2.2 entry65
  have value65third := take_value _ _ 4 2 (by decide) q65
  have value65fourth := take_value _ _ 4 3 (by decide) q65
  have port65 : Terminal65ThirteenFourthPorts.Port
      ((row65 w x a b c d).getD 2 0) ((row65 w x a b c d).getD 3 0) k.val := by
    simpa only [value65third,value65fourth,kcut] using later65.port
  have cut61four : highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 4=
      (x.val+a.val)/10 :=
    actual_cut width rows hc (base+61) (phase_lt base 61 hb (by decide))
      4 hw5 _ q61 a acut
  have oldCut63 : highCarryAt (rows.getD (base+63) []) (scalarCarry (base+63)) 2=1 :=
    two61.carry63_eq.symm.trans two61.carry63_one
  have oldCut64 : highCarryAt (rows.getD (base+64) []) (scalarCarry (base+64)) 2=0 :=
    two61.carry64_eq.symm.trans two61.carry64_zero
  have gateCut63 : CutTwo (row63 w x a b) c.val=1 :=
    (actual_cut_two_five width rows hc (base+63)
      (phase_lt base 63 hb (by decide)) hw5 _ q63 c ccut).symm.trans oldCut63
  have gateCut64 : CutTwo (row64 w x a b c) d.val=0 :=
    (actual_cut_two_five width rows hc (base+64)
      (phase_lt base 64 hb (by decide)) hw5 _ q64 d dcut).symm.trans oldCut64
  have gate62 : (row62 w x a).getD 0 0=15 :=
    (take_value _ _ 5 0 (by decide) q62).symm.trans heads.2.1
  have gate63 : (row63 w x a b).getD 0 0=7 :=
    (take_value _ _ 5 0 (by decide) q63).symm.trans heads.2.2.1
  have gate64 : (row64 w x a b c).getD 0 0=15 :=
    (take_value _ _ 5 0 (by decide) q64).symm.trans heads.2.2.2.1
  have gate65 : (row65 w x a b c d).getD 0 0=5 :=
    (take_value _ _ 4 0 (by decide) q65).symm.trans heads.2.2.2.2
  have second65 : (row65 w x a b c d).getD 1 0=13 :=
    (take_value _ _ 4 1 (by decide) q65).symm.trans high.2.1
  have no62 := no_shift62 width rows hc base hb hw5 _ q62 b c bcut ccut
  have no64 := no_move64 width rows hc base hb hw5 _ q64 d k dcut kcut
  have scalar := certificate w x a b c d k wcover
    gate62 gate63 gate64 gate65 gateCut63 gateCut64 second65 port65 no62 no64
  have selected : Selection ((rows.getD (base+61) []).getD 3 0)
      (highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 4)
      ((rows.getD (base+65) []).getD 2 0) := by
    rw [←wval,cut61four,value65third]
    exact scalar
  exact ⟨w,x,a,b,c,d,k,{
    prior := ⟨u,y,t,A,B,C,D,E,F,G,H,old⟩
    later65 := later65
    width_seven := hw7
    wval := wval
    xval := rfl
    acut := acut
    bcut := bcut
    ccut := ccut
    dcut := dcut
    kcut := kcut
    q61 := q61
    q62 := q62
    q63 := q63
    q64 := q64
    q65 := q65
    cut61four := cut61four
    selected := selected }⟩

theorem caps_phase56_six_sixteen_high61_joint
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (hvalue : (rows.getD (base+56) []).getD 4 0=16)
    (hthird : (rows.getD (base+61) []).getD 2 0=8) :
    Selection ((rows.getD (base+61) []).getD 3 0)
      (highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 4)
      ((rows.getD (base+65) []).getD 2 0) := by
  obtain ⟨w,x,a,b,c,d,k,p⟩ :=
    caps_phase56_six_sixteen_high61_profile width rows hc base hb h56 hvalue hthird
  exact p.selected

theorem caps_phase56_six_sixteen_high61_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (hvalue : (rows.getD (base+56) []).getD 4 0=16)
    (hthird : (rows.getD (base+61) []).getD 2 0=8) :
    (rows.getD (base+61) []).getD 3 0∈[13,14,16] ∧
    (rows.getD (base+65) []).getD 2 0∈[6,7,8] := by
  exact selected_values _ _ _
    (caps_phase56_six_sixteen_high61_joint width rows hc base hb h56 hvalue hthird)

#print axioms caps_phase56_six_sixteen_high61_profile
#print axioms caps_phase56_six_sixteen_high61_joint
#print axioms caps_phase56_six_sixteen_high61_values
end W20ScalarT240.Terminal61EightHighFifth
