import P196.W20ScalarT240.Terminal13SevenElevenClosedAlgebra
import P196.W20ScalarT240.Terminal13TenFourteenNinthActual

namespace W20ScalarT240.Terminal13SevenElevenClosed
open ColumnNormalization Terminal76Boundary ActualPrefixForward
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem phase_lt (base t : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (ht : t≤34) : base+t<240 := by omega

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

private theorem actual_gate
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (t i : Nat) (ht : t<240) (hi : i<width) (value next old : Nat)
    (hv : (rows.getD t []).getD i 0=value)
    (hn : highCarryAt (rows.getD t []) (scalarCarry t) (i+1)=next)
    (ho : highCarryAt (rows.getD t []) (scalarCarry t) i=old) :
    (value+next)/10=old := by
  have ports := edge_ports width t _ _ (actual_edge width rows hc t ht)
  have rec := highCarryAt_eq (rows.getD t []) (scalarCarry t) i
    (by rw [ports.1]; exact hi)
  rw [hv,hn,ho] at rec
  exact rec.symm

private theorem caps_extend (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (t : Nat) (ht : t<240)
    (n : Nat) (hn : n<width) (p : List Nat)
    (entry : (rows.getD t []).take n=p) :
    ∃ x : Fin 19, x.val=(rows.getD t []).getD n 0 ∧
      (rows.getD t []).take (n+1)=p ++ [x.val] := by
  have ports := edge_ports width t _ _ (actual_edge width rows hc t ht)
  have extended : (rows.getD t []).take (n+1)=p ++ [(rows.getD t []).getD n 0] := by
    rw [take_succ_getD _ n (by rw [ports.1]; exact hn),entry]
  have bound : (rows.getD t []).getD n 0≤18 := ports.2.2.1 _
    (List.mem_of_mem_take (by rw [extended]; simp))
  let x : Fin 19 := ⟨(rows.getD t []).getD n 0,Nat.lt_succ_of_le bound⟩
  exact ⟨x,rfl,extended⟩

theorem caps_phase22_eighteen_tail_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw11 : 11≤width)
    (entry22 : (rows.getD (base+22) []).take 10=[18,11,6,18,9,13,18,9,12,18])
    (cut23 : highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 10=0)
    (cut25 : highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 9=0) :
    False := by
  obtain ⟨u,uval,extended⟩ := caps_extend width rows hc (base+22)
    (phase_lt base 22 hb (by decide)) 10
    (Nat.lt_of_lt_of_le (by decide : 10<11) hw11) _ entry22
  have q22 : (rows.getD (base+22) []).take 11=
      [18,11,6,18,9,13,18,9,12,18,u.val] := extended
  obtain ⟨b,bb,out22⟩ := caps_forward_prefix width rows hc base hb
    22 (by decide) 11 (by decide) hw11 11 (by decide)
  have bcut : b.val=highCarryAt (rows.getD (base+22) []) (scalarCarry (base+22)) 11 := bb
  have q23 : (rows.getD (base+23) []).take 11=row23 u b := by
    change (rows.getD (base+23) []).take 11=
      (step 22 ((rows.getD (base+22) []).take 11) b.val).take 11 at out22
    change (rows.getD (base+23) []).take 11=
      (step 22 [18,11,6,18,9,13,18,9,12,18,u.val] b.val).take 11
    simpa only [q22] using out22
  obtain ⟨c,cc,out23⟩ := caps_forward_prefix width rows hc base hb
    23 (by decide) 11 (by decide) hw11 11 (by decide)
  have ccut : c.val=highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 11 := cc
  have q24 : (rows.getD (base+24) []).take 11=row24 u b c := by
    change (rows.getD (base+24) []).take 11=
      (step 23 ((rows.getD (base+23) []).take 11) c.val).take 11 at out23
    change (rows.getD (base+24) []).take 11=(step 23 (row23 u b) c.val).take 11
    simpa only [q23] using out23
  obtain ⟨d,dd,out24⟩ := caps_forward_prefix width rows hc base hb
    24 (by decide) 11 (by decide) hw11 10 (by decide)
  have dcut : d.val=highCarryAt (rows.getD (base+24) []) (scalarCarry (base+24)) 11 := dd
  have q25 : (rows.getD (base+25) []).take 10=row25 u b c d := by
    change (rows.getD (base+25) []).take 10=
      (step 24 ((rows.getD (base+24) []).take 11) d.val).take 10 at out24
    change (rows.getD (base+25) []).take 10=(step 24 (row24 u b c) d.val).take 10
    simpa only [q24] using out24
  have ports25 := edge_ports width (base+25) _ _
    (actual_edge width rows hc (base+25) (phase_lt base 25 hb (by decide)))
  let e : Fin 2 := ⟨highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 10,
    Nat.lt_succ_of_le (ports25.2.2.2.2.1 10)⟩
  have ecut : e.val=highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 10 := rfl
  have value23 := take_value _ _ 11 10 (by decide) q23
  have gate23 := actual_gate width rows hc (base+23) 10
    (phase_lt base 23 hb (by decide)) (Nat.lt_of_lt_of_le (by decide : 10<11) hw11)
    _ c.val 0 value23 ccut.symm cut23
  have value25 := take_value _ _ 10 9 (by decide) q25
  have gate25 := actual_gate width rows hc (base+25) 9
    (phase_lt base 25 hb (by decide)) (Nat.lt_of_lt_of_le (by decide : 9<11) hw11)
    _ e.val 0 value25 ecut.symm cut25
  exact certificate u b c d e gate23 gate25

theorem caps_original_twelve_six_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=11)
    (hcut : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=1)
    (heighth : (rows.getD (base+13) []).getD 7 0=12)
    (hninth : (rows.getD (base+13) []).getD 8 0=6) :
    False := by
  obtain ⟨hw,prior⟩ := Terminal13TenFourteenNinth.caps_original_ten_fourteen_profile
    width rows hc base hb k11 hentry hfifth hsixth hcut heighth hninth
  exact caps_phase22_eighteen_tail_excluded width rows hc base hb
    (Nat.le_trans (by decide : 11≤12) hw) prior.q22 prior.cut23 prior.cut25

#print axioms caps_phase22_eighteen_tail_excluded
#print axioms caps_original_twelve_six_excluded
end W20ScalarT240.Terminal13SevenElevenClosed
