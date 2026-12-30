import P196.W20ScalarT240.Terminal21FifteenClosed
import P196.W20ScalarT240.Terminal21TripleFutureActual
import P196.W20ScalarT240.Terminal13LowFifthActual
import P196.W20ScalarT240.Terminal11LowWidthBoundary

namespace W20ScalarT240.Terminal17NineLowClosed
open ExceptionalPrefix Terminal76Boundary ActualPrefixForward ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row18 : List Nat := (step 17 [10,7,6,9] 0).take 4
def row19 (b : Fin 2) : List Nat := (step 18 row18 b.val).take 4
def row20 (b c : Fin 2) : List Nat := (step 19 (row19 b) c.val).take 4
def row21 (b c d : Fin 2) : List Nat := (step 20 (row20 b c) d.val).take 3

theorem trace_certificate : ∀ b c d : Fin 2,
    row18=[1,15,12,18] ∧
    row19 b=[6,7,9,12] ∧
    row20 b c=[12,15,9,4+c.val] ∧
    row21 b c d=[9,5,14+c.val] := by
  decide +kernel

private theorem take_value (q p : List Nat) (n i : Nat) (hi : i<n)
    (hp : q.take n=p) : q.getD i 0=p.getD i 0 := by
  have value : (q.take n).getD i 0=p.getD i 0 :=
    congrArg (fun s : List Nat => s.getD i 0) hp
  simpa only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte] using value

private theorem entry_fourteen_bit (c e : Nat) (hc : c≤1)
    (h : Terminal21TripleFuture.Entry (14+c) e) : c=1 := by
  unfold Terminal21TripleFuture.Entry at h
  omega

def ReturnProfile (rows : List (List Nat)) (base : Nat) : Prop :=
  ∃ b c d : Fin 2,
    b.val=highCarryAt (rows.getD (base+18) []) (scalarCarry (base+18)) 4 ∧
    c.val=highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 4 ∧
    d.val=highCarryAt (rows.getD (base+20) []) (scalarCarry (base+20)) 4 ∧
    (rows.getD (base+18) []).take 4=[1,15,12,18] ∧
    (rows.getD (base+19) []).take 4=[6,7,9,12] ∧
    (rows.getD (base+20) []).take 4=[12,15,9,4+c.val] ∧
    (rows.getD (base+21) []).take 3=[9,5,14+c.val]

theorem caps_phase17_10769_cut_zero_return
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 4≤width)
    (hentry : (rows.getD (base+17) []).take 4=[10,7,6,9])
    (hcut : highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 4=0) :
    ReturnProfile rows base := by
  obtain ⟨a,aa,e17⟩ := caps_forward_prefix width rows hc base hb
    17 (by decide) 4 (by decide) hw 4 (by decide)
  have acut : a.val=highCarryAt (rows.getD (base+17) [])
      (scalarCarry (base+17)) 4 := aa
  have a0 : a.val=0 := acut.trans hcut
  have q18 : (rows.getD (base+18) []).take 4=row18 := by
    change (rows.getD (base+18) []).take 4=
      (step 17 ((rows.getD (base+17) []).take 4) a.val).take 4 at e17
    simpa only [hentry,a0,row18] using e17
  obtain ⟨b,ba,e18⟩ := caps_forward_prefix width rows hc base hb
    18 (by decide) 4 (by decide) hw 4 (by decide)
  have bcut : b.val=highCarryAt (rows.getD (base+18) [])
      (scalarCarry (base+18)) 4 := ba
  have q19 : (rows.getD (base+19) []).take 4=row19 b := by
    change (rows.getD (base+19) []).take 4=
      (step 18 ((rows.getD (base+18) []).take 4) b.val).take 4 at e18
    simpa only [q18,row19] using e18
  obtain ⟨c,ca,e19⟩ := caps_forward_prefix width rows hc base hb
    19 (by decide) 4 (by decide) hw 4 (by decide)
  have ccut : c.val=highCarryAt (rows.getD (base+19) [])
      (scalarCarry (base+19)) 4 := ca
  have q20 : (rows.getD (base+20) []).take 4=row20 b c := by
    change (rows.getD (base+20) []).take 4=
      (step 19 ((rows.getD (base+19) []).take 4) c.val).take 4 at e19
    simpa only [q19,row20] using e19
  obtain ⟨d,da,e20⟩ := caps_forward_prefix width rows hc base hb
    20 (by decide) 4 (by decide) hw 3 (by decide)
  have dcut : d.val=highCarryAt (rows.getD (base+20) [])
      (scalarCarry (base+20)) 4 := da
  have q21 : (rows.getD (base+21) []).take 3=row21 b c d := by
    change (rows.getD (base+21) []).take 3=
      (step 20 ((rows.getD (base+20) []).take 4) d.val).take 3 at e20
    simpa only [q20,row21] using e20
  have result := trace_certificate b c d
  exact ⟨b,c,d,bcut,ccut,dcut,q18.trans result.1,q19.trans result.2.1,
    q20.trans result.2.2.1,q21.trans result.2.2.2⟩

theorem caps_phase17_10769_cut_zero_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 5≤width)
    (hentry : (rows.getD (base+17) []).take 4=[10,7,6,9])
    (hcut : highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 4=0) :
    False := by
  obtain ⟨b,c,d,_bcut,_ccut,_dcut,_q18,_q19,_q20,q21⟩ :=
    caps_phase17_10769_cut_zero_return width rows hc base hb
      (Nat.le_trans (by decide) hw) hentry hcut
  have prior := Terminal21TripleFuture.caps_phase21_triple_profile width rows hc base hb
  have selected : Terminal21TripleFuture.Entry
      ((rows.getD (base+21) []).getD 2 0)
      (highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 3) :=
    prior.2.1
  have value21 : (rows.getD (base+21) []).getD 2 0=14+c.val :=
    take_value _ _ 3 2 (by decide) q21
  rw [value21] at selected
  have c1 := entry_fourteen_bit c.val _ (Nat.le_of_lt_succ c.isLt) selected
  have fixed21 : (rows.getD (base+21) []).take 3=[9,5,15] := by
    simpa only [c1] using q21
  exact Terminal21FifteenClosed.caps_phase21_fifteen_excluded
    width rows hc base hb hw fixed21

private theorem prior_three_seven
    (k v a b c d e : Nat) (q14 q15 q16 q17 : List Nat)
    (hv : v=3 ∨ v=7)
    (p : Terminal13LowFifth.Profile k v a b c d e q14 q15 q16 q17) :
    (k=0 ∧ c=0 ∧ q15=[8,11,6,10,13] ∧
      q16=[17,2,14,1,7] ∧ q17=[10,7,6,8]) ∨
    (k=0 ∧ c=1 ∧ e=0 ∧ q17=[10,7,6,9]) := by
  rcases p with p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p
  · omega
  · omega
  · obtain ⟨k0,_,_,c0,_q14,q15,q16,q17⟩ := p
    exact Or.inl ⟨k0,c0,q15,q16,q17⟩
  · obtain ⟨k0,_,_,c1,e0,_q14,_q15,_q16,q17⟩ := p
    exact Or.inr ⟨k0,c1,e0,q17⟩
  · omega
  · omega
  · omega
  · omega
  · obtain ⟨k0,_,_,c0,_q14,q15,q16,q17⟩ := p
    exact Or.inl ⟨k0,c0,q15,q16,q17⟩
  · obtain ⟨k0,_,_,c1,e0,_q14,_q15,_q16,q17⟩ := p
    exact Or.inr ⟨k0,c1,e0,q17⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega

theorem caps_low11_phase13_three_seven_low_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=3 ∨
      (rows.getD (base+13) []).getD 4 0=7) :
    highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4=0 ∧
    highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 5=0 ∧
    (rows.getD (base+15) []).take 5=[8,11,6,10,13] ∧
    (rows.getD (base+16) []).take 5=[17,2,14,1,7] ∧
    (rows.getD (base+17) []).take 4=[10,7,6,8] := by
  have hw6 := Terminal11LowWidthBoundary.caps_low11_width_six
    width rows hc base hb k11 hentry
  have hw : 5≤width := Nat.le_trans (by decide) hw6
  obtain ⟨k,v,a,b,c,d,e,ka,vv,_aa,_ba,ca,_da,ea,_q13,p⟩ :=
    Terminal13LowFifth.caps_phase13_low_fifth_profile
      width rows hc base hb hw k11 hentry
  have hv : v.val=3 ∨ v.val=7 := by
    rcases hfifth with three | seven
    · exact Or.inl (vv.trans three)
    · exact Or.inr (vv.trans seven)
  have selected := prior_three_seven k.val v.val a.val b.val c.val d.val e.val
    _ _ _ _ hv p
  rcases selected with good | bad
  · obtain ⟨k0,c0,q15,q16,q17⟩ := good
    exact ⟨ka.symm.trans k0,ca.symm.trans c0,q15,q16,q17⟩
  · obtain ⟨_k0,_c1,e0,q17⟩ := bad
    exact False.elim (caps_phase17_10769_cut_zero_excluded
      width rows hc base hb hw q17 (ea.symm.trans e0))

#print axioms trace_certificate
#print axioms caps_phase17_10769_cut_zero_return
#print axioms caps_phase17_10769_cut_zero_excluded
#print axioms caps_low11_phase13_three_seven_low_profile
end W20ScalarT240.Terminal17NineLowClosed
