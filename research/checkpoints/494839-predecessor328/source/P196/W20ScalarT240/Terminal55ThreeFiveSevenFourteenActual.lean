import P196.W20ScalarT240.Terminal55ThreeFiveSevenActual
import P196.W20ScalarT240.Terminal56SixFifteenEightHighClosedActual

namespace W20ScalarT240.Terminal55ThreeFiveSevenFourteen
open ColumnNormalization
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

private theorem take_value (q p : List Nat) (n i : Nat) (hi : i<n)
    (hp : q.take n=p) : q.getD i 0=p.getD i 0 := by
  have value : (q.take n).getD i 0=p.getD i 0 :=
    congrArg (fun s : List Nat => s.getD i 0) hp
  simpa only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte] using value

private theorem take_getD (q : List Nat) (n i : Nat) (hi : i<n) :
    (q.take n).getD i 0=q.getD i 0 := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte]

private theorem shifted_cell (width t : Nat) (src dst : List Nat)
    (he : edgeB width t src dst=true) (hg : clock t=1) (ha : advance t≠1)
    (i : Nat) (hi0 : 0<i) (hi : i<width) :
    dst.getD i 0=lowDigitAt src (leftLow t (cut t)) i+
      highDigitAt src (scalarCarry t) (i-1) := by
  have h := he
  simp only [edgeB,Bool.and_eq_true,decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨_,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,hout⟩
  simp only [ha,↓reduceIte,Bool.and_eq_true,decide_eq_true_eq] at hout
  have ht : ((rawWindow width t src).take width).getD i 0=dst.getD i 0 :=
    congrArg (fun q : List Nat => q.getD i 0) hout.1
  rw [take_getD _ width i hi] at ht
  have hr := rawWindow_getD width t i src hi
  simp only [hg,Nat.one_ne_zero,show i≠0 by omega,↓reduceIte] at hr
  exact ht.symm.trans hr

private theorem prefix_width (q p : List Nat) (width n : Nat)
    (hq : q.length=width) (hp : q.take n=p) (hn : p.length=n) : n≤width := by
  have h := congrArg List.length hp
  rw [List.length_take,hq,hn] at h
  omega

private theorem getD_bound (q : List Nat) (i : Nat)
    (hq : ∀ x∈q, x≤18) : q.getD i 0≤18 := by
  induction q generalizing i with
  | nil => simp
  | cons x xs ih =>
    cases i with
    | zero => exact hq x (by simp)
    | succ i =>
      exact ih i (by
        intro y hy
        exact hq y (by simp only [List.mem_cons]; exact Or.inr hy))

private theorem saturated (l h : Nat) (hl : l≤9) (hh : h≤5)
    (image : 14=l+h) : l=9 ∧ h=5 := by
  omega

private theorem fifth_selected (x h : Nat) (hx : x=4 ∨ x=13)
    (hh : h≤1) (image : (x+h)%10=5) : x=4 ∧ h=1 := by
  rcases hx with rfl | rfl
  · have small : 4+h<10 := by omega
    rw [Nat.mod_eq_of_lt small] at image
    exact ⟨rfl,by omega⟩
  · have reduced : (13+h)%10=3+h := by omega
    rw [reduced] at image
    omega

private theorem four_low_zero (l : Nat) (hl : l≤1) : (4+l)/10=0 := by
  omega

private theorem sixth_selected (x h : Nat) (hx : x≤18) (hh : h≤1)
    (image : x%10=9) (cut : (x+h)/10=1) : x=9 ∧ h=1 := by
  omega

private theorem seventh_selected (x h r : Nat)
    (hx : x≤18) (hh : h≤1) (hr : r≤7)
    (image : r=x%10) (cut : (x+h)/10=1) : x=10+r := by
  omega

private theorem low_values_bound (t : Nat) (ht : t∈[9,10,11,12,13,14]) :
    t≤14 := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  omega

private theorem source_low_values (r alpha g t : Nat)
    (h : Terminal56SixFifteenEightSeventh.SourcePairs r alpha g t) (ht : t≤14) :
    r∈[0,1,2,4,5,6,7] := by
  simp only [Terminal56SixFifteenEightSeventh.SourcePairs,List.mem_cons,
    List.not_mem_nil,or_false,Prod.mk.injEq] at h ⊢
  omega

private theorem values_bound (r : Nat) (hr : r∈[0,1,2,4,5,6,7]) : r≤7 := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  omega

private theorem add_ten_values (r : Nat) (hr : r∈[0,1,2,4,5,6,7]) :
    10+r∈[10,11,12,14,15,16,17] := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr ⊢
  omega

structure IncomingProfile (rows : List (List Nat)) (base : Nat) : Prop where
  q55 : (rows.getD (base+55) []).take 6=[7,6,3,5,7,14]
  fifth54 : (rows.getD (base+54) []).getD 4 0=4
  cut54five : highCarryAt (rows.getD (base+54) []) (scalarCarry (base+54)) 5=1
  sixth54 : (rows.getD (base+54) []).getD 5 0=9
  cut54six : highCarryAt (rows.getD (base+54) []) (scalarCarry (base+54)) 6=1
  low54five : lowCarryAt (rows.getD (base+54) [])
    (leftLow (base+54) (cut (base+54))) 5=0
  low54six : lowCarryAt (rows.getD (base+54) [])
    (leftLow (base+54) (cut (base+54))) 6=0
  reflected54 : highDigitAt (rows.getD (base+54) []) (scalarCarry (base+54)) 4=5
  low_sixth54 : lowDigitAt (rows.getD (base+54) [])
    (leftLow (base+54) (cut (base+54))) 5=9

/-- Equality at the accepted shifted54 bound fixes the SAME source
fifth and sixth coefficients and both genuine reverse-carry cuts. -/
theorem caps_phase55_three_five_seven_fourteen_incoming
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h55 : (rows.getD (base+55) []).take 6=[7,6,3,5,7,14]) :
    IncomingProfile rows base := by
  have edge54 := actual_edge width rows hc (base+54)
    (phase_lt base 54 hb (by decide))
  have next54 := (phase_facts base 54 hb (by decide)).2.1
  rw [next54] at edge54
  have ports := edge_ports width (base+54) _ _ edge54
  have hw6 := prefix_width _ _ width 6 ports.2.1 h55 (by rfl)
  have h55five : (rows.getD (base+55) []).take 5=[7,6,3,5,7] := by
    have cropped := congrArg (List.take 5) h55
    simpa only [List.take_take] using cropped
  have prior := Terminal55ThreeFiveSeven.caps_phase55_three_five_seven_incoming
    width rows hc base hb hw6 h55five
  have hi4 : 4<(rows.getD (base+54) []).length := by
    rw [ports.1]
    exact Nat.lt_of_lt_of_le (by decide : 4<6) hw6
  have hi5 : 5<(rows.getD (base+54) []).length := by
    rw [ports.1]
    exact Nat.lt_of_lt_of_le (by decide : 5<6) hw6
  have clock54 : clock (base+54)=1 := by
    rcases hb with rfl | rfl | rfl <;> rfl
  have advance54 : advance (base+54)≠1 := by
    rcases hb with rfl | rfl | rfl <;> decide
  have value55 : (rows.getD (base+55) []).getD 5 0=14 :=
    take_value _ _ 6 5 (by decide) h55
  have linked := shifted_cell width (base+54) _ _ edge54 clock54 advance54
    5 (by decide) (Nat.lt_of_lt_of_le (by decide : 5<6) hw6)
  rw [value55] at linked
  have equal := saturated _ _
    (Nat.le_of_lt_succ (lowDigitAt_lt_ten _ _ 5 hi5)) prior.2.1 linked
  have reflected := highDigitAt_eq (rows.getD (base+54) [])
    (scalarCarry (base+54)) 4 hi4
  have fixed5 := fifth_selected _ _ prior.1 (ports.2.2.2.2.1 5)
    (reflected.symm.trans equal.2)
  have low5 : lowCarryAt (rows.getD (base+54) [])
      (leftLow (base+54) (cut (base+54))) 5=0 := by
    rw [lowCarryAt_succ _ _ 4 hi4,fixed5.1]
    exact four_low_zero _ (ports.2.2.2.1 4)
  have mod6 : (rows.getD (base+54) []).getD 5 0%10=9 := by
    have h := equal.1
    rw [lowDigitAt_eq _ _ 5 hi5,low5,Nat.add_zero] at h
    exact h
  have reverse5 := highCarryAt_eq (rows.getD (base+54) [])
    (scalarCarry (base+54)) 5 hi5
  have fixed6 := sixth_selected _ _
    (getD_bound _ 5 ports.2.2.1) (ports.2.2.2.2.1 6) mod6
    (reverse5.symm.trans fixed5.2)
  have low6 : lowCarryAt (rows.getD (base+54) [])
      (leftLow (base+54) (cut (base+54))) 6=0 := by
    rw [lowCarryAt_succ _ _ 5 hi5,fixed6.1,low5]
  exact {
    q55 := h55
    fifth54 := fixed5.1
    cut54five := fixed5.2
    sixth54 := fixed6.1
    cut54six := fixed6.2
    low54five := low5
    low54six := low6
    reflected54 := equal.2
    low_sixth54 := equal.1 }

private theorem seventh_source
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw7 : 7≤width)
    (p : IncomingProfile rows base)
    (hr : (rows.getD (base+55) []).getD 6 0≤7) :
    (rows.getD (base+54) []).getD 6 0=10+(rows.getD (base+55) []).getD 6 0 := by
  have edge54 := actual_edge width rows hc (base+54)
    (phase_lt base 54 hb (by decide))
  have next54 := (phase_facts base 54 hb (by decide)).2.1
  rw [next54] at edge54
  have ports := edge_ports width (base+54) _ _ edge54
  have hi5 : 5<(rows.getD (base+54) []).length := by
    rw [ports.1]
    exact Nat.lt_of_lt_of_le (by decide : 5<7) hw7
  have hi6 : 6<(rows.getD (base+54) []).length := by
    rw [ports.1]
    exact Nat.lt_of_lt_of_le (by decide : 6<7) hw7
  have clock54 : clock (base+54)=1 := by
    rcases hb with rfl | rfl | rfl <;> rfl
  have advance54 : advance (base+54)≠1 := by
    rcases hb with rfl | rfl | rfl <;> decide
  have previous : highDigitAt (rows.getD (base+54) [])
      (scalarCarry (base+54)) 5=0 := by
    rw [highDigitAt_eq _ _ 5 hi5,p.sixth54,p.cut54six]
  have image := shifted_cell width (base+54) _ _ edge54 clock54 advance54
    6 (by decide) (Nat.lt_of_lt_of_le (by decide : 6<7) hw7)
  rw [previous,Nat.add_zero,lowDigitAt_eq _ _ 6 hi6,p.low54six,Nat.add_zero] at image
  have reverse6 := highCarryAt_eq (rows.getD (base+54) [])
    (scalarCarry (base+54)) 6 hi6
  exact seventh_selected _ _ _ (getD_bound _ 6 ports.2.2.1)
    (ports.2.2.2.2.1 7) hr image (reverse6.symm.trans p.cut54six)

def LowPrior (width : Nat) (rows : List (List Nat)) (base : Nat) : Prop :=
  ∃ i : Fin 2, ∃ y z : Fin 19, ∃ g A B C D : Fin 2, ∃ v : Fin 19, ∃ f : Fin 2,
  ∃ r s t u w : Fin 19, ∃ alpha beta a b c : Fin 2,
    Terminal56SixFifteenEightHighClosed.LowProfile
      width rows base i y z g A B C D v f r s t u w alpha beta a b c

structure OriginalProfile (width : Nat) (rows : List (List Nat)) (base : Nat) : Prop where
  prior : LowPrior width rows base
  incoming : IncomingProfile rows base
  seventh55_values : (rows.getD (base+55) []).getD 6 0∈[0,1,2,4,5,6,7]
  seventh54 : (rows.getD (base+54) []).getD 6 0=
    10+(rows.getD (base+55) []).getD 6 0

/-- The original low58 caller retains its entire accepted future while
adding the actual54 coefficient/carry saturation and seventh-column inverse. -/
theorem caps_phase56_six_fifteen_eight_incoming54
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h15 : (rows.getD (base+56) []).getD 4 0=15)
    (h8 : (rows.getD (base+56) []).getD 5 0=8) :
    OriginalProfile width rows base := by
  obtain ⟨i,y,z,g,A,B,C,D,v,f,r,s,t,u,w,alpha,beta,a,b,c,p⟩ :=
    Terminal56SixFifteenEightHighClosed.caps_phase56_six_fifteen_eight_low_profile
      width rows hc base hb h56 h15 h8
  have q55six : (rows.getD (base+55) []).take 6=[7,6,3,5,7,14] := by
    have cropped := congrArg (List.take 6) p.prior.q55
    simpa only [List.take_take] using cropped
  have incoming := caps_phase55_three_five_seven_fourteen_incoming
    width rows hc base hb q55six
  have rvalues := source_low_values _ _ _ _ p.prior.source (low_values_bound _ p.values)
  have actual_values : (rows.getD (base+55) []).getD 6 0∈[0,1,2,4,5,6,7] := by
    simpa only [p.prior.rval] using rvalues
  have edge55 := actual_edge width rows hc (base+55)
    (phase_lt base 55 hb (by decide))
  have ports55 := edge_ports width (base+55) _ _ edge55
  have hw7 := prefix_width _ _ width 7 ports55.1 p.prior.q55 (by rfl)
  have linked := seventh_source width rows hc base hb hw7 incoming
    (values_bound _ actual_values)
  exact {
    prior := ⟨i,y,z,g,A,B,C,D,v,f,r,s,t,u,w,alpha,beta,a,b,c,p⟩
    incoming := incoming
    seventh55_values := actual_values
    seventh54 := linked }

theorem caps_phase56_six_fifteen_eight_seventh54_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h15 : (rows.getD (base+56) []).getD 4 0=15)
    (h8 : (rows.getD (base+56) []).getD 5 0=8) :
    (rows.getD (base+54) []).getD 6 0∈[10,11,12,14,15,16,17] := by
  have p := caps_phase56_six_fifteen_eight_incoming54 width rows hc base hb h56 h15 h8
  rw [p.seventh54]
  exact add_ten_values _ p.seventh55_values

#print axioms caps_phase55_three_five_seven_fourteen_incoming
#print axioms caps_phase56_six_fifteen_eight_incoming54
#print axioms caps_phase56_six_fifteen_eight_seventh54_values
end W20ScalarT240.Terminal55ThreeFiveSevenFourteen
