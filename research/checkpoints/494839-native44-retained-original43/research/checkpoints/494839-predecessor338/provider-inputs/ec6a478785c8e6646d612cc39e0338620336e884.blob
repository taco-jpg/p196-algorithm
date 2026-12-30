import P196.W20ScalarT240.Terminal13LowFifthActual
import P196.W20ScalarT240.Terminal5EightLowFourthAlgebra

/-! A new SAME-word exclusion inside the accepted low phase13 fifth cover.
The next actual column at width at least six contradicts its phase17 inlet.
No finite diagnostic or transition graph is evaluated by this source. -/
namespace W20ScalarT240.Terminal13LowSixZero
open ColumnNormalization Terminal13LowFifth
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem take_getD (q : List Nat) (n i : Nat) (hi : i<n) :
    (q.take n).getD i 0=q.getD i 0 := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte]

private theorem drop_one_getD (q : List Nat) (i : Nat) :
    (q.drop 1).getD i 0=q.getD (i+1) 0 := by cases q <;> rfl

private theorem nonmoving_cell (width t : Nat) (src dst : List Nat)
    (he : edgeB width t src dst=true) (hg : clock t=0) (ha : advance t≠1)
    (i : Nat) (hi : i<width) :
    dst.getD i 0=lowDigitAt src (leftLow t (cut t)) i+
      highDigitAt src (scalarCarry t) i := by
  have h := he
  simp only [edgeB,Bool.and_eq_true,decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨_,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,hout⟩
  simp only [ha,↓reduceIte,Bool.and_eq_true,decide_eq_true_eq] at hout
  have ht : ((rawWindow width t src).take width).getD i 0=dst.getD i 0 :=
    congrArg (fun q : List Nat => q.getD i 0) hout.1
  rw [take_getD _ width i hi] at ht
  have hr := rawWindow_getD width t i src hi
  simp only [hg,↓reduceIte] at hr
  exact ht.symm.trans hr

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

private theorem actual_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (t : Nat) (ht : t<240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) [])=true := by
  simp only [capsB,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hc
  exact hc.2 t (by simpa only [List.mem_range] using ht)


private theorem phase_ports (base : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) :
    clock (base+14)=1 ∧ advance (base+14)≠1 ∧
    clock (base+15)=0 ∧ advance (base+15)≠1 ∧
    clock (base+16)=1 ∧ advance (base+16)=1 := by
  rcases hb with rfl | rfl | rfl <;> decide

private theorem caps_high_bound
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (t : Nat) (ht : t<240) (i : Nat) :
    highCarryAt (rows.getD t []) (scalarCarry t) i≤1 := by
  exact (edge_ports width t _ _ (actual_edge width rows hc t ht)).2.2.2.2.1 i

private theorem low15_prefix (l : Nat) (hl : l≤1) :
    (norm [8,11,6,10,10] l).2=1 := by
  have bits : l=0 ∨ l=1 := by omega
  rcases bits with rfl | rfl <;> rfl

private theorem low16_prefix (l : Nat) (hl : l≤1) :
    (norm [17,2,14,1,2] l).2=0 := by
  have bits : l=0 ∨ l=1 := by omega
  rcases bits with rfl | rfl <;> rfl

private theorem high_chain_two_contradiction (v a u d z e : Nat)
    (hv : v≤12) (ha : a≤1) (hd : d≤1) (he : e≤1)
    (h15 : (v+a)/10=1)
    (hu : u=(v+1)%10+(v+a)%10)
    (hz : z=u%10+(2+(u+d)/10)%10)
    (h17 : (z+e)/10=1) : False := by
  have ub : u≤6 := by
    rw [hu]
    exact Terminal5EightLowFourth.next_fifth_le_six v a hv ha h15
  have dzero : (u+d)/10=0 := by omega
  have urem : u%10=u := Nat.mod_eq_of_lt (by omega)
  rw [dzero,urem] at hz
  have zb : z≤8 := by omega
  have zero : (z+e)/10=0 := by omega
  omega

/-- The contradiction uses only actual edges14,15,16 and the SAME phase17 cut.
The three source rows are not identified or replaced by independent words. -/
theorem caps_phase14_twelve_low_chain_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 6≤width)
    (cell14 : (rows.getD (base+14) []).getD 4 0=12)
    (q15 : (rows.getD (base+15) []).take 5=[8,11,6,10,10])
    (q16 : (rows.getD (base+16) []).take 5=[17,2,14,1,2])
    (cut15 : highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 5=1)
    (cut17 : highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 4=1) :
    False := by
  have next14 : (base+14+1)%240=base+15 := by omega
  have next15 : (base+15+1)%240=base+16 := by omega
  have next16 : (base+16+1)%240=base+17 := by omega
  have e14 : edgeB width (base+14) (rows.getD (base+14) [])
      (rows.getD (base+15) [])=true := by
    simpa only [next14] using actual_edge width rows hc (base+14) (by omega)
  have e15 : edgeB width (base+15) (rows.getD (base+15) [])
      (rows.getD (base+16) [])=true := by
    simpa only [next15] using actual_edge width rows hc (base+15) (by omega)
  have e16 : edgeB width (base+16) (rows.getD (base+16) [])
      (rows.getD (base+17) [])=true := by
    simpa only [next16] using actual_edge width rows hc (base+16) (by omega)
  obtain ⟨g14,m14,g15,m15,g16,m16⟩ := phase_ports base hb
  obtain ⟨len14,_,_,_,high14,_,_,_,_⟩ := edge_ports width (base+14) _ _ e14
  obtain ⟨len15,_,_,_,high15,_,_,_,_⟩ := edge_ports width (base+15) _ _ e15
  obtain ⟨len16,len17,_,_,high16,_,_,_,_⟩ := edge_ports width (base+16) _ _ e16
  have i5 : 5<width := by omega
  have i4 : 4<width := by omega
  have cell16 : (rows.getD (base+16) []).getD 4 0=2 := by
    have h : ((rows.getD (base+16) []).take 5).getD 4 0=2 :=
      congrArg (fun q : List Nat => q.getD 4 0) q16
    rw [take_getD _ 5 4 (by decide)] at h
    exact h
  have lo15 : lowCarryAt (rows.getD (base+15) [])
      (leftLow (base+15) (cut (base+15))) 5=1 := by
    change (norm ((rows.getD (base+15) []).take 5)
      (leftLow (base+15) (cut (base+15)))).2=1
    rw [q15]
    exact low15_prefix _ (leftLow_le_one _ _)
  have lo16 : lowCarryAt (rows.getD (base+16) [])
      (leftLow (base+16) (cut (base+16))) 5=0 := by
    change (norm ((rows.getD (base+16) []).take 5)
      (leftLow (base+16) (cut (base+16)))).2=0
    rw [q16]
    exact low16_prefix _ (leftLow_le_one _ _)
  have c14 := shifted_cell width (base+14) _ _ e14 g14 m14 5 (by decide) i5
  have ld14 := lowDigitAt_eq (rows.getD (base+14) [])
    (leftLow (base+14) (cut (base+14))) 5 (by rw [len14]; exact i5)
  have hd14 := highDigitAt_eq (rows.getD (base+14) [])
    (scalarCarry (base+14)) 4 (by rw [len14]; exact i4)
  rw [ld14,hd14,cell14] at c14
  have previous_bound :
      (12+highCarryAt (rows.getD (base+14) []) (scalarCarry (base+14)) 5)%10≤3 := by
    have bound := high14 5
    omega
  have vbound : (rows.getD (base+15) []).getD 5 0≤12 := by
    rw [c14]
    exact Nat.add_le_add
      (Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0<10))) previous_bound
  have c15 := nonmoving_cell width (base+15) _ _ e15 g15 m15 5 i5
  have ld15 := lowDigitAt_eq (rows.getD (base+15) [])
    (leftLow (base+15) (cut (base+15))) 5 (by rw [len15]; exact i5)
  have hd15 := highDigitAt_eq (rows.getD (base+15) [])
    (scalarCarry (base+15)) 5 (by rw [len15]; exact i5)
  rw [ld15,hd15,lo15] at c15
  have rec15 := highCarryAt_eq (rows.getD (base+15) [])
    (scalarCarry (base+15)) 5 (by rw [len15]; exact i5)
  have c16 := moving_cell width (base+16) _ _ e16 g16 m16 4 i5
  have ld16 := lowDigitAt_eq (rows.getD (base+16) [])
    (leftLow (base+16) (cut (base+16))) 5 (by rw [len16]; exact i5)
  have hd16 := highDigitAt_eq (rows.getD (base+16) [])
    (scalarCarry (base+16)) 4 (by rw [len16]; exact i4)
  have rec16 := highCarryAt_eq (rows.getD (base+16) [])
    (scalarCarry (base+16)) 5 (by rw [len16]; exact i5)
  rw [ld16,hd16,lo16,cell16,rec16] at c16
  simp only [Nat.add_zero] at c16
  have rec17 := highCarryAt_eq (rows.getD (base+17) [])
    (scalarCarry (base+17)) 4 (by rw [len17]; exact i4)
  exact high_chain_two_contradiction
    ((rows.getD (base+15) []).getD 5 0)
    (highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 6)
    ((rows.getD (base+16) []).getD 5 0)
    (highCarryAt (rows.getD (base+16) []) (scalarCarry (base+16)) 6)
    ((rows.getD (base+17) []).getD 4 0)
    (highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 5)
    vbound (high15 6) (high16 6)
    (caps_high_bound width rows hc (base+17) (by omega) 5)
    (rec15.symm.trans cut15) c15 c16 (rec17.symm.trans cut17)

private theorem six_zero_data (k b c d e : Nat) (q14 q15 q16 q17 : List Nat)
    (profile : Profile k 6 0 b c d e q14 q15 q16 q17) :
    c=1 ∧ e=1 ∧ q14=[17,12,12,16,12] ∧
      q15=[8,11,6,10,10] ∧ q16=[17,2,14,1,2] := by
  rcases profile with p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · rcases p with ⟨_hk,_hv,_ha,hc,he,h14,h15,h16,_h17⟩
    exact ⟨hc,he,h14,h15,h16⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega

theorem caps_phase13_six_low_cut_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 6≤width) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (cell13 : (rows.getD (base+13) []).getD 4 0=6)
    (cut13 : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 5=0) :
    False := by
  obtain ⟨k,v,a,b,c,d,e,_ka,vv,aa,_ba,ca,_da,ea,_q13,profile⟩ :=
    caps_phase13_low_fifth_profile width rows hc base hb (by omega) k11 hentry
  have vv6 : v.val=6 := vv.trans cell13
  have aa0 : a.val=0 := aa.trans cut13
  rw [vv6,aa0] at profile
  obtain ⟨cc1,ee1,q14,q15,q16⟩ := six_zero_data _ _ _ _ _ _ _ _ _ profile
  have cell14 : (rows.getD (base+14) []).getD 4 0=12 := by
    have h : ((rows.getD (base+14) []).take 5).getD 4 0=12 :=
      congrArg (fun q : List Nat => q.getD 4 0) q14
    rw [take_getD _ 5 4 (by decide)] at h
    exact h
  exact caps_phase14_twelve_low_chain_excluded width rows hc base hb hw
    cell14 q15 q16 (ca.symm.trans cc1) (ea.symm.trans ee1)

def LowFifthCover (v a : Nat) : Prop :=
  (v=1 ∧ a=1) ∨ (v=2 ∧ a=0) ∨ (v=3 ∧ a=0) ∨ (v=4 ∧ a=0) ∨
  (v=6 ∧ a=1) ∨ (v=7 ∧ a=1) ∨ (v=8 ∧ a=1)

theorem caps_phase13_zero_fifth_refined
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 6≤width) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (cut13four : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4=0) :
    LowFifthCover ((rows.getD (base+13) []).getD 4 0)
      (highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 5) := by
  have cover := caps_phase13_low_fifth_cover width rows hc base hb (by omega) k11 hentry
  rw [cut13four] at cover
  rcases cover with low | high
  · rcases low.2 with p1 | p2 | p3 | p4 | p60 | p61 | p7 | p8
    · exact Or.inl p1
    · exact Or.inr (Or.inl p2)
    · exact Or.inr (Or.inr (Or.inl p3))
    · exact Or.inr (Or.inr (Or.inr (Or.inl p4)))
    · exact False.elim (caps_phase13_six_low_cut_excluded width rows hc base hb hw
        k11 hentry p60.1 p60.2)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl p61))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl p7)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr p8)))))
  · omega

#print axioms caps_phase14_twelve_low_chain_excluded
#print axioms caps_phase13_six_low_cut_excluded
#print axioms caps_phase13_zero_fifth_refined
end W20ScalarT240.Terminal13LowSixZero
