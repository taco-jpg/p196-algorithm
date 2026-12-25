import P196.W20ScalarT240.StationaryNineTail
import P196.W20ScalarT240.PrefixWindowCaps
import P196.W20ScalarT240.HeadDomains
import P196.W20ScalarT240.WidthFive
import P196.W20ScalarT240.JointPhysical

/-!
A sharp original42-to43 boundary exclusion used by the D14 investigation.
The target prefix [11,12,10,7,4] forces the SAME source42 fourth14,
fifth9 and actual depth5 high carry0. Its actual depth5 low carry is1.
An actual target43 depth5 high carry0 then contradicts StationaryNineTail.

The finite argument is symbolic arithmetic on four observed coordinates.
No prefix census, independent suffix inlet, scalar-period assumption or
whole-D14 exclusion is asserted. The actual wrapper retains all three
original offsets separately. StationaryNineTail remains a pending
official-replay dependency; this new source is uncompiled and unreplayed.

Structural/list/guard projections are credited copies of PrefixWindowCaps,
JointPhysical and the reviewed Terminal48B14Head/Terminal43BTenCut sources.
The new inverse is separate from the existing [11,12,10,5,2] boundary cut.
-/
namespace W20ScalarT240.Terminal43SevenFourCut
open ExceptionalPrefix PrefixWindow45 JointChargeSupport

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

private theorem stationary_output (t : Nat) (Q Z : List Nat) (c : Nat)
    (ha : advance t≠1) (he : partialEdgeB t Q Z c=true) :
    partialRaw t Q c=Z := by
  simp only [partialEdgeB,if_neg ha,Bool.and_eq_true,decide_eq_true_eq] at he
  exact he.2

private theorem coordinates42five (a z x y c : Nat) (dst : List Nat)
    (he : partialEdgeB 42 [4,a,z,x,y] dst c=true) :
    dst.getD 1 0=a%10+(4+(a+(z+(x+(y+c)/10)/10)/10)/10)%10 ∧
    dst.getD 2 0=(z+a/10)%10+(a+(z+(x+(y+c)/10)/10)/10)%10 ∧
    dst.getD 3 0=(x+(z+a/10)/10)%10+(z+(x+(y+c)/10)/10)%10 ∧
    dst.getD 4 0=(y+(x+(z+a/10)/10)/10)%10+(x+(y+c)/10)%10 := by
  have hout := stationary_output 42 [4,a,z,x,y] dst c (by decide) he
  rw [←hout]
  exact ⟨rfl,rfl,rfl,rfl⟩

/-- The original five-cell edge fixes the SAME source fourth, fifth and
omitted-suffix high carry. No full-row realization is asserted here. -/
theorem phase42_ten_seven_four_forces_nine
    (a z x y c : Nat)
    (ha : a≤18) (hz : z≤18) (hx : x≤18) (hy : y≤18) (hc : c≤1)
    (he : partialEdgeB 42 [4,a,z,x,y] [11,12,10,7,4] c=true) :
    x=14 ∧ y=9 ∧ c=0 := by
  have h4 : (y+c)/10≤1 := by omega
  have h3 : (x+(y+c)/10)/10≤1 := by omega
  have h2 : (z+(x+(y+c)/10)/10)/10≤1 := by omega
  have h1 : (a+(z+(x+(y+c)/10)/10)/10)/10≤1 := by omega
  have b3 : (x+(y+c)/10)/10=0 ∨ (x+(y+c)/10)/10=1 := by omega
  have b2 : (z+(x+(y+c)/10)/10)/10=0 ∨
      (z+(x+(y+c)/10)/10)/10=1 := by omega
  have b1 : (a+(z+(x+(y+c)/10)/10)/10)/10=0 ∨
      (a+(z+(x+(y+c)/10)/10)/10)/10=1 := by omega
  obtain ⟨e1,e2,e3,e4⟩ := coordinates42five a z x y c [11,12,10,7,4] he
  change 12=a%10+(4+(a+(z+(x+(y+c)/10)/10)/10)/10)%10 at e1
  change 10=(z+a/10)%10+(a+(z+(x+(y+c)/10)/10)/10)%10 at e2
  change 7=(x+(z+a/10)/10)%10+(z+(x+(y+c)/10)/10)%10 at e3
  change 4=(y+(x+(z+a/10)/10)/10)%10+(x+(y+c)/10)%10 at e4
  have ha' : a=8 ∨ a=17 := by
    rcases b1 with h | h <;> rw [h] at e1 <;> omega
  have hz' : z=2 ∨ z=11 := by
    rcases ha' with rfl | rfl <;>
      rcases b2 with h | h <;> rw [h] at e2 <;> omega
  have hx' : x=5 ∨ x=14 := by
    rcases ha' with rfl | rfl <;>
      rcases hz' with rfl | rfl <;>
      rcases b3 with h | h <;> simp [h] at e3 <;> omega
  have hlo2 : a/10≤1 := by omega
  have hlo3 : (z+a/10)/10≤1 := by omega
  rcases hx' with rfl | rfl
  · have hlo4 : (5+(z+a/10)/10)/10=0 := by omega
    have hhi4 : 5≤(5+(y+c)/10)%10 := by omega
    rw [hlo4] at e4
    omega
  · have hlo4 : (14+(z+a/10)/10)/10=1 := by omega
    have hhi4 : (14+(y+c)/10)%10=4+(y+c)/10 := by omega
    rw [hlo4,hhi4] at e4
    exact ⟨rfl,by omega,by omega⟩

private theorem take_succ_getD (Q : List Nat) (n : Nat) (hn : n<Q.length) :
    Q.take (n+1)=Q.take n ++ [Q.getD n 0] := by
  have hg : Q.getD n 0=Q[n]'hn := by
    simp only [List.getD_eq_getElem?_getD,List.getD_getElem?,dif_pos hn]
  simpa only [hg] using List.take_succ_eq_append_getElem hn

private theorem five_prefix (Q : List Nat) (hQ : 5≤Q.length) :
    Q.take 5=[Q.getD 0 0,Q.getD 1 0,Q.getD 2 0,Q.getD 3 0,Q.getD 4 0] := by
  rw [take_succ_getD Q 4 (by omega),take_succ_getD Q 3 (by omega),
    take_succ_getD Q 2 (by omega),take_succ_getD Q 1 (by omega),
    take_succ_getD Q 0 (by omega)] <;> rfl

private theorem partial_bounds (t : Nat) (Q Z : List Nat) (c : Nat)
    (he : partialEdgeB t Q Z c=true) :
    (∀ x∈Q,x≤18) ∧ c≤1 := by
  simp only [partialEdgeB,Bool.and_eq_true,decide_eq_true_eq] at he
  refine ⟨?_,he.1.1.2⟩
  intro x hx
  exact of_decide_eq_true (List.all_eq_true.mp he.1.1.1.1.2 x hx)

private theorem caps_edge_at (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (t : Nat) (ht : t<240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) [])=true := by
  have hh := hc
  simp only [capsB,Bool.and_eq_true,decide_eq_true_eq] at hh
  exact List.all_eq_true.mp hh.2 t (List.mem_range.mpr ht)

/-- The actual original43 prefix cannot have actual depth5 high carry0.
No B14/D14 premise or independent prefix carry occurs in this statement. -/
theorem caps_phase43_ten_seven_four_zero_inlet_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h43 : (rows.getD (b+43) []).take 5=[11,12,10,7,4])
    (hzero : highCarry (b+43) (rows.getD (b+43) []) 5=0) : False := by
  let Q (s : Nat) := rows.getD (b+s) []
  let k := highCarry (b+42) (Q 42) 5
  have hw5 := caps_width_five width rows hc
  have hlen42 : (Q 42).length=width :=
    (caps_head_data width rows hc (b+42) (by omega)).source_length
  have hhead42 : (Q 42).getD 0 0=4 := by
    have h := caps_head_eq_bulk_outside_exceptions width rows hc (b+42)
      (by omega) (by omega) (by omega) (by omega) (by omega)
    have hp : (leftRow (b+42)).getD (cut (b+42)%20) 0=4 := by
      rcases hb with rfl | rfl | rfl <;> decide +kernel
    simpa only [Q,headDigit,hp] using h
  have p42 : (Q 42).take 5=
      [4,(Q 42).getD 1 0,(Q 42).getD 2 0,(Q 42).getD 3 0,(Q 42).getD 4 0] := by
    rw [five_prefix (Q 42) (by omega),hhead42]
  have e42 := caps_window_partial_edge width rows hc b hb
    42 (by decide) 5 (by decide) hw5
  change partialEdgeB 42 ((Q 42).take 5) ((Q 43).take 5) k=true at e42
  change (Q 43).take 5=[11,12,10,7,4] at h43
  rw [p42,h43] at e42
  have g42 := partial_bounds 42 _ _ _ e42
  obtain ⟨hx,hy,hk⟩ := phase42_ten_seven_four_forces_nine
    ((Q 42).getD 1 0) ((Q 42).getD 2 0) ((Q 42).getD 3 0)
    ((Q 42).getD 4 0) k
    (g42.1 _ (by simp)) (g42.1 _ (by simp)) (g42.1 _ (by simp))
    (g42.1 _ (by simp)) g42.2 e42
  have ports : clock (b+42)=1 ∧ advance (b+42)=0 ∧
      leftLow (b+42) (cut (b+42))=0 := by
    rcases hb with rfl | rfl | rfl <;> decide +kernel
  have hlow : lowCarry (b+42) (Q 42) 5=1 := by
    unfold lowCarry
    rw [p42,hx,hy,ports.2.2]
    change (9+(14+((Q 42).getD 2 0+(Q 42).getD 1 0/10)/10)/10)/10=1
    have ha42 : (Q 42).getD 1 0≤18 := g42.1 _ (by simp)
    have hz42 : (Q 42).getD 2 0≤18 := g42.1 _ (by simp)
    have hlo2 : (Q 42).getD 1 0/10≤1 := by omega
    have hlo3 : ((Q 42).getD 2 0+(Q 42).getD 1 0/10)/10≤1 := by omega
    have hlo4 : (14+((Q 42).getD 2 0+(Q 42).getD 1 0/10)/10)/10=1 := by omega
    rw [hlo4] <;> rfl
  have he := caps_edge_at width rows hc (b+42) (by omega)
  have hn : (b+42+1)%240=b+43 := by omega
  rw [hn] at he
  change edgeB width (b+42) (Q 42) (Q 43)=true at he
  exact StationaryNineTail.stationary_nine_tail_impossible
    width (b+42) (b+43) (Q 42) (Q 43) 5 he ports.1 ports.2.1
    (by decide) hw5 hy hlow hk hzero

#print axioms phase42_ten_seven_four_forces_nine
#print axioms caps_phase43_ten_seven_four_zero_inlet_excluded

end W20ScalarT240.Terminal43SevenFourCut
