import P196.UniformCapLeftTailDynamics.RootEightFifthOneSeventhEdges
import P196.UniformCapLeftTailDynamics.RootEightFifthOneLowPhaseThree

/-! The actual phase-three fifth mask constrains the original seventh
coefficient. All three opening equations use the same returning family. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open N76UniformLeftTemporal N76UniformLeftTailTemporal
open UniformCapLeftTailTriples OpeningSixthInternal OpeningThirdInternal
open OpeningSixthContinuationInternal FifthOneSeventh

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private theorem seventh_numeric (p a0 r a1 s : Nat)
    (hp : p≤18) (ha0 : a0≤1) (hr : r≤18) (ha1 : a1≤1)
    (h0 : r=7+(p+a0)/10+(p+1)%10)
    (h1 : (r+a1)/10=1) (h2 : s=(r+a1)%10+r%10)
    (hmask : 9+s∈[9,10,13,14,15,17,18]) :
    p∈[1,2,4,5,6,10,11,13,14,15] ∧
    ((p=5 ∨ p=14) → a1=0) ∧ (s=0 → p=2 ∨ p=11) := by
  have hrlo : 9≤r := by omega
  have hrd : r∈[9,10,12,13,14] ∧ (r=13 → a1=0) := by
    by_cases h9 : r=9
    · refine ⟨?_,?_⟩
      · rw [h9]
        decide
      · intro h13
        omega
    · have hr10 : 10≤r := by omega
      have hlo : (r+a1)%10=r+a1-10 := by omega
      have hhi : r%10=r-10 := by omega
      rw [hlo,hhi] at h2
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hmask ⊢
      omega
  have hs0 : s=0 → r=10 ∧ a1=0 := by
    intro hz
    by_cases h9 : r=9
    · have ha : a1=1 := by omega
      rw [h9,ha] at h2
      omega
    · have hr10 : 10≤r := by omega
      have hlo : (r+a1)%10=r+a1-10 := by omega
      have hhi : r%10=r-10 := by omega
      rw [hlo,hhi] at h2
      omega
  have hcases := hrd.1
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hcases
  by_cases hlt : p<10
  · by_cases h9 : p=9
    · have hq : (p+a0)/10≤1 := by omega
      rw [h9] at h0
      omega
    · have hq : (p+a0)/10=0 := by omega
      have hm : (p+1)%10=p+1 := by omega
      rw [hq,hm] at h0
      refine ⟨?_,?_,?_⟩
      · simp only [List.mem_cons,List.mem_nil_iff,or_false]
        omega
      · intro he
        apply hrd.2
        omega
      · intro hz
        have hh := hs0 hz
        omega
  · have hq : (p+a0)/10=1 := by omega
    have hm : (p+1)%10=p-9 := by omega
    rw [hq,hm] at h0
    refine ⟨?_,?_,?_⟩
    · simp only [List.mem_cons,List.mem_nil_iff,or_false]
      omega
    · intro he
      apply hrd.2
      omega
    · intro hz
      have hh := hs0 hz
      omega

theorem returning_left_root_eight_fifth_one_seventh
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (p : Nat)
    (hroot : Q 0=P++[p,17,1,0,8,6,2]) :
    p∈[1,2,4,5,6,10,11,13,14,15] ∧
    ((p=5 ∨ p=14) → exitCarry (prefix5 (Q 1)).dropLast 1=0) ∧
    (tail3 (Q 4)=5 → p=2 ∨ p=11) := by
  have hroot8 : Q 0=(P++[p,17,1,0])++[8,6,2] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using hroot
  have hone : tail4 (Q 0)=1 := by
    rw [hroot]
    simp [tail4,prefix4,prefix3,List.dropLast_append_cons]
  have hopen := returning_left_root_eight_fifth_one_opening
    Q h (P++[p,17,1,0]) hroot8 hone
  have hlow := returning_left_root_eight_fifth_one_low_phase2
    Q h (P++[p,17,1,0]) hroot8 hone
  have hd := returning_left_root_eight_fifth_one_phase3_domain
    Q h (P++[p,17,1,0]) hroot8 hone
  have d := existingFifthOneLaterData Q h (P++[p,17,1,0]) hroot8 hone
  rcases d with ⟨hw,hn2,hv2,hw2,hz2,hx2,_,_,_,_,_⟩
  have hwidth : 7≤(Q 0).length := by
    rw [hroot]
    simp
  have hQ1 : 7≤(Q 1).length := by
    rw [returning_left_constant_width 0 Q h 1 (by decide)]
    exact hwidth
  have hQ2 : 7≤(Q 2).length := by
    rw [returning_left_constant_width 0 Q h 2 (by decide)]
    exact hwidth
  have hQ3 : 5≤(Q 3).length := by
    rw [returning_left_constant_width 0 Q h 3 (by decide)]
    omega
  have hnP1 : prefix5 (Q 1)≠[] := by
    intro he
    have hl := congrArg List.length he
    simp only [prefix5,prefix4,prefix3,List.length_dropLast,List.length_nil] at hl
    omega
  have hnP2 : prefix5 (Q 2)≠[] := by
    intro he
    have hl := congrArg List.length he
    simp only [prefix5,prefix4,prefix3,List.length_dropLast,List.length_nil] at hl
    omega
  let P1 := (prefix5 (Q 1)).dropLast
  let r := (prefix5 (Q 1)).getLastD 0
  let P2 := (prefix5 (Q 2)).dropLast
  let s := (prefix5 (Q 2)).getLastD 0
  have hsp1 : prefix5 (Q 1)=P1++[r] := opening_split_last _ hnP1
  have hsp2 : prefix5 (Q 2)=P2++[s] := opening_split_last _ hnP2
  have hshape := returning_left_root_eight_shape Q h (P++[p,17,1,0]) hroot8
  obtain ⟨A,B,_,_,hrow1⟩ := hshape.2
  have ht1 := opening_append_tails B 8 14 8
  have hw1 : tail2 (Q 1)=8 := by rw [hrow1]; exact ht1.2.1
  have hz1 : tail1 (Q 1)=14 := by rw [hrow1]; exact ht1.2.2.1
  have hx1 : tail0 (Q 1)=8 := by rw [hrow1]; exact ht1.2.2.2
  have hfourth := returning_left_root_eight_opening_fourth_data
    Q h (P++[p,17,1,0]) hroot8
  have hv1 : tail3 (Q 1)=1 := hfourth.first_fourth.trans hone
  have hs1 := split_five (Q 1) (by omega)
  rw [hopen.1,hv1,hw1,hz1,hx1,hsp1] at hs1
  have hrow1six : Q 1=P1++[r,9,1,8,14,8] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using hs1
  have hs2 := split_five (Q 2) (by omega)
  rw [hn2,hv2,hw2,hz2,hx2,hsp2] at hs2
  have hrow2six : Q 2=P2++[s,9,3,17,8,17] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using hs2
  have hin1 : (r+exitCarry P1 1)/10=1 := by
    have hh := hopen.2.1
    change exitCarry (prefix5 (Q 1)) 1=1 at hh
    rw [hsp1] at hh
    simpa only [exitCarry_append,exitCarry] using hh
  have hin2 : (s+exitCarry P2 0)/10=0 := by
    have hh := hlow.1
    change exitCarry (prefix5 (Q 2)) 0=0 at hh
    rw [hsp2] at hh
    simpa only [exitCarry_append,exitCarry] using hh
  have h0 := h 0 (by decide)
  change Accept (leftFrame (tableFrame 0) 0 2 4)
    (Q 0++[2,2]) (Q 1++[4,4]) at h0
  rw [hroot,hrow1six] at h0
  have h0' : Accept (leftFrame (tableFrame 0) 0 2 4)
      (P++[p,17,1,0,8,6,2,2,2]) (P1++[r,9,1,8,14,8,4,4]) := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using h0
  have he0 := phase0_seventeen_sixth P P1 p r h0'
  have h1 := h 1 (by decide)
  change Accept (leftFrame (tableFrame 1) 0 4 8)
    (Q 1++[4,4]) (Q 2++[8,8]) at h1
  rw [hrow1six,hrow2six] at h1
  have h1' : Accept (leftFrame (tableFrame 1) 0 4 8)
      (P1++[r,9,1,8,14,8,4,4]) (P2++[s,9,3,17,8,17,8,8]) := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using h1
  have he1 := phase1_nine_sixth P1 P2 r s hin1 h1'
  have hs3 := split_five (Q 3) hQ3
  have h2 := h 2 (by decide)
  change Accept (leftFrame (tableFrame 2) 0 8 16)
    (Q 2++[8,8]) (Q 3++[16,16]) at h2
  rw [hrow2six,hs3] at h2
  have he2 := phase2_nine_zero_fifth_exact P2 (prefix5 (Q 3)) s
    (tail4 (Q 3)) (tail3 (Q 3)) (tail2 (Q 3)) (tail1 (Q 3)) (tail0 (Q 3)) hin2
    (by simpa only [List.append_assoc,List.cons_append,List.nil_append] using h2)
  have hp : p≤18 := h0'.1 _ (by simp)
  have hP : bounded P := by
    intro x hx
    exact h0'.1 x (List.mem_append_left _ hx)
  have hP1 : bounded P1 := by
    intro x hx
    exact h1'.1 x (List.mem_append_left _ hx)
  have hr : r≤18 := h1'.1 _ (by simp)
  have ha0 := exit_bound P 1 (by decide) hP
  have ha1 := exit_bound P1 1 (by decide) hP1
  have hm := hd.1
  rw [he2] at hm
  have result := seventh_numeric p (exitCarry P 1) r (exitCarry P1 1) s
    hp ha0 hr ha1 he0 hin1 he1 hm
  refine ⟨result.1,result.2.1,?_⟩
  intro hv4
  have hn9 := hd.2.1.mpr hv4
  have hs0 : s=0 := by omega
  exact result.2.2 hs0

theorem checked_left_root_eight_fifth_one_seventh
    (rows : List (List Nat)) (h : leftRowsB 0 rows=true)
    (P : List Nat) (p : Nat)
    (hroot : rowFn rows 0=P++[p,17,1,0,8,6,2]) :
    p∈[1,2,4,5,6,10,11,13,14,15] ∧
    ((p=5 ∨ p=14) → exitCarry (prefix5 (rowFn rows 1)).dropLast 1=0) ∧
    (tail3 (rowFn rows 4)=5 → p=2 ∨ p=11) :=
  returning_left_root_eight_fifth_one_seventh (rowFn rows)
    (returning_left_of_checked 0 rows h) P p hroot

#print axioms returning_left_root_eight_fifth_one_seventh
#print axioms checked_left_root_eight_fifth_one_seventh
end UniformCapLeftTailDynamics
