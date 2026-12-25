import P196.W20ScalarT240.Terminal53B13FifthsFinite
import P196.W20ScalarT240.Terminal53B13Back
import P196.W20ScalarT240.Terminal53C13Boundary
import P196.W20ScalarT240.WidthSix

/-!
Same original51/50/49 fifth-cell history for the remaining B13 branch.
The two actual49 four-prefix alternatives retain their real fifth inlets.
Private list/cap adapters are credited to Terminal53B13Back a61c5bd6.
SOURCE ONLY: compilation, official replay and axiom audit pending.
-/
namespace W20ScalarT240.Terminal53B13Fifths
open ExceptionalPrefix PrefixWindow45 JointChargeSupport
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

private theorem take_succ_getD (Q : List Nat) (n : Nat) (hn : n < Q.length) :
    Q.take (n+1) = Q.take n ++ [Q.getD n 0] := by
  have hg : Q.getD n 0 = Q[n]'hn := by
    simp only [List.getD_eq_getElem?_getD, List.getD_getElem?, dif_pos hn]
  simpa only [hg] using List.take_succ_eq_append_getElem hn

private theorem partial_bounds (t : Nat) (Q Z : List Nat) (c : Nat)
    (he : partialEdgeB t Q Z c = true) :
    (∀ x∈Q,x≤18) ∧ c≤1 := by
  simp only [partialEdgeB,Bool.and_eq_true,decide_eq_true_eq] at he
  refine ⟨?_,he.1.1.2⟩
  intro x hx
  exact of_decide_eq_true (List.all_eq_true.mp he.1.1.1.1.2 x hx)

private theorem getD_take_lt (Q : List Nat) (n j : Nat) (hj : j<n) :
    (Q.take n).getD j 0=Q.getD j 0 := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_take_of_lt hj]

/-- Necessary fifth-cell data for the SAME earlier actual49 row. -/
def FifthHistory (rows : List (List Nat)) (b : Nat) : Prop :=
  let Q := rows.getD (b+49) []
  (Q.take 4=[10,8,6,1] ∧
      (Q.getD 4 0=10 ∨ Q.getD 4 0=12 ∨ Q.getD 4 0=13 ∨
       Q.getD 4 0=15 ∨ Q.getD 4 0=17) ∧
      (Q.getD 4 0=10 → highCarry (b+49) Q 5=1)) ∨
  (Q.take 4=[10,8,6,6] ∧
      (Q.getD 4 0=0 ∨ Q.getD 4 0=2 ∨ Q.getD 4 0=3 ∨
       Q.getD 4 0=5 ∨ Q.getD 4 0=7) ∧
      (Q.getD 4 0=5 → highCarry (b+49) Q 5=0))

theorem caps_phase52_b13_fifth_history
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h52 : (rows.getD (b+52) []).take 5∈
      [[13,17,2,13,8],[13,17,2,13,17],[13,17,2,13,18]]) :
    FifthHistory rows b := by
  let Q (s : Nat) := rows.getD (b+s) []
  let y (s : Nat) := (Q s).getD 4 0
  let c (s : Nat) := highCarry (b+s) (Q s) 5
  have hw5 := caps_width_five width rows hc
  have hlen (s : Nat) (hs : s≤52) : 5≤(Q s).length := by
    have hl := (caps_head_data width rows hc (b+s) (by omega)).source_length
    change (Q s).length=width at hl
    omega
  have p5 (s : Nat) (hs : s≤52) :
      (Q s).take 5=(Q s).take 4++[y s] :=
    take_succ_getD (Q s) 4 (by have := hlen s hs; omega)
  change (Q 52).take 5∈
    [[13,17,2,13,8],[13,17,2,13,17],[13,17,2,13,18]] at h52
  have h52fields : (Q 52).take 4=[13,17,2,13] ∧
      (y 52=8 ∨ y 52=17 ∨ y 52=18) := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h52
    rcases h52 with hp | hp | hp
    · have ht := congrArg (fun A : List Nat => A.take 4) hp
      have hg := congrArg (fun A : List Nat => A.getD 4 0) hp
      have hy : y 52=8 := by
        change ((Q 52).take 5).getD 4 0=8 at hg
        simpa only [getD_take_lt (Q 52) 5 4 (by decide)] using hg
      refine ⟨by simpa only [List.take_take] using ht,?_⟩
      omega
    · have ht := congrArg (fun A : List Nat => A.take 4) hp
      have hg := congrArg (fun A : List Nat => A.getD 4 0) hp
      have hy : y 52=17 := by
        change ((Q 52).take 5).getD 4 0=17 at hg
        simpa only [getD_take_lt (Q 52) 5 4 (by decide)] using hg
      refine ⟨by simpa only [List.take_take] using ht,?_⟩
      omega
    · have ht := congrArg (fun A : List Nat => A.take 4) hp
      have hg := congrArg (fun A : List Nat => A.getD 4 0) hp
      have hy : y 52=18 := by
        change ((Q 52).take 5).getD 4 0=18 at hg
        simpa only [getD_take_lt (Q 52) 5 4 (by decide)] using hg
      refine ⟨by simpa only [List.take_take] using ht,?_⟩
      omega
  obtain ⟨h51four,_,hbranches⟩ :=
    Terminal53B13Back.caps_phase52_b13_history width rows hc b hb h52fields.1
  change (Q 51).take 4=[6,8,11,6] at h51four
  have e51 := caps_window_partial_edge width rows hc b hb 51 (by decide)
    5 (by decide) hw5
  change partialEdgeB 51 ((Q 51).take 5) ((Q 52).take 5) (c 51)=true at e51
  rw [p5 51 (by decide),h51four,p5 52 (by decide),h52fields.1] at e51
  change partialEdgeB 51 [6,8,11,6,y 51] [13,17,2,13,y 52] (c 51)=true at e51
  have g51 := partial_bounds 51 _ _ _ e51
  have h51fifth := phase51_fifth (y 52) (y 51) (c 51)
    h52fields.2 (g51.1 _ (by simp)) g51.2 e51
  have hy51 : y 51=4 ∨ y 51=8 ∨ y 51=9 := by
    rcases h51fifth with ⟨_,hy,_⟩ | ⟨_,hy,_⟩ | ⟨_,hy,_⟩ <;> omega
  change ((Q 49).take 4=[10,8,6,1] ∧
      (y 49=10 ∨ y 49=12 ∨ y 49=13 ∨ y 49=15 ∨ y 49=17) ∧
      (y 49=10 → c 49=1)) ∨
    ((Q 49).take 4=[10,8,6,6] ∧
      (y 49=0 ∨ y 49=2 ∨ y 49=3 ∨ y 49=5 ∨ y 49=7) ∧
      (y 49=5 → c 49=0))
  rcases hbranches with ⟨h50four,h49four,_⟩ | ⟨h50four,h49four,_⟩
  · have e50 := caps_window_partial_edge width rows hc b hb 50 (by decide)
      5 (by decide) hw5
    change partialEdgeB 50 ((Q 50).take 5) ((Q 51).take 5) (c 50)=true at e50
    change (Q 50).take 4=[0,17,12,3] at h50four
    change (Q 49).take 4=[10,8,6,1] at h49four
    rw [p5 50 (by decide),h50four,p5 51 (by decide),h51four] at e50
    change partialEdgeB 50 [0,17,12,3,y 50] [6,8,11,6,y 51] (c 50)=true at e50
    have g50 := partial_bounds 50 _ _ _ e50
    have h50fifth := phase50_fifth 3 (y 51) (y 50) (c 50)
      (by decide) hy51 (g50.1 _ (by simp)) g50.2 e50
    have hy50 : y 50=1 ∨ y 50=10 ∨ y 50=5 ∨ y 50=14 ∨ y 50=6 ∨ y 50=15 := by
      rcases h50fifth with ⟨_,hy⟩ | ⟨_,hy⟩ | ⟨_,hy⟩ <;> omega
    have e49 := caps_window_partial_edge width rows hc b hb 49 (by decide)
      5 (by decide) hw5
    change partialEdgeB 49 ((Q 49).take 5) ((Q 50).take 5) (c 49)=true at e49
    rw [p5 49 (by decide),h49four,p5 50 (by decide),h50four] at e49
    change partialEdgeB 49 [10,8,6,1,y 49] [0,17,12,3,y 50] (c 49)=true at e49
    have g49 := partial_bounds 49 _ _ _ e49
    obtain ⟨hy49,hc49⟩ := phase49_fifth_one (y 50) (y 49) (c 49)
      hy50 (g49.1 _ (by simp)) g49.2 e49
    exact Or.inl ⟨h49four,hy49,hc49⟩
  · have e50 := caps_window_partial_edge width rows hc b hb 50 (by decide)
      5 (by decide) hw5
    change partialEdgeB 50 ((Q 50).take 5) ((Q 51).take 5) (c 50)=true at e50
    change (Q 50).take 4=[0,17,12,12] at h50four
    change (Q 49).take 4=[10,8,6,6] at h49four
    rw [p5 50 (by decide),h50four,p5 51 (by decide),h51four] at e50
    change partialEdgeB 50 [0,17,12,12,y 50] [6,8,11,6,y 51] (c 50)=true at e50
    have g50 := partial_bounds 50 _ _ _ e50
    have h50fifth := phase50_fifth 12 (y 51) (y 50) (c 50)
      (by decide) hy51 (g50.1 _ (by simp)) g50.2 e50
    have hy50 : y 50=1 ∨ y 50=10 ∨ y 50=5 ∨ y 50=14 ∨ y 50=6 ∨ y 50=15 := by
      rcases h50fifth with ⟨_,hy⟩ | ⟨_,hy⟩ | ⟨_,hy⟩ <;> omega
    have e49 := caps_window_partial_edge width rows hc b hb 49 (by decide)
      5 (by decide) hw5
    change partialEdgeB 49 ((Q 49).take 5) ((Q 50).take 5) (c 49)=true at e49
    rw [p5 49 (by decide),h49four,p5 50 (by decide),h50four] at e49
    change partialEdgeB 49 [10,8,6,6,y 49] [0,17,12,12,y 50] (c 49)=true at e49
    have g49 := partial_bounds 49 _ _ _ e49
    obtain ⟨hy49,hc49⟩ := phase49_fifth_six (y 50) (y 49) (c 49)
      hy50 (g49.1 _ (by simp)) g49.2 e49
    exact Or.inr ⟨h49four,hy49,hc49⟩

/-- The original moving48 fifth-coordinate inequality removes the three
small fifths in the four6 branch; the actual inlet0 for fifth5 is retained. -/
theorem caps_phase52_b13_six_fifths
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h52 : (rows.getD (b+52) []).take 5∈
      [[13,17,2,13,8],[13,17,2,13,17],[13,17,2,13,18]])
    (h49 : (rows.getD (b+49) []).take 4=[10,8,6,6]) :
    ((rows.getD (b+49) []).getD 4 0=5 ∨ (rows.getD (b+49) []).getD 4 0=7) ∧
      ((rows.getD (b+49) []).getD 4 0=5 →
        highCarry (b+49) (rows.getD (b+49) []) 5=0) := by
  let Q := rows.getD (b+48) []
  let Z := rows.getD (b+49) []
  have hist := caps_phase52_b13_fifth_history width rows hc b hb h52
  change (Z.take 4=[10,8,6,1] ∧
      (Z.getD 4 0=10 ∨ Z.getD 4 0=12 ∨ Z.getD 4 0=13 ∨ Z.getD 4 0=15 ∨ Z.getD 4 0=17) ∧
      (Z.getD 4 0=10 → highCarry (b+49) Z 5=1)) ∨
    (Z.take 4=[10,8,6,6] ∧
      (Z.getD 4 0=0 ∨ Z.getD 4 0=2 ∨ Z.getD 4 0=3 ∨ Z.getD 4 0=5 ∨ Z.getD 4 0=7) ∧
      (Z.getD 4 0=5 → highCarry (b+49) Z 5=0)) at hist
  change Z.take 4=[10,8,6,6] at h49
  rcases hist with ⟨hbad,_,_⟩ | ⟨_,hyZ,hcZ⟩
  · rw [h49] at hbad
    cases hbad
  · have hw6 := caps_width_six width rows hc
    have hp := Terminal48Back.caps_phase48_predecessors_of_six_six
      width rows hc b hb h49
    change Q.take 5∈[[7,12,5,1,14],[7,3,14,10,5],[7,3,14,10,14],
      [7,12,5,10,5],[7,12,5,10,14]] at hp
    have hyQ : Q.getD 4 0=5 ∨ Q.getD 4 0=14 := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with hp | hp | hp | hp | hp
      · have h := congrArg (fun A : List Nat => A.getD 4 0) hp
        change (Q.take 5).getD 4 0=14 at h
        have hv : Q.getD 4 0=14 := by
          simpa only [getD_take_lt Q 5 4 (by decide)] using h
        omega
      · have h := congrArg (fun A : List Nat => A.getD 4 0) hp
        change (Q.take 5).getD 4 0=5 at h
        have hv : Q.getD 4 0=5 := by
          simpa only [getD_take_lt Q 5 4 (by decide)] using h
        omega
      · have h := congrArg (fun A : List Nat => A.getD 4 0) hp
        change (Q.take 5).getD 4 0=14 at h
        have hv : Q.getD 4 0=14 := by
          simpa only [getD_take_lt Q 5 4 (by decide)] using h
        omega
      · have h := congrArg (fun A : List Nat => A.getD 4 0) hp
        change (Q.take 5).getD 4 0=5 at h
        have hv : Q.getD 4 0=5 := by
          simpa only [getD_take_lt Q 5 4 (by decide)] using h
        omega
      · have h := congrArg (fun A : List Nat => A.getD 4 0) hp
        change (Q.take 5).getD 4 0=14 at h
        have hv : Q.getD 4 0=14 := by
          simpa only [getD_take_lt Q 5 4 (by decide)] using h
        omega
    have he := caps_window_partial_edge width rows hc b hb 48 (by decide)
      5 (by decide) (by omega)
    change partialEdgeB 48 (Q.take 5) (Z.take 4) (highCarry (b+48) Q 5)=true at he
    have hg := partial_bounds 48 _ _ _ he
    have hbound := Terminal53C13Boundary.caps_phase48_fifth_ge_high
      width rows hc b hb hw6
    change (Q.getD 4 0+highCarry (b+48) Q 5)%10≤Z.getD 4 0 at hbound
    have hfour : 4≤Z.getD 4 0 := by
      have hb5 := hg.2
      rcases hyQ with hy | hy <;> rw [hy] at hbound <;> omega
    have hyZ' : Z.getD 4 0=5 ∨ Z.getD 4 0=7 := by omega
    exact ⟨hyZ',hcZ⟩

/-- The lower12 premise is explicit. The C13 boundary packet supplies the
three original B13 source-five alternatives consumed above. -/
theorem caps_phase53_six_lower_fifth_history
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h6 : (rows.getD (b+53) []).getD 2 0=6)
    (h12 : 12≤(rows.getD (b+53) []).getD 3 0) :
    FifthHistory rows b := by
  exact caps_phase52_b13_fifth_history width rows hc b hb
    (Terminal53C13Boundary.caps_phase53_six_lower_B_predecessors
      width rows hc b hb h6 h12)

#print axioms caps_phase52_b13_fifth_history
#print axioms caps_phase52_b13_six_fifths
#print axioms caps_phase53_six_lower_fifth_history
end W20ScalarT240.Terminal53B13Fifths
