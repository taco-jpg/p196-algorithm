import P196.UniformSixRelaxationProbe.Query22C0MiddlePairContinuation
import P196.UniformSixRelaxationProbe.Query22C0ZeroPairEleventhProfile
import P196.UniformSixRelaxationProbe.Query22NinthDepthBoundaryProfile
import P196.UniformSixRelaxationProbe.Query22LeftBoundaryRigidity

/-! Minimal unchanged C0 late-boundary proofs. The exhaustive observed wrapper
remains in Query22C0LaterBoundaryExclusion. No extra Boundary is assumed. -/
namespace UniformSixRelaxationProbe.Query22C0LaterBoundaryExclusion
open Query22ThirdObservedLapTenthRules
open Query22C0HighPairContinuation
open Query22C0MiddlePairContinuation
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000

theorem nine_tenth_tail_excluded {A L H : Nat → Nat → Nat}
    (r : Rules A L H)
    (left : Query22LeftBoundaryRigidity.Profile
      (fun i d => A (i+12) d) (fun i d => L (i+12) d) (fun i d => H (i+12) d))
    (boundary : Query22NinthDepthBoundaryProfile.RowFourNinth
      (fun i d => A (i+12) d) (fun i d => L (i+12) d) (fun i d => H (i+12) d))
    (a149 : A 14 9=9) (l149 : L 14 9=1) (a1410 : A 14 10=9) : False := by
  rcases left with
    ⟨_a126,_l126,_h126,_a127,_h127,_a128,_h128,
      _a136,_l136,_h136,_a137,_l137,_h137,_a138,_l138,
      _l145,_a146,_l146,_h146,_a147,_l147,_h147,_a148,_l148,h148,
      _a158,l158⟩
  change L 15 8=0 at l158
  have high149 : H 14 9=(A 14 9+H 14 8)/10 :=
    r.high 14 (by decide) 9 (by decide) (by decide)
  have h149 : H 14 9=0 := by
    simpa only [a149,h148] using high149
  have even149 : A 15 9=(A 14 9+L 14 9)%10+(A 14 10+H 14 9)%10 :=
    r.even 14 (by decide) (by decide) 9 (by decide) (by decide)
  have a159 : A 15 9=9 := by
    simpa only [a149,l149,a1410,h149] using even149
  have low158 : L 15 8=(A 15 9+L 15 9)/10 :=
    r.low 15 (by decide) 8 (by decide) (by decide)
  have l159 : L 15 9=0 := by
    rw [l158,a159] at low158
    omega
  have odd159 : A 16 9=(A 15 9+L 15 9)%10+(A 15 9+H 15 8)%10 :=
    r.odd 15 (by decide) (by decide) 9 (by decide) (by decide)
  rw [a159,l159] at odd159
  have hbit : H 15 8≤1 := (r.bounds 15 (by decide) 8).2.2
  have bbit : L 18 7≤1 := (r.bounds 18 (by decide) 7).2.1
  have row4 : A 16 9=12+4*L 18 7 := boundary.1
  have options : H 15 8=0 ∨ H 15 8=1 := by omega
  rcases options with hz | ho
  · rw [hz] at odd159
    omega
  · rw [ho] at odd159
    omega

private theorem four_tail_excluded {A L H : Nat → Nat → Nat}
    (r : Rules A L H)
    (left : Query22LeftBoundaryRigidity.Profile
      (fun i d => A (i+12) d) (fun i d => L (i+12) d) (fun i d => H (i+12) d))
    (boundary : Query22NinthDepthBoundaryProfile.RowFourNinth
      (fun i d => A (i+12) d) (fun i d => L (i+12) d) (fun i d => H (i+12) d))
    (next : A 12 10=1 ∨ A 12 10=10)
    (a139 : A 13 9=4) (l139 : L 13 9=1)
    (a149 : A 14 9=9) (l149 : L 14 9=1) : False := by
  have even1210 : A 13 10=(A 12 10+L 12 10)%10+(A 12 11+H 12 10)%10 :=
    r.even 12 (by decide) (by decide) 10 (by decide) (by decide)
  have lb : L 12 10≤1 := (r.bounds 12 (by decide) 10).2.1
  have second : (A 12 11+H 12 10)%10<10 :=
    Nat.mod_lt _ (by decide)
  have upper : A 13 10≤11 := by
    rcases next with one | ten
    · rw [one] at even1210
      have first : (1+L 12 10)%10≤2 := by omega
      omega
    · rw [ten] at even1210
      have first : (10+L 12 10)%10≤1 := by omega
      omega
  have high139 : H 13 9=(A 13 9+H 13 8)/10 :=
    r.high 13 (by decide) 9 (by decide) (by decide)
  have hbound : H 13 8≤1 := (r.bounds 13 (by decide) 8).2.2
  have h139 : H 13 9=0 := by
    rw [a139] at high139
    omega
  have low139 : L 13 9=(A 13 10+L 13 10)/10 :=
    r.low 13 (by decide) 9 (by decide) (by decide)
  have low149 : L 14 9=(A 14 10+L 14 10)/10 :=
    r.low 14 (by decide) 9 (by decide) (by decide)
  have odd1310 : A 14 10=(A 13 10+L 13 10)%10+(A 13 10+H 13 9)%10 :=
    r.odd 13 (by decide) (by decide) 10 (by decide) (by decide)
  have forced := Query22C0ZeroPairEleventhProfile.two_low_ones_small
    (A 13 10) (L 13 10) (A 14 10) (L 14 10)
    upper (r.bounds 13 (by decide) 10).2.1 (r.bounds 14 (by decide) 10).2.1
    (by simpa only [l139] using low139)
    (by simpa only [l149] using low149)
    (by simpa only [h139,Nat.add_zero] using odd1310)
  exact nine_tenth_tail_excluded r left boundary a149 l149 forced.2.2.1

/-- The common output of input pairs (0,1) and (5,0) is impossible. -/
theorem five_profile_excluded {A L H : Nat → Nat → Nat}
    (r : Rules A L H)
    (left : Query22LeftBoundaryRigidity.Profile
      (fun i d => A (i+12) d) (fun i d => L (i+12) d) (fun i d => H (i+12) d))
    (boundary : Query22NinthDepthBoundaryProfile.RowFourNinth
      (fun i d => A (i+12) d) (fun i d => L (i+12) d) (fun i d => H (i+12) d))
    (p : FiveProfile A L H) : False := by
  rcases p with ⟨_x,_l,n,_k,a139,l139,a149,l149,_a158,_ports⟩
  exact four_tail_excluded r left boundary (Or.inl n) a139 l139 a149 l149

/-- High-seven retains only its x=6 arm, including the free L(14,9). -/
theorem seven_profile_second {A L H : Nat → Nat → Nat}
    (r : Rules A L H)
    (left : Query22LeftBoundaryRigidity.Profile
      (fun i d => A (i+12) d) (fun i d => L (i+12) d) (fun i d => H (i+12) d))
    (boundary : Query22NinthDepthBoundaryProfile.RowFourNinth
      (fun i d => A (i+12) d) (fun i d => L (i+12) d) (fun i d => H (i+12) d))
    (p : SevenProfile A L) : ThreeProfile A L := by
  rcases p with first | second
  · rcases first with ⟨_x,_l,n,_k,a139,l139,a149,l149,_a158⟩
    exact False.elim
      (four_tail_excluded r left boundary (Or.inr n) a139 l139 a149 l149)
  · exact second

#print axioms UniformSixRelaxationProbe.Query22C0LaterBoundaryExclusion.nine_tenth_tail_excluded
#print axioms UniformSixRelaxationProbe.Query22C0LaterBoundaryExclusion.five_profile_excluded
#print axioms UniformSixRelaxationProbe.Query22C0LaterBoundaryExclusion.seven_profile_second
end UniformSixRelaxationProbe.Query22C0LaterBoundaryExclusion
