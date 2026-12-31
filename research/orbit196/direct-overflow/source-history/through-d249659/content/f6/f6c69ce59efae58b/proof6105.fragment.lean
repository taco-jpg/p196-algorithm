theorem refine_six_ten_five_fourth
    (t n : Nat) (d : Nat → Nat) (history : SixTenFiveEarlierAt t n d) :
    SixTenFiveFourthAt t n d := by
  rcases history with ⟨can,head,wide,age,r,R,body⟩
  refine ⟨can,head,wide,age,r,R,body,?_⟩
  rcases body with ⟨canR,adR,wideR,ageR,next,mapR,branches⟩
  intro zero
  rcases branches with ng | gr
  · rcases ng with ⟨_zero,_width,wideNG,source,l,c,lbit,cbit,
      _low1,_far1,_low2,_far2,_low3,_far3,low4,far4,
      forward,reverse,emission,_cut1,_cut2,_cut3,_cut4,_trace⟩
    have q0 : columnSum r R 0=3 :=
      congrArg (fun xs : List Nat => xs.getD 0 0) source
    have q1 : columnSum r R 1=5 :=
      congrArg (fun xs : List Nat => xs.getD 1 0) source
    have q2 : columnSum r R 2=2 :=
      congrArg (fun xs : List Nat => xs.getD 2 0) source
    have source4 : wordPrefix (columnSum r R) 4=[3,5,2,columnSum r R 3] := by
      rw [prefix_four,q0,q1,q2]
    have upper := BThreeFiveTwoFourthBound.actual_three_five_two_fourth_le_ten
      (t-1) R (columnSum r R 3) r (by omega) canR source4
    simp only [SevenColumn.carry,Nat.add_zero] at forward reverse
    have lower : 9≤columnSum r R 3 := by omega
    rcases (show columnSum r R 3=9 ∨ columnSum r R 3=10 by omega) with E9 | E10
    · have c1 : c=1 := by omega
      have l0 : l=0 := by omega
      have out : columnSum d n 3=9 := by omega
      exact ⟨Or.inl ⟨E9,low4.trans l0,far4.trans c1,out⟩,Or.inr (Or.inr out)⟩
    · have l1 : l=1 := by omega
      have out : columnSum d n 3=c := by omega
      exact ⟨Or.inr ⟨E10,low4.trans l1,out.trans far4.symm⟩,by omega⟩
  · have one := gr.1
    omega

theorem previous_six_ten_five_fourth
    (t n : Nat) (d : Nat → Nat) (room : 4≤n)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 3=[6,10,5]) :
    SixTenFiveFourthAt t n d :=
  refine_six_ten_five_fourth t n d (previous_six_ten_five t n d room can head)
