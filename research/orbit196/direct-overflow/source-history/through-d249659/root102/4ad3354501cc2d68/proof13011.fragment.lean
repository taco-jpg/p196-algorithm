theorem refine_thirteen_zero_eleven_fourth
    (t n : Nat) (d : Nat → Nat) (history : ThirteenZeroElevenEarlierAt t n d) :
    ThirteenZeroElevenFourthAt t n d := by
  rcases history with ⟨can,head,wide,age,r,R,c,body⟩
  refine ⟨can,head,wide,age,r,R,c,body,?_⟩
  rcases body with ⟨_canR,_adR,_wideR,_ageR,_width,_next,_mapR,
    _zero,_source,_cbit,_low1,_far1,_low2,_far2,_low3,_far3,_low4,_far4,
    _reverse,_small,_emission,_cut1,_cut2,_cut3,_cut4,_trace,older⟩
  exact refine_six_ten_five_fourth (t-1) R r older

theorem previous_thirteen_zero_eleven_fourth
    (t n : Nat) (d : Nat → Nat) (room : 4≤n)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 3=[13,0,11]) :
    ThirteenZeroElevenFourthAt t n d :=
  refine_thirteen_zero_eleven_fourth t n d
    (previous_thirteen_zero_eleven t n d room can head)
