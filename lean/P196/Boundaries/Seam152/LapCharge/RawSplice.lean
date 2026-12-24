import P196.Boundaries.Seam152.LapCharge.LapCharge
namespace N152LapCharge
set_option Elab.async false

-- Exact sums of the two selected border lists; these hypotheses are intended
-- to be discharged by the public WidthFourFrames.frames_checked table.
theorem raw_splice_step (t : Fin 76) (Q Z L H R TL TR : List Nat)
    (li hi : Nat) (a b : Fin 2)
    (ha : (norm Q li).2 = a.val)
    (hb : (norm Q.reverse hi).2 = b.val)
    (hp : portOK (row t) a b = true)
    (hin : (li : Int) + hi = (row t).inlet)
    (hlo : (L.sum : Int) + R.sum = (if a.val = 0 then (row t).lo0 else (row t).lo1))
    (hhi : (H.sum : Int) = (if b.val = 0 then (row t).hi0 else (row t).hi1))
    (hout : (TL.sum : Int) + TR.sum = (row t).out)
    (hlen : ((norm Q li).1 ++ L).length = (H ++ ((norm Q.reverse hi).1.reverse ++ R)).length)
    (hsplice : List.zipWith (·+·) ((norm Q li).1 ++ L)
      (H ++ ((norm Q.reverse hi).1.reverse ++ R)) = TL ++ (Z ++ TR)) :
    (Z.sum : Int)%9 = (2*(Q.sum : Int)+offset t.val)%9 := by
  have hsum := sum_zip _ _ hlen
  rw [hsplice] at hsum
  simp only [sum_append,sum_reverse] at hsum
  have h1 := norm_balance Q li
  have h2 := norm_balance Q.reverse hi
  rw [sum_reverse] at h2
  rw [ha] at h1
  rw [hb] at h2
  apply summed_step t a b _ _ hp
  omega

#print axioms raw_splice_step
end N152LapCharge
