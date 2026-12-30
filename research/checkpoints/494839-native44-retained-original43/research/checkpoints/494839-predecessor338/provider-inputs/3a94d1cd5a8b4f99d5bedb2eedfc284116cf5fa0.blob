import P196.W20ScalarT240.Terminal49FiveClosed
namespace W20ScalarT240.Terminal49AfterFive
open ExceptionalPrefix ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000

private theorem take_value (q p : List Nat) (n i : Nat) (hi : i<n)
    (hp : q.take n=p) : q.getD i 0=p.getD i 0 := by
  have value := congrArg (fun s : List Nat => s.getD i 0) hp
  simpa only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte] using value

private theorem low_six_selected (y a z : Nat)
    (h : Terminal49FourthFuture.FourthCover 0 0 6 y a z) :
    y=9 ∧ a=0 ∧ z∈[10,11] := by
  simpa [Terminal49FourthFuture.FourthCover,and_assoc] using h

theorem caps_phase49_third_refined
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    (rows.getD (base+49) []).getD 2 0∈[6,7,8,9] := by
  have old := Terminal49HistoryJoin.caps_phase49_third_range width rows hc base hb
  exact (List.mem_cons.mp old).resolve_left
    (Terminal49FiveClosed.caps_phase49_five_excluded width rows hc base hb)

theorem caps_phase49_low_pair_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hpair : (rows.getD (base+49) []).take 2=[10,6]) :
    ∃ b c d : Fin 2,
      Terminal49HistoryJoin.JoinedProfile rows base 0 0 6 9 0 b c d := by
  obtain ⟨u,v,x,y,a,b,c,d,p⟩ :=
    Terminal49HistoryJoin.caps_phase49_joined_profile width rows hc base hb
  have second : 6+2*v.val-5*u.val=6 :=
    (take_value _ _ 4 1 (by decide) p.prior.q49).symm.trans
      (take_value _ _ 2 1 (by decide) hpair)
  have ub := u.isLt
  have vb := v.isLt
  have u0 : u.val=0 := by omega
  have v0 : v.val=0 := by omega
  have old : x.val=5 ∨ x.val=6 := by
    simpa [Terminal49HistoryJoin.JoinedThird,u0,v0] using p.joined
  have x6 : x.val=6 := by
    rcases old with h5 | h6
    · exact False.elim (Terminal49FiveClosed.caps_phase49_five_excluded
        width rows hc base hb (p.prior.xval.symm.trans h5))
    · exact h6
  have choice : Terminal49FourthFuture.FourthCover 0 0 6 y.val a.val
      ((rows.getD (base+53) []).getD 2 0) := by
    simpa only [u0,v0,x6] using p.prior.selected
  obtain ⟨y9,a0,_range⟩ := low_six_selected _ _ _ choice
  have eu : u=(0 : Fin 2) := Fin.ext u0
  have ev : v=(0 : Fin 2) := Fin.ext v0
  have ex : x=(6 : Fin 19) := Fin.ext x6
  have ey : y=(9 : Fin 19) := Fin.ext y9
  have ea : a=(0 : Fin 2) := Fin.ext a0
  exact ⟨b,c,d,by simpa only [eu,ev,ex,ey,ea] using p⟩

#print axioms caps_phase49_third_refined
#print axioms caps_phase49_low_pair_profile
end W20ScalarT240.Terminal49AfterFive
