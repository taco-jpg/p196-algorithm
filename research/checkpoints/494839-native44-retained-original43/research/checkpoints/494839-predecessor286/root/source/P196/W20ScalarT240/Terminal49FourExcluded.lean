import P196.W20ScalarT240.Terminal49TripleFutureActual
import P196.W20ScalarT240.Terminal50ZeroThirteenNineExcluded

namespace W20ScalarT240.Terminal49Four
open ExceptionalPrefix ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem second_six (u v : Nat) (hu : u≤1) (hv : v≤1)
    (h : 6+2*v-5*u=6) : u=0 ∧ v=0 := by omega

theorem caps_phase49_four_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (q49 : (rows.getD (base+49) []).take 3=[10,6,4]) : False := by
  obtain ⟨u,v,x,a,b,c,d,h,p⟩ :=
    Terminal49TripleFuture.caps_phase49_triple_profile width rows hc base hb
  have values : [10,6+2*v.val-5*u.val,x.val]=[10,6,4] := p.q49.symm.trans q49
  have second : 6+2*v.val-5*u.val=6 :=
    congrArg (fun q : List Nat => q.getD 1 0) values
  obtain ⟨u0,v0⟩ := second_six u.val v.val
    (Nat.le_of_lt_succ u.isLt) (Nat.le_of_lt_succ v.isLt) second
  have four : x.val=4 := congrArg (fun q : List Nat => q.getD 2 0) values
  have reduced := p.reduced
  rw [u0,v0,four] at reduced
  have ports := Terminal49TripleFuture.profile_four_ports
    a.val b.val c.val h.val _ _ _ _ reduced
  have q50 : (rows.getD (base+50) []).take 3=[0,13,9] := by
    simpa only [u0,v0,four,ports.1] using p.reduced.2.1
  exact Terminal50ZeroThirteenNine.caps_phase50_zero_thirteen_nine_zero_excluded
    width rows hc base hb q50 (p.bcut.symm.trans ports.2.1)
    (p.ccut.symm.trans ports.2.2)

def RegularThirdCover (u v x : Nat) : Prop :=
  (u=0 ∧ v=0 ∧ x∈[0,1,5,6]) ∨
  (u=0 ∧ v=1 ∧ x∈[1,2,3,6,7,8,9]) ∨
  (u=1 ∧ v=1 ∧ x∈[9,11,12,13,14,16,17,18])

private theorem remove_four (u v x : Nat)
    (cover : Terminal49TripleFuture.ThirdCover u v x)
    (hne : ¬(u=0 ∧ v=0 ∧ x=4)) : RegularThirdCover u v x := by
  rcases cover with ⟨hu,hv,hx⟩ | mid | high
  · have hfour : x≠4 := fun h => hne ⟨hu,hv,h⟩
    have small : x∈[0,1,5,6] := by
      simpa only [List.mem_cons,List.not_mem_nil,or_false,hfour,false_or,or_false] using hx
    exact Or.inl ⟨hu,hv,small⟩
  · exact Or.inr (Or.inl mid)
  · exact Or.inr (Or.inr high)

theorem caps_phase49_regular_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    ∃ u v : Fin 2, ∃ x : Fin 19, ∃ a b c d h : Fin 2,
      Terminal49TripleFuture.ActualProfile rows base u v x a b c d h ∧
      RegularThirdCover u.val v.val x.val := by
  obtain ⟨u,v,x,a,b,c,d,h,p⟩ :=
    Terminal49TripleFuture.caps_phase49_triple_profile width rows hc base hb
  have hne : ¬(u.val=0 ∧ v.val=0 ∧ x.val=4) := by
    rintro ⟨hu,hv,hx⟩
    apply caps_phase49_four_excluded width rows hc base hb
    simpa only [hu,hv,hx] using p.q49
  exact ⟨u,v,x,a,b,c,d,h,p,remove_four _ _ _ p.reduced.1 hne⟩

theorem caps_phase49_regular_third_cover
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    RegularThirdCover
      (highCarryAt (rows.getD (base+49) []) (scalarCarry (base+49)) 2)
      (highCarryAt (rows.getD (base+51) []) (scalarCarry (base+51)) 2)
      ((rows.getD (base+49) []).getD 2 0) := by
  obtain ⟨u,v,x,a,b,c,d,h,p,cover⟩ := caps_phase49_regular_profile width rows hc base hb
  simpa only [p.ucut,p.vcut,p.xval] using cover

#print axioms caps_phase49_four_excluded
#print axioms caps_phase49_regular_profile
#print axioms caps_phase49_regular_third_cover
end W20ScalarT240.Terminal49Four
