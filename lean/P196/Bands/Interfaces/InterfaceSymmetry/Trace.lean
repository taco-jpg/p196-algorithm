import P196.Bands.Interfaces.InterfaceSymmetry.Paired

/-! Phase-by-phase finite isolation: all hypotheses are literal profile
windows in actual ordinary inputs/outputs and noncollision geometry.
The actual two-sided update and its final displacement are conclusions. -/

namespace PaperInterfaceSymmetry

open Agent109 PaperIsolatedInterfaces

structure IsolatedTransition (n : Nat) (u v : Profile) (a b : Int) : Prop where
  source : Agree u (ordinaryProfile n) a b
  leftSupport : a+1<(u.update (clock n)).lo
  rightSupport : (u.update (clock n)).hi<b-1
  target : Agree v (ordinaryProfile (Lychrel196.step n)) (a+1) (b-1)
  leftTarget : a+1<v.lo
  rightTarget : v.hi<b-1

theorem transition_row (n : Nat) (u v : Profile) (a b : Int)
    (h : IsolatedTransition n u v a b) : (u.update (clock n)).row=v.row := by
  have hd : offset (clock n)=0 ∨ offset (clock n)=1 := by
    cases clock n <;> simp [offset]
  have hlo : a<u.lo := by
    have ht:=h.leftSupport
    change a+1<u.lo-1+offset (clock n) at ht
    omega
  have hhi : u.hi≤b-1 := by
    have ht:=h.rightSupport
    change u.hi+1<b-1 at ht
    omega
  have hs:=one_step_agreement (clock n) u (ordinaryProfile n) a b h.source
    (by rw [u.left_tail a hlo]; exact u.low_non9)
    (by rw [u.right_tail (b-1) hhi]; exact u.high_non9)
  apply rows_equal_from_window (u.update (clock n)) v (a+1) (b-1) _
    h.leftSupport h.leftTarget h.rightSupport h.rightTarget
  intro i hi hj
  have he:=hs i hi hj
  rw [ordinary_step] at he
  exact he.trans (h.target i hi hj).symm

def IsolatedTrace (n m : Nat) (U : Nat → Profile) : Prop :=
  ∀ t,t<m → ∃ a b,IsolatedTransition (Lychrel196.orbit n t) (U t) (U (t+1)) a b

theorem trace_run (n m : Nat) (U : Nat → Profile) (h : IsolatedTrace n m U) :
    (run (itinerary n m) (U 0)).row=(U m).row := by
  induction m generalizing n U with
  | zero => rfl
  | succ m ih =>
      obtain ⟨a,b,h0⟩:=h 0 (by omega)
      have he:=transition_row n (U 0) (U 1) a b h0
      have ht : IsolatedTrace (Lychrel196.step n) m (fun t=>U (t+1)) := by
        intro t ht
        obtain ⟨a,b,hs⟩:=h (t+1) (by omega)
        refine ⟨a,b,?_⟩
        simpa only [orbit_tail] using hs
      change (run (itinerary (Lychrel196.step n) m) ((U 0).update (clock n))).row=_
      rw [run_ext _ _ _ he]
      exact ih (Lychrel196.step n) (fun t=>U (t+1)) ht

/-- Fixed returning local cores identify the final profile shape; actual
isolated transitions derive its itinerary return and anchor displacement. -/
theorem trace_return (n m : Nat) (u : Profile) (U : Nat → Profile)
    (h : IsolatedTrace n m U) (p q : Int)
    (h0 : (U 0).row=shiftRow p u.row) (h1 : (U m).row=shiftRow q u.row) :
    (run (itinerary n m) u).row=shiftRow (q-p) u.row := by
  have he : shiftRow p (run (itinerary n m) u).row=shiftRow q u.row := by
    rw [←run_translation]
    calc
      _=(run (itinerary n m) (U 0)).row:=run_ext _ _ _ h0.symm
      _=(U m).row:=trace_run n m U h
      _=shiftRow q u.row:=h1
  exact unshift_equality _ _ p q he

/-- The paired-template corollary for a complete actual noncollision
trace, without the sufficient initial2m+3 specialization. Returning
literal profiles retain their fixed core and their physical cap/run anchors. -/
theorem trace_paired_zero_inner_growth (n m c : Nat) (P A Z : Word) (G H G' H' : Nat)
    (hc : c≤18) (hn : c≠9) (hA : Bounded A)
    (h0 : pairWord n=template c P A Z G H)
    (h1 : pairWord (Lychrel196.orbit n m)=template c P A Z G' H')
    (U : Nat → Profile) (htrace : IsolatedTrace n m U)
    (hU0 : (U 0).row=shiftRow ((P.length:Int)+G) (interfaceProfile c A hc hn hA).row)
    (hUm : (U m).row=shiftRow ((P.length:Int)+G') (interfaceProfile c A hc hn hA).row)
    (k : Int) (hs : complementRow (reflect (interfaceProfile c A hc hn hA).row)=
      shiftRow k (interfaceProfile c A hc hn hA).row) :
    H'=H ∧ G≤G' ∧ 2*((G':Int)-G)=overflows (itinerary n m) ∧
      (G':Int)-G=overflows (itinerary n m)/2 := by
  have hr:=trace_return n m (interfaceProfile c A hc hn hA) U htrace
    ((P.length:Int)+G) ((P.length:Int)+G') hU0 hUm
  rw [show ((P.length:Int)+G')-((P.length:Int)+G)=(G':Int)-G by omega] at hr
  have hv:=complementary_velocity (itinerary n m) (interfaceProfile c A hc hn hA)
    rfl k ((G':Int)-G) hs hr
  have hw:=paired_width_identity n m c P A Z G H G' H' h0 h1
  have ho:=overflows_bounds (itinerary n m)
  exact ⟨by omega,by omega,hv,by omega⟩

end PaperInterfaceSymmetry

#print axioms PaperInterfaceSymmetry.transition_row
#print axioms PaperInterfaceSymmetry.trace_run
#print axioms PaperInterfaceSymmetry.trace_return
#print axioms PaperInterfaceSymmetry.trace_paired_zero_inner_growth
