import P196.Bands.Interfaces.InterfaceGrowth.Cuts

/-! The source's sufficient initial2m+3 margins construct the complete
literal ordinary isolation trace. No intermediate matching is a premise. -/

namespace PaperInterfaceGrowth

open Agent109 PaperIsolatedInterfaces PaperInterfaceSymmetry

theorem trace_from_initial_margins (n m : Nat) (u : Profile) (a b : Int)
    (h : Agree u (ordinaryProfile n) a b)
    (hl : a+2*(m:Int)+3≤u.lo) (hr : u.hi+2*(m:Int)+3≤b) :
    IsolatedTrace n m (fun t=>run (itinerary n t) u) := by
  intro t ht
  have h0:=ordinary_isolation n t u a b h (by omega) (by omega)
  have h1:=ordinary_isolation n (t+1) u a b h (by omega) (by omega)
  have hd : 0≤offset (clock (Lychrel196.orbit n t)) := by
    cases clock (Lychrel196.orbit n t) <;> simp [offset]
  refine ⟨a+(t:Int),b-(t:Int),?_⟩
  refine ⟨h0.1,?_,?_,?_,?_,?_⟩
  · change a+(t:Int)+1<(run (itinerary n t) u).lo-1+offset (clock (Lychrel196.orbit n t))
    have hh:=h0.2.1
    omega
  · change (run (itinerary n t) u).hi+1<b-(t:Int)-1
    have hh:=h0.2.2
    omega
  · intro i hi hj
    exact h1.1 i (by omega) (by omega)
  · have hh:=h1.2.1
    change a+(t:Int)+1<(run (itinerary n (t+1)) u).lo
    omega
  · have hh:=h1.2.2
    change (run (itinerary n (t+1)) u).hi<b-(t:Int)-1
    omega

theorem returning_from_windows (n m : Nat) (u : Profile) (hd : u.low≠u.high)
    (p q a b : Int)
    (h0 : Agree (atCut u hd p) (ordinaryProfile n) a b)
    (hl : a+2*(m:Int)+3≤(atCut u hd p).lo)
    (hr : (atCut u hd p).hi+2*(m:Int)+3≤b)
    (h1 : Agree (atCut u hd q) (ordinaryProfile (Lychrel196.orbit n m))
      (a+(m:Int)) (b-(m:Int)))
    (hql : a+(m:Int)<(atCut u hd q).lo)
    (hqr : (atCut u hd q).hi<b-(m:Int)) : Returning n m u hd p q := by
  have hi:=ordinary_isolation n m (atCut u hd p) a b h0 hl hr
  have he : (run (itinerary n m) (atCut u hd p)).row=(atCut u hd q).row := by
    apply rows_equal_from_window _ _ (a+(m:Int)) (b-(m:Int)) _
      (by have hh:=hi.2.1; omega) hql (by have hh:=hi.2.2; omega) hqr
    intro i ha hb
    exact (hi.1 i ha hb).trans (h1 i ha hb).symm
  exact ⟨fun t=>run (itinerary n t) (atCut u hd p),
    trace_from_initial_margins n m (atCut u hd p) a b h0 hl hr,rfl,he⟩

end PaperInterfaceGrowth

#print axioms PaperInterfaceGrowth.trace_from_initial_margins
#print axioms PaperInterfaceGrowth.returning_from_windows
