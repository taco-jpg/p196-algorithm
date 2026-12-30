import P196.Bands.Interfaces.InterfaceGrowth.Repeated

/-! REPORT_205 D5. Internal run increments are derived from the actual
ordinary isolated returns and literal run regions. Reflection contributes
the proved O-v velocity, with the original computed overflow count. -/

namespace PaperInterfaceGrowth

open Agent109 PaperIsolatedInterfaces PaperInterfaceSymmetry

theorem reflected_cut_displacement (n m : Nat) (u : Profile) (hd : u.low≠u.high)
    (p q v : Int) (h : Returning n m u.reflected hd.symm p q)
    (hr : (run (itinerary n m) u).row=shiftRow v u.row) :
    q=p+overflows (itinerary n m)-v := by
  have he:=returning_cut_displacement n m u.reflected hd.symm p q
    (overflows (itinerary n m)-v) h
    (reflected_return_velocity (itinerary n m) u v hr)
  omega

def singleRun (B E : Word) (s N : Nat) : Word := B++List.replicate N s++E

theorem single_run_length (B E : Word) (s N : Nat) :
    (singleRun B E s N).length=B.length+N+E.length := by
  simp only [singleRun,List.length_append,List.length_replicate]

/-- The complete long run is between two canonical returning cuts; all
remaining pieces of that exact region are fixed bounded words. -/
def Between (n m : Nat) (u v : Profile) (hu : u.low≠u.high) (hv : v.low≠v.high)
    (N N' : Nat) : Prop :=
  ∃ p q p' q' : Int, ∃ B E : Word,
    p<q ∧ u.high=v.low ∧ Returning n m u hu p p' ∧ Returning n m v hv q q' ∧
    RegionAt (pairWord n) (singleRun B E u.high N) p q ∧
    RegionAt (pairWord (Lychrel196.orbit n m)) (singleRun B E u.high N') p' q'

theorem single_run_displacement (n m : Nat) (B E : Word) (s N N' : Nat)
    (p q p' q' : Int)
    (h0 : RegionAt (pairWord n) (singleRun B E s N) p q)
    (h1 : RegionAt (pairWord (Lychrel196.orbit n m)) (singleRun B E s N') p' q') :
    (N':Int)-N=(q'-p')-(q-p) := by
  have hl0:=region_at_length _ _ _ _ h0
  have hl1:=region_at_length _ _ _ _ h1
  simp only [single_run_length,Int.natCast_add] at hl0 hl1
  omega

theorem internal_B_drift (n m : Nat) (u : Profile) (hd : u.low≠u.high)
    (v : Int) (hr : (run (itinerary n m) u).row=shiftRow v u.row)
    (N N' : Nat) (h : Between n m u u.reflected hd hd.symm N N') :
    (N':Int)-N=overflows (itinerary n m)-2*v := by
  obtain ⟨p,q,p',q',B,E,_,_,hp,hq,h0,h1⟩:=h
  have hvp:=returning_cut_displacement n m u hd p p' v hp hr
  have hvq:=reflected_cut_displacement n m u hd q q' v hq hr
  have hl:=single_run_displacement n m B E u.high N N' p q p' q' h0 h1
  omega

theorem internal_A_drift (n m : Nat) (u : Profile) (hd : u.low≠u.high)
    (v : Int) (hr : (run (itinerary n m) u).row=shiftRow v u.row)
    (N N' : Nat) (h : Between n m u.reflected u hd.symm hd N N') :
    (N':Int)-N=2*v-overflows (itinerary n m) := by
  obtain ⟨p,q,p',q',B,E,_,_,hp,hq,h0,h1⟩:=h
  have hvp:=reflected_cut_displacement n m u hd p p' v hp hr
  have hvq:=returning_cut_displacement n m u hd q q' v hq hr
  have hl:=single_run_displacement n m B E u.reflected.high N N' p q p' q' h0 h1
  omega

theorem two_types_no_strict_growth (n m : Nat) (u : Profile) (hd : u.low≠u.high)
    (v : Int) (hr : (run (itinerary n m) u).row=shiftRow v u.row)
    (A A' B B' : Nat)
    (hA : Between n m u.reflected u hd.symm hd A A')
    (hB : Between n m u u.reflected hd hd.symm B B') :
    ¬ (A<A' ∧ B<B') := by
  have ha:=internal_A_drift n m u hd v hr A A' hA
  have hb:=internal_B_drift n m u hd v hr B B' hB
  omega

theorem two_types_nonnegative_zero (n m : Nat) (u : Profile) (hd : u.low≠u.high)
    (v : Int) (hr : (run (itinerary n m) u).row=shiftRow v u.row)
    (A A' B B' : Nat)
    (hA : Between n m u.reflected u hd.symm hd A A')
    (hB : Between n m u u.reflected hd hd.symm B B')
    (ha : A≤A') (hb : B≤B') : A'=A ∧ B'=B ∧ 2*v=overflows (itinerary n m) := by
  have ha':=internal_A_drift n m u hd v hr A A' hA
  have hb':=internal_B_drift n m u hd v hr B B' hB
  omega

def AlternatingInternal (n m : Nat) (u : Profile) (hd : u.low≠u.high)
    (k : Nat) (N N' : Nat → Nat) : Prop :=
  ∀ j,0<j → j+1<k →
    if j%2=0 then Between n m u.reflected u hd.symm hd (N j) (N' j)
    else Between n m u u.reflected hd hd.symm (N j) (N' j)

theorem alternating_internal_drift (n m : Nat) (u : Profile) (hd : u.low≠u.high)
    (v : Int) (hr : (run (itinerary n m) u).row=shiftRow v u.row)
    (k : Nat) (N N' : Nat → Nat) (h : AlternatingInternal n m u hd k N N')
    (j : Nat) (hj : 0<j) (hj' : j+1<k) :
    (N' j:Int)-N j=if j%2=0 then 2*v-overflows (itinerary n m)
      else overflows (itinerary n m)-2*v := by
  have hh:=h j hj hj'
  by_cases he : j%2=0
  · simp only [he,if_true] at hh ⊢
    exact internal_A_drift n m u hd v hr _ _ hh
  · simp only [he,if_false] at hh ⊢
    exact internal_B_drift n m u hd v hr _ _ hh

theorem five_runs_no_all_strict_growth (n m : Nat) (u : Profile) (hd : u.low≠u.high)
    (v : Int) (hr : (run (itinerary n m) u).row=shiftRow v u.row)
    (k : Nat) (hk : 5≤k) (N N' : Nat → Nat)
    (h : AlternatingInternal n m u hd k N N') : ¬ (∀ j,j<k → N j<N' j) := by
  intro hg
  have hB:=h 1 (by omega) (by omega)
  have hA:=h 2 (by omega) (by omega)
  simp only [Nat.reduceMod,if_true,if_false] at hA hB
  exact two_types_no_strict_growth n m u hd v hr _ _ _ _ hA hB
    ⟨hg 2 (by omega),hg 1 (by omega)⟩

theorem five_runs_nonnegative_internal_zero (n m : Nat) (u : Profile) (hd : u.low≠u.high)
    (v : Int) (hr : (run (itinerary n m) u).row=shiftRow v u.row)
    (k : Nat) (hk : 5≤k) (N N' : Nat → Nat)
    (h : AlternatingInternal n m u hd k N N')
    (hg : ∀ j,0<j → j+1<k → N j≤N' j) :
    2*v=overflows (itinerary n m) ∧ ∀ j,0<j → j+1<k → N' j=N j := by
  have hB:=h 1 (by omega) (by omega)
  have hA:=h 2 (by omega) (by omega)
  simp only [Nat.reduceMod,if_true,if_false] at hA hB
  have hh:=two_types_nonnegative_zero n m u hd v hr _ _ _ _ hA hB
    (hg 2 (by omega) (by omega)) (hg 1 (by omega) (by omega))
  refine ⟨hh.2.2,?_⟩
  intro j hj hj'
  have he:=alternating_internal_drift n m u hd v hr k N N' h j hj hj'
  split at he <;> omega

end PaperInterfaceGrowth

#print axioms PaperInterfaceGrowth.reflected_cut_displacement
#print axioms PaperInterfaceGrowth.single_run_displacement
#print axioms PaperInterfaceGrowth.internal_B_drift
#print axioms PaperInterfaceGrowth.internal_A_drift
#print axioms PaperInterfaceGrowth.two_types_no_strict_growth
#print axioms PaperInterfaceGrowth.two_types_nonnegative_zero
#print axioms PaperInterfaceGrowth.alternating_internal_drift
#print axioms PaperInterfaceGrowth.five_runs_no_all_strict_growth
#print axioms PaperInterfaceGrowth.five_runs_nonnegative_internal_zero
