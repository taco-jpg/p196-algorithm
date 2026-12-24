import P196.Bands.Interfaces.InterfaceSymmetry.Trace

/-! Canonical physical cuts and actual isolated returns. Returning profiles
are identified by literal ordinary neighborhoods, not by a supplied update
recurrence or desired displacement equation. -/

namespace PaperInterfaceGrowth

open Agent109 PaperIsolatedInterfaces PaperInterfaceSymmetry

theorem canonical_cut_in_core (u : Profile) (hd : u.low≠u.high) :
    u.lo≤canonicalCut u hd ∧ canonicalCut u hd≤u.hi := by
  have hc:=canonicalCut_spec u hd
  constructor
  · by_cases h : u.lo≤canonicalCut u hd
    · exact h
    · exact False.elim (hc.1 (u.left_tail _ (by omega)))
  · by_cases h : canonicalCut u hd≤u.hi
    · exact h
    · have he:=hc.2 u.hi (by omega)
      rw [u.right_tail u.hi (by omega)] at he
      exact False.elim (hd he.symm)

noncomputable def atCut (u : Profile) (hd : u.low≠u.high) (p : Int) : Profile :=
  u.shift (p-canonicalCut u hd)

theorem atCut_spec (u : Profile) (hd : u.low≠u.high) (p : Int) :
    IsCut (atCut u hd p).row u.low p := by
  have h:=shift_cut u.row u.low (canonicalCut u hd) (p-canonicalCut u hd)
    (canonicalCut_spec u hd)
  rwa [show canonicalCut u hd+(p-canonicalCut u hd)=p by omega] at h

/-- A first departure inside a literal finite-word window. -/
def LocalCut (W : Word) (A : Nat) (a c : Int) : Prop :=
  extend W c≠A ∧ ∀ i,a≤i → i<c → extend W i=A

theorem ordinary_canonical_cut (n : Nat) (u : Profile) (hd : u.low≠u.high)
    (a b p : Int) (h : Agree (atCut u hd p) (ordinaryProfile n) a b)
    (ha : a≤p) (hb : p<b) : LocalCut (pairWord n) u.low a p := by
  have hc:=atCut_spec u hd p
  refine ⟨?_,?_⟩
  · have he:=h p ha hb
    exact fun heq=>hc.1 (he.trans heq)
  · intro i hi hj
    have he:=h i hi (by omega)
    exact he.symm.trans (hc.2 i hj)

def Returning (n m : Nat) (u : Profile) (hd : u.low≠u.high) (p q : Int) : Prop :=
  ∃ U : Nat → Profile, IsolatedTrace n m U ∧
    (U 0).row=(atCut u hd p).row ∧ (U m).row=(atCut u hd q).row

theorem returning_velocity (n m : Nat) (u : Profile) (hd : u.low≠u.high)
    (p q : Int) (h : Returning n m u hd p q) :
    (run (itinerary n m) u).row=shiftRow (q-p) u.row := by
  obtain ⟨U,htrace,h0,h1⟩:=h
  have ht:=trace_return n m u U htrace (p-canonicalCut u hd) (q-canonicalCut u hd) h0 h1
  rwa [show (q-canonicalCut u hd)-(p-canonicalCut u hd)=q-p by omega] at ht

theorem returning_cut_displacement (n m : Nat) (u : Profile) (hd : u.low≠u.high)
    (p q v : Int) (h : Returning n m u hd p q)
    (hr : (run (itinerary n m) u).row=shiftRow v u.row) : q=p+v := by
  have hv:=translations_injective u hd (q-p) v
    ((returning_velocity n m u hd p q h).symm.trans hr)
  omega

theorem repeated_return_cuts (n m : Nat) (u : Profile) (hd : u.low≠u.high)
    (p q p' q' : Int) (hpq : p<q)
    (hp : Returning n m u hd p p') (hq : Returning n m u hd q q') :
    p'<q' ∧ q'-p'=q-p ∧ p'-p=q'-q := by
  have hv:=translations_injective u hd (p'-p) (q'-q)
    ((returning_velocity n m u hd p p' hp).symm.trans
      (returning_velocity n m u hd q q' hq))
  omega

end PaperInterfaceGrowth

#print axioms PaperInterfaceGrowth.canonical_cut_in_core
#print axioms PaperInterfaceGrowth.atCut_spec
#print axioms PaperInterfaceGrowth.ordinary_canonical_cut
#print axioms PaperInterfaceGrowth.returning_velocity
#print axioms PaperInterfaceGrowth.returning_cut_displacement
#print axioms PaperInterfaceGrowth.repeated_return_cuts
