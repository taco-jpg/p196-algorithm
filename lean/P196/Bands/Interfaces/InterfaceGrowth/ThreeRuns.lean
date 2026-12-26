import P196.Bands.Interfaces.InterfaceGrowth.Alternating

/-! REPORT_205 D5's symmetric three-run exception. The fixed cap/core
word and actual canonical width determine all three run increments.
The center run is single, so no even-center-increment premise is added. -/

namespace PaperInterfaceGrowth

open Agent109 PaperIsolatedInterfaces PaperInterfaceSymmetry

def threeWord (a b : Nat) (P I : Word) (G H : Nat) : Word :=
  P++List.replicate G a++I++List.replicate H b++I.reverse++
    List.replicate G a++P.reverse

theorem three_word_length (a b : Nat) (P I : Word) (G H : Nat) :
    (threeWord a b P I G H).length=2*P.length+2*I.length+2*G+H := by
  simp only [threeWord,List.length_append,List.length_replicate,List.length_reverse]
  omega

theorem three_run_width_identity (n m a b : Nat) (P I : Word) (G H G' H' : Nat)
    (h0 : pairWord n=threeWord a b P I G H)
    (h1 : pairWord (Lychrel196.orbit n m)=threeWord a b P I G' H') :
    2*((G':Int)-G)+((H':Int)-H)=overflows (itinerary n m) := by
  have hw:=ordinary_overflows_width n m
  rw [h0,h1,three_word_length,three_word_length] at hw
  simp only [Int.natCast_add,Int.natCast_mul] at hw
  omega

/-- The isolated interface's fixed origin is the end of the fixed cap
and the first complete run. Canonical cut offsets are retained exactly. -/
theorem three_run_drift (n m a b : Nat) (P I : Word) (G H G' H' : Nat)
    (u : Profile) (hd : u.low≠u.high) (v : Int)
    (h0 : pairWord n=threeWord a b P I G H)
    (h1 : pairWord (Lychrel196.orbit n m)=threeWord a b P I G' H')
    (ht : Returning n m u hd ((P.length:Int)+G+canonicalCut u hd)
      ((P.length:Int)+G'+canonicalCut u hd))
    (hr : (run (itinerary n m) u).row=shiftRow v u.row) :
    (G':Int)-G=v ∧ (H':Int)-H=overflows (itinerary n m)-2*v := by
  have hc:=returning_cut_displacement n m u hd _ _ v ht hr
  have hw:=three_run_width_identity n m a b P I G H G' H' h0 h1
  omega

theorem three_run_drift_vector (n m a b : Nat) (P I : Word) (G H G' H' : Nat)
    (u : Profile) (hd : u.low≠u.high) (v : Int)
    (h0 : pairWord n=threeWord a b P I G H)
    (h1 : pairWord (Lychrel196.orbit n m)=threeWord a b P I G' H')
    (ht : Returning n m u hd ((P.length:Int)+G+canonicalCut u hd)
      ((P.length:Int)+G'+canonicalCut u hd))
    (hr : (run (itinerary n m) u).row=shiftRow v u.row) :
    ((G':Int)-G,(H':Int)-H,(G':Int)-G)=(v,overflows (itinerary n m)-2*v,v) := by
  obtain ⟨hG,hH⟩:=three_run_drift n m a b P I G H G' H' u hd v h0 h1 ht hr
  rw [hG,hH]

theorem three_run_strict_requirements (n m a b : Nat) (P I : Word) (G H G' H' : Nat)
    (u : Profile) (hd : u.low≠u.high) (v : Int)
    (h0 : pairWord n=threeWord a b P I G H)
    (h1 : pairWord (Lychrel196.orbit n m)=threeWord a b P I G' H')
    (ht : Returning n m u hd ((P.length:Int)+G+canonicalCut u hd)
      ((P.length:Int)+G'+canonicalCut u hd))
    (hr : (run (itinerary n m) u).row=shiftRow v u.row)
    (hG : G<G') (hH : H<H') :
    0<v ∧ 2*v<overflows (itinerary n m) ∧ 3≤overflows (itinerary n m) ∧ 3≤m := by
  have hd':=three_run_drift n m a b P I G H G' H' u hd v h0 h1 ht hr
  have ho:=overflows_bounds (itinerary n m)
  rw [itinerary_length] at ho
  omega

end PaperInterfaceGrowth

#print axioms PaperInterfaceGrowth.three_word_length
#print axioms PaperInterfaceGrowth.three_run_width_identity
#print axioms PaperInterfaceGrowth.three_run_drift
#print axioms PaperInterfaceGrowth.three_run_drift_vector
#print axioms PaperInterfaceGrowth.three_run_strict_requirements
