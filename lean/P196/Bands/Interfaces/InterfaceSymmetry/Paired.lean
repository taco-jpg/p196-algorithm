import P196.Bands.Interfaces.InterfaceSymmetry.Layouts

/-! The paired-template corollary in original ordinary semantics. Literal
return words and explicit noncollision windows derive the profile return;
neither its displacement nor the desired inner-run conclusion is assumed. -/

namespace PaperInterfaceSymmetry

open Agent109 PaperIsolatedInterfaces

theorem paired_width_identity (n m c : Nat) (P A Z : Word) (G H G' H' : Nat)
    (h0 : pairWord n=template c P A Z G H)
    (h1 : pairWord (Lychrel196.orbit n m)=template c P A Z G' H') :
    2*((G':Int)-G)+2*((H':Int)-H)=overflows (itinerary n m) := by
  have hw:=ordinary_overflows_width n m
  rw [h0,h1,paired_template_length,paired_template_length] at hw
  simp only [Int.natCast_add,Int.natCast_mul] at hw
  omega

/-- The first return inequality places the returned core after the
retained left reset boundary; the second places its end before the right
reset boundary. They are concrete no-collision conditions, not velocity
or drift equations. Initial runs provide the source's 2m+3 isolation. -/
theorem paired_isolated_return (n m c : Nat) (P A Z : Word) (G H G' H' : Nat)
    (hc : c≤18) (hn : c≠9) (hA : Bounded A)
    (h0 : pairWord n=template c P A Z G H)
    (h1 : pairWord (Lychrel196.orbit n m)=template c P A Z G' H')
    (hG : 2*m+3≤G) (hH : 2*m+3≤H)
    (hleft : m<G') (hright : G'+m<G+H) :
    (run (itinerary n m) (interfaceProfile c A hc hn hA)).row=
      shiftRow ((G':Int)-G) (interfaceProfile c A hc hn hA).row := by
  let u:=interfaceProfile c A hc hn hA
  let p : Int:=P.length
  let a : Int:=p+G
  let a' : Int:=p+G'
  let b : Int:=p+G+A.length+H
  have hstart : Agree (u.shift a) (ordinaryProfile n) p b := by
    intro i hi hj
    change ((interfaceProfile c A hc hn hA).shift ((P.length:Int)+G)).row i=
      extend (pairWord n) i
    rw [h0]
    exact paired_template_window c P A Z G H hc hn hA i hi hj
  have hiso:=ordinary_isolation n m (u.shift a) p b hstart
    (by change p+2*(m:Int)+3≤0+a; dsimp [p,a]; omega)
    (by change (A.length:Int)+a+2*(m:Int)+3≤b; dsimp [a,b]; omega)
  have hw:=paired_width_identity n m c P A Z G H G' H' h0 h1
  have ho:=overflows_bounds (itinerary n m)
  have hsum : (G:Int)+H≤(G':Int)+H' := by omega
  have hagree : Agree (run (itinerary n m) (u.shift a)) (u.shift a') (p+m) (b-m) := by
    intro i hi hj
    have he:=hiso.1 i hi hj
    rw [h1] at he
    have ht:=paired_template_window c P A Z G' H' hc hn hA i
      (by dsimp [p] at hi; omega)
      (by dsimp [p,b] at hj; omega)
    exact he.trans ht.symm
  have he:=rows_equal_from_window (run (itinerary n m) (u.shift a)) (u.shift a')
    (p+m) (b-m) hagree (by have hh:=hiso.2.1; omega)
    (by change p+(m:Int)<0+a'; dsimp [a']; omega)
    (by have hh:=hiso.2.2; omega)
    (by change (A.length:Int)+a'<b-(m:Int); dsimp [a',b]; omega)
  rw [run_translation] at he
  have hu:=unshift_equality (run (itinerary n m) u).row u.row a a' he
  have hd : a'-a=(G':Int)-G := by dsimp [a,a']; omega
  rwa [hd] at hu

/-- REPORT_205 D7's paired-template consequence under explicit finite
isolation/no-collision geometry. The exact ordinary return itself yields
the profile displacement G'-G and the whole-width accounting. -/
theorem paired_zero_inner_growth (n m c : Nat) (P A Z : Word) (G H G' H' : Nat)
    (hc : c≤18) (hn : c≠9) (hA : Bounded A)
    (h0 : pairWord n=template c P A Z G H)
    (h1 : pairWord (Lychrel196.orbit n m)=template c P A Z G' H')
    (hG : 2*m+3≤G) (hH : 2*m+3≤H)
    (hleft : m<G') (hright : G'+m<G+H)
    (k : Int) (hs : complementRow (reflect (interfaceProfile c A hc hn hA).row)=
      shiftRow k (interfaceProfile c A hc hn hA).row) :
    H'=H ∧ G≤G' ∧ 2*((G':Int)-G)=overflows (itinerary n m) ∧
      (G':Int)-G=overflows (itinerary n m)/2 := by
  have hr:=paired_isolated_return n m c P A Z G H G' H' hc hn hA h0 h1 hG hH hleft hright
  have hv:=complementary_velocity (itinerary n m) (interfaceProfile c A hc hn hA)
    rfl k ((G':Int)-G) hs hr
  have hw:=paired_width_identity n m c P A Z G H G' H' h0 h1
  have ho:=overflows_bounds (itinerary n m)
  exact ⟨by omega,by omega,hv,by omega⟩

end PaperInterfaceSymmetry

#print axioms PaperInterfaceSymmetry.paired_width_identity
#print axioms PaperInterfaceSymmetry.paired_isolated_return
#print axioms PaperInterfaceSymmetry.paired_zero_inner_growth
