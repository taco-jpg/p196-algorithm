import P196.Automata.RootLanguages.AdjacentCounts.Main

/-! Literal finite-history cuts recover every recorded field after
temporal gluing. These identities prevent hidden counting multiplicity. -/
namespace P196.PaperAdjacentTransferCounts

open PaperAdjacentOnes PaperAdjacentCounts

def takeTrace (n : Nat) (tr : Trace) : Trace :=
  ⟨tr.start,value tr n,tr.coefficients.take n,tr.carries.take n,tr.ports.take n⟩

def dropTrace (n : Nat) (tr : Trace) : Trace :=
  ⟨value tr n,tr.stop,tr.coefficients.drop n,tr.carries.drop n,tr.ports.drop n⟩

theorem takeTrace_join {gs hs : List Bool} {ss tt : List Port} {x : Nat} {a b : Trace}
    (ha : Realizes gs ss x a) (hb : Realizes hs tt a.stop b) :
    takeTrace gs.length (join a b)=a := by
  obtain ⟨_,hx,hc,hp⟩ := realizes_lengths ha
  exact trace_ext rfl (split_boundary ha hb) (List.take_left' hx)
    (List.take_left' hc) (List.take_left' hp)

theorem dropTrace_join {gs hs : List Bool} {ss tt : List Port} {x : Nat} {a b : Trace}
    (ha : Realizes gs ss x a) (hb : Realizes hs tt a.stop b) :
    dropTrace gs.length (join a b)=b := by
  obtain ⟨_,hx,hc,hp⟩ := realizes_lengths ha
  exact trace_ext ((split_boundary ha hb).trans hb.start_eq.symm) rfl
    (List.drop_left' hx) (List.drop_left' hc) (List.drop_left' hp)

def dropThree (n : Nat) (h : Three) : Three :=
  ⟨dropTrace n h.one,dropTrace n h.two,dropTrace n h.three⟩

theorem dropThree_join (a b : Bool) {k : Nat} {h : Three} (hh : BasedThree k h) :
    dropThree 5 (joinThree (threeBlock a b) h)=h := by
  obtain ⟨h0,_,h1,_,h2,_⟩ := hh
  exact three_ext (dropTrace_join (rootBlock_realizes false) h0)
    (dropTrace_join secondBlock_realizes h1) (dropTrace_join (thirdBlock_realizes a b) h2)

end P196.PaperAdjacentTransferCounts
