import P196.FoldedCarryTransducer.Definitions
namespace Fusion196.SlowHighGaugeCore
set_option autoImplicit false
set_option warningAsError true

/-- Moving-gauge delay is the ordinary previous high digit for an
unshifted G, and the current low digit for a shifted G. -/
def PortLike (g sh l h d:Nat):Prop:=
  h=1∧(g=0→l=1)∧(g=1→
    (sh=0→l=1∧d=9)∧
    (sh=1→(l=1∧d=9)∨(l=0∧d=8)))

structure Cell (g sh q y l h d L H D:Nat):Prop where
  gBound:g≤1
  shiftBound:sh≤g
  qBound:q≤18
  yBound:y≤18
  lBound:l≤1
  hBound:h≤1
  LBound:L≤1
  HBound:H≤1
  dBound:d≤9
  DBound:D≤9
  low:L=(q+l)/10
  high:h=(q+H)/10
  flat:g=0→y=(q+l)%10+(q+H)%10
  growth:g=1∧sh=0→y=(q+l)%10+d∧D=(q+H)%10
  shifted:g=1∧sh=1→y=(q+H)%10+D∧d=(q+l)%10

theorem unshifted_full {g sh q y l h d L H D:Nat}
    (C:Cell g sh q y l h d L H D)(R:PortLike g sh L H D)
    (hg:g=1)(hs:sh=0):q=18:=by
  have hh:=R.1
  obtain ⟨hl,hd⟩:=(R.2.2 hg).1 hs
  have he:=(C.growth ⟨hg,hs⟩).2
  have hq:=C.qBound
  have hL:=C.low
  have hll:=C.lBound
  omega

theorem deficit_persists {g sh q y l h d L H D:Nat}
    (C:Cell g sh q y l h d L H D)(R:PortLike g sh L H D)
    (hq:q<18):y<18:=by
  have hh:=R.1
  have hg0:g=0∨g=1:=by have e:=C.gBound;omega
  have hll:=C.lBound
  have hL:=C.low
  rcases hg0 with hg|hg
  · have hl:=R.2.1 hg
    have he:=C.flat hg
    omega
  · have hsh:sh=0∨sh=1:=by have e:=C.shiftBound;omega
    rcases hsh with hs|hs
    · have e:=unshifted_full C R hg hs
      omega
    · obtain ⟨he,_⟩:=C.shifted ⟨hg,hs⟩
      rcases (R.2.2 hg).2 hs with ⟨hl,hd⟩|⟨hl,hd⟩
      · omega
      · omega

theorem propagate_left {g sh q y l h d L H D:Nat}
    (C:Cell g sh q y l h d L H D)(R:PortLike g sh L H D)
    (hq:q=18)(hy:y=18):PortLike g sh l h d:=by
  have hh:=R.1
  have hH:=C.high
  have hll:=C.lBound
  have hdd:=C.dBound
  have hL:=C.low
  refine ⟨by omega,?_,?_⟩
  · intro hg
    have he:=C.flat hg
    omega
  · intro hg
    constructor
    · intro hs
      have he:=(C.growth ⟨hg,hs⟩).1
      exact ⟨by omega,by omega⟩
    · intro hs
      have he:=(C.shifted ⟨hg,hs⟩).2
      by_cases hl:l=1
      · exact Or.inl ⟨hl,by omega⟩
      · exact Or.inr ⟨by omega,by omega⟩

/-- A right-hand profile of a moving matched-18 stock forces every
preceding moving ordinary column to be 18, provided unshifted growths
continue cofinally. No temporal periodicity or uniform time bound. -/
theorem backward_column
    (g sh q l h d L H D:Nat→Nat)
    (C:∀t,Cell (g t) (sh t) (q t) (q (t+1)) (l t) (h t) (d t) (L t) (H t) (D t))
    (R:∀t,PortLike (g t) (sh t) (L t) (H t) (D t))
    (cofinal:∀t,∃u,t≤u∧g u=1∧sh u=0):
    (∀t,q t=18)∧(∀t,PortLike (g t) (sh t) (l t) (h t) (d t)):=by
  have full:∀t,q t=18:=by
    intro t
    apply Classical.byContradiction
    intro hn
    have hlt:q t<18:=by have e:=(C t).qBound;omega
    obtain ⟨u,htu,hg,hs⟩:=cofinal t
    have persist:∀k,q (t+k)<18:=by
      intro k
      induction k with
      |zero=>simpa using hlt
      |succ k ih=>simpa only [Nat.add_assoc] using deficit_persists (C (t+k)) (R (t+k)) ih
    have hbad:=persist (u-t)
    rw [show t+(u-t)=u by omega] at hbad
    have he:=unshifted_full (C u) (R u) hg hs
    omega
  exact ⟨full,fun t=>propagate_left (C t) (R t) (full t) (full (t+1))⟩

#print axioms unshifted_full
#print axioms deficit_persists
#print axioms propagate_left
#print axioms backward_column
end Fusion196.SlowHighGaugeCore
