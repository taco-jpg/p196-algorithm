def BaseOnePairedPrefixReturn
    (e u : Nat → Nat) (E L origin currentStop selected : Nat) : Prop :=
  BaseOnePairedReturn e u E L origin currentStop selected ∧
  ∃ pairedN,
    MirroredSelectedPrefix u L (currentStop+5) selected ∧
    MirroredPairedStop e u E L (currentStop+4) selected pairedN ∧
    BelowAncestorPairedStop e u E L (currentStop+4) selected pairedN ∧
    selected-(currentStop+4+2*pairedN+1)<selected-currentStop ∧
    selected-(currentStop+4+2*pairedN+1)<selected-origin ∧
    (selected=E → currentStop+4+2*pairedN+1<selected)

def BaseOnePairedFrontier
    (e u : Nat → Nat) (E L origin currentStop selected : Nat) : Prop :=
  BaseOneStopFrontier e u E L origin currentStop selected ∧
  (u 0=1 → u 1=7 → u currentStop=4 →
    u (currentStop+1)=7 → u (currentStop+2)=7 →
    currentStop+3<selected → u (currentStop+3)=4 →
    BaseOnePairedPrefixReturn e u E L origin currentStop selected)

