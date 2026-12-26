def BaseOneSurvivingDeparture
    (e u : Nat → Nat) (E L currentStop selected : Nat) : Prop :=
  let nextStop := currentStop+1
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  (nextStop<selected ∧ u nextStop=4 ∧
    OddFourFourNineProgress e u E L currentStop selected) ∨
  (nextStop<selected ∧ u nextStop=7 ∧
    OddSevenFollowing e u E L currentStop selected) ∨
  (nextStop<selected ∧ u nextStop=8 ∧
    OddEightFollowing e u E L currentStop selected) ∨
  (nextStop=selected ∧
    FourNextExitRows (u nextStop) (T nextStop) (R nextStop) (Q nextStop)
      (carry u (L-(nextStop+1))) (carry T (L-(nextStop+1)))
      (carry R (L-(nextStop+1))))

def BaseOneEndpointDeparture
    (e u : Nat → Nat) (E L currentStop selected : Nat) : Prop :=
  let nextStop := currentStop+1
  let followingStop := nextStop+1
  (nextStop<selected ∧ u nextStop=4 ∧
    OddFourFourNineProgress e u E L currentStop selected) ∨
  (nextStop<selected ∧ u nextStop=7 ∧
    OddSevenFollowing e u E L currentStop selected ∧
    followingStop<selected ∧
    (u followingStop=7 ∨ u followingStop=8)) ∨
  (nextStop<selected ∧ u nextStop=8 ∧
    OddEightFollowing e u E L currentStop selected ∧
    followingStop<selected ∧ u followingStop=13 ∧
    MirroredThirdRow u L followingStop=9)

def BaseOneStopFrontier
    (e u : Nat → Nat) (E L origin currentStop selected : Nat) : Prop :=
  BaseOneStopProfile e u E L origin currentStop selected ∧
  (u 0=1 → u currentStop=4 →
    BaseOneAdvancedComplete e u E L currentStop selected ∧
    BaseOneSurvivingDeparture e u E L currentStop selected ∧
    (selected=E → BaseOneEndpointDeparture e u E L currentStop selected))

