def SevenElevenBaseOneFrontierProgress
    (e u : Nat → Nat) (E L start i selected : Nat) : Prop :=
  SevenElevenBaseOneSelectedProgress e u E L start i selected ∧
  (∀ currentStop,
    i+10≤currentStop → currentStop≤selected → currentStop<E →
    Frame e u E L currentStop 1 →
    (u currentStop=4 ∨ u currentStop=6 ∨ u currentStop=8) →
    (currentStop=selected → u currentStop=8) →
    BaseOneStopProfile e u E L i currentStop selected ∧
    (u currentStop=4 →
      BaseOneAdvancedComplete e u E L currentStop selected ∧
      BaseOneSurvivingDeparture e u E L currentStop selected ∧
      (selected=E → BaseOneEndpointDeparture e u E L currentStop selected)))

