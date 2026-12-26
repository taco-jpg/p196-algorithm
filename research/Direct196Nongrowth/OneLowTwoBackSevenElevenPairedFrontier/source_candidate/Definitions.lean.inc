def SevenElevenPairedFrontierProgress
    (e u : Nat → Nat) (E L start i selected : Nat) : Prop :=
  SevenElevenBaseOneFrontierProgress e u E L start i selected ∧
  (∀ currentStop,
    i+10≤currentStop → currentStop≤selected → currentStop<E →
    Frame e u E L currentStop 1 →
    (u currentStop=4 ∨ u currentStop=6 ∨ u currentStop=8) →
    (currentStop=selected → u currentStop=8) →
    u 1=7 → u currentStop=4 →
    u (currentStop+1)=7 → u (currentStop+2)=7 →
    currentStop+3<selected → u (currentStop+3)=4 →
    BaseOnePairedPrefixReturn e u E L i currentStop selected)

