import P196.OriginalMotifScalarSpacedFourLanguage
open P196.OriginalMotifScalarSpacedFourLanguage
set_option autoImplicit false
example : Nat → Nat → Nat := seam
example : (Nat → Nat) → Nat := mask4
example : (Nat → Nat) → (Nat → Nat) → Nat → Nat := blockPort
example : Nat → Nat → List (Nat × Nat) := blockBack
example : List Nat := ports
example : Nat → List Nat := previousPorts
example : Nat → Nat → Nat := rank
example : Nat → Nat → List (Nat × Nat × Nat) := edges
example : (Nat → Nat) → Prop := goodWord
example (s : Nat) (a b lin hout : Nat → Nat)
    (ha : ∀ t, t≤4 → a t<10) (hb : ∀ t, t≤4 → b t<10)
    (hli : ∀ t, t<4 → lin t≤1)
    (hl : ∀ t, t<4 → (a t+b t+lin t)/10=(s/10/16)/2^t%2)
    (ha' : ∀ t, t<4 → a (t+1)=(a t+b t+lin t)%10)
    (hh : ∀ t, t<4 → hout t=(a t+b t+(s/10%16)/2^t%2)/10)
    (hb' : ∀ t, t<4 → (a t+b t+(s/10%16)/2^t%2)%10=
        (if t=3 then s%10 else b (t+1))) :
    (seam (a 0) (b 0),blockPort lin hout (b 4))∈
      blockBack s (seam (a 4) (b 4)) :=
  blockBack_of_cells s a b lin hout ha hb hli hl ha' hh hb'
example (s z p b o : Nat) (hp : p∈previousPorts s)
    (hb : (b,o)∈blockBack s z) : (p,b,o)∈edges s z :=
  edge_of_block s z p b o hp hb
example (n : Nat) (hn : 0<n) (v z o : Nat → Nat)
    (hv : goodWord v) (hz : ∀ j, z j<100)
    (hperiod : ∀ j, v (j+n)=v j ∧ z (j+n)=z j)
    (hblock : ∀ j, (z (j+1),o j)∈blockBack (v j) (z j)) :
    goodWord o :=
  reverse_block_cycle_closed n hn v z o hv hz hperiod hblock
example : 1703∈ports ∧ 1703∈previousPorts 1703 ∧
    856∈ports ∧ 856∈previousPorts 856 ∧ 81∉ports := endpoints
example (n k : Nat) (hn : 0<n) (s z : Nat → Nat → Nat)
    (hinit : s 0 0=81)
    (hterminal : (∀ j, s k j=1703) ∨ (∀ j, s k j=856))
    (hs : ∀ i, i≤k → ∀ j, s i (j+n)=s i j)
    (hz : ∀ i, i<k → ∀ j, z i (j+n)=z i j)
    (hzb : ∀ i, i<k → ∀ j, z i j<100)
    (hblock : ∀ i, i<k → ∀ j,
      (z i (j+1),s i j)∈blockBack (s (i+1) j) (z i j)) : False :=
  spaced_four_abstract_obstruction n k hn s z hinit hterminal hs hz hzb hblock
#print axioms blockBack_of_cells
#print axioms edge_of_block
#print axioms reverse_block_cycle_closed
#print axioms endpoints
#print axioms spaced_four_abstract_obstruction
