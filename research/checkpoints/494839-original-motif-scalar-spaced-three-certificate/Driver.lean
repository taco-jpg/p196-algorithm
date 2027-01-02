import P196.OriginalMotifScalarSpacedThreeCertificate
open P196.OriginalMotifScalarSpacedThreeLanguage
open P196.OriginalMotifScalarSpacedThreeCertificate
set_option autoImplicit false
set_option Elab.async false

example : List Nat :=
  @P196.OriginalMotifScalarSpacedThreeCertificate.ports

#print axioms P196.OriginalMotifScalarSpacedThreeCertificate.ports

example : Nat → List Nat :=
  @P196.OriginalMotifScalarSpacedThreeCertificate.previousPorts

#print axioms P196.OriginalMotifScalarSpacedThreeCertificate.previousPorts

example : ∀ (s z : Nat),
    Nat :=
  @P196.OriginalMotifScalarSpacedThreeCertificate.rank

#print axioms P196.OriginalMotifScalarSpacedThreeCertificate.rank

example : ∀ (s z : Nat),
    List (Nat × Nat) :=
  @P196.OriginalMotifScalarSpacedThreeCertificate.taggedBlockBack

#print axioms P196.OriginalMotifScalarSpacedThreeCertificate.taggedBlockBack

example : ∀ (s z b o : Nat)
    (h : (b,o)∈blockBack (s%640) z),
    (b,640*(s/640)+o)∈taggedBlockBack s z :=
  @P196.OriginalMotifScalarSpacedThreeCertificate.tagged_block_of_block

#print axioms P196.OriginalMotifScalarSpacedThreeCertificate.tagged_block_of_block

example : ∀ (s z : Nat),
    List (Nat × Nat × Nat) :=
  @P196.OriginalMotifScalarSpacedThreeCertificate.edges

#print axioms P196.OriginalMotifScalarSpacedThreeCertificate.edges

example : ∀ (v : Nat → Nat),
    Prop :=
  @P196.OriginalMotifScalarSpacedThreeCertificate.goodWord

#print axioms P196.OriginalMotifScalarSpacedThreeCertificate.goodWord

example : ∀ (n : Nat) (hn : 0<n) (v z o : Nat → Nat)
    (hv : goodWord v)
    (hz : ∀ j, z j<100)
    (hperiod : ∀ j, v (j+n)=v j ∧ z (j+n)=z j)
    (hblock : ∀ j, (z (j+1),o j)∈taggedBlockBack (v j) (z j)),
    goodWord o :=
  @P196.OriginalMotifScalarSpacedThreeCertificate.reverse_block_cycle_closed

#print axioms P196.OriginalMotifScalarSpacedThreeCertificate.reverse_block_cycle_closed

example : 186∈ports ∧ 1093∈ports ∧
    1093∈previousPorts 186 ∧ 186∈previousPorts 1093 ∧
    41∉ports ∧ 681∉ports :=
  @P196.OriginalMotifScalarSpacedThreeCertificate.endpoints

#print axioms P196.OriginalMotifScalarSpacedThreeCertificate.endpoints

example : ∀ (n k : Nat) (hn : 0<n) (s z : Nat → Nat → Nat)
    (hinit : s 0 0=41 ∨ s 0 0=681)
    (hterminal : ∀ j,
      (s k j=186 ∧ s k (j+1)=1093) ∨
      (s k j=1093 ∧ s k (j+1)=186))
    (hs : ∀ i, i≤k → ∀ j, s i (j+n)=s i j)
    (hz : ∀ i, i<k → ∀ j, z i (j+n)=z i j)
    (hzb : ∀ i, i<k → ∀ j, z i j<100)
    (hblock : ∀ i, i<k → ∀ j,
      (z i (j+1),s i j)∈taggedBlockBack (s (i+1) j) (z i j)),
    False :=
  @P196.OriginalMotifScalarSpacedThreeCertificate.spaced_three_abstract_obstruction

#print axioms P196.OriginalMotifScalarSpacedThreeCertificate.spaced_three_abstract_obstruction

