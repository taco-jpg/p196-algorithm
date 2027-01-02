import P196.OriginalMotifScalarSpacedThreeLanguage
open P196.OriginalMotifScalarSpacedThreeLanguage
set_option autoImplicit false
set_option Elab.async false

example : ∀ (a b : Nat),
    Nat :=
  @P196.OriginalMotifScalarSpacedThreeLanguage.seam

#print axioms P196.OriginalMotifScalarSpacedThreeLanguage.seam

example : ∀ (f : Nat → Nat),
    Nat :=
  @P196.OriginalMotifScalarSpacedThreeLanguage.mask3

#print axioms P196.OriginalMotifScalarSpacedThreeLanguage.mask3

example : ∀ (l h : Nat → Nat) (d : Nat),
    Nat :=
  @P196.OriginalMotifScalarSpacedThreeLanguage.blockPort

#print axioms P196.OriginalMotifScalarSpacedThreeLanguage.blockPort

example : ∀ (s z : Nat),
    List (Nat × Nat) :=
  @P196.OriginalMotifScalarSpacedThreeLanguage.blockBack

#print axioms P196.OriginalMotifScalarSpacedThreeLanguage.blockBack

example : ∀ (s : Nat) (a b lin hout : Nat → Nat)
    (ha : ∀ t, t≤3 → a t<10) (hb : ∀ t, t≤3 → b t<10)
    (hli : ∀ t, t<3 → lin t≤1)
    (hl : ∀ t, t<3 →
      (a t+b t+lin t)/10=(s/10/8)/2^t%2)
    (ha' : ∀ t, t<3 → a (t+1)=(a t+b t+lin t)%10)
    (hh : ∀ t, t<3 →
      hout t=(a t+b t+(s/10%8)/2^t%2)/10)
    (hb' : ∀ t, t<3 →
      (a t+b t+(s/10%8)/2^t%2)%10=
        (if t=2 then s%10 else b (t+1))),
    (seam (a 0) (b 0),blockPort lin hout (b 3))∈
      blockBack s (seam (a 3) (b 3)) :=
  @P196.OriginalMotifScalarSpacedThreeLanguage.blockBack_of_cells

#print axioms P196.OriginalMotifScalarSpacedThreeLanguage.blockBack_of_cells

example : blockPort (fun t => t%2) (fun t => t%2) 6 = 186 ∧
    blockPort (fun t => 1-t%2) (fun t => 1-t%2) 3 = 453 ∧
    blockPort (fun _ => 0) (fun t => if t=2 then 1 else 0) 1 = 41 :=
  @P196.OriginalMotifScalarSpacedThreeLanguage.uniform_endpoints

#print axioms P196.OriginalMotifScalarSpacedThreeLanguage.uniform_endpoints

