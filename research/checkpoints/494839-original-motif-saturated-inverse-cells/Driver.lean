import P196.OriginalMotifSaturatedInverseCells

open P196.OriginalMotifSaturatedInverseCells
set_option autoImplicit false
set_option Elab.async false

example : ∀ (k : Nat) (l h D : Nat → Nat),
    Prop :=
  @P196.OriginalMotifSaturatedInverseCells.InverseFamily

#print axioms P196.OriginalMotifSaturatedInverseCells.InverseFamily

example : ∀ (k : Nat) (a b lo ho li hi D : Nat → Nat)
    (hk : k ≤ 1)
    (ha : ∀ t, a t ≤ 9) (hb : ∀ t, b t ≤ 9)
    (hlo : ∀ t, lo t ≤ 1) (hli : ∀ t, li t ≤ 1)
    (hf : InverseFamily k li hi D)
    (he0 : ∀ r, a (2*r+1)+10*li (2*r) =
      a (2*r)+b (2*r)+lo (2*r))
    (he1 : ∀ r, b (2*r+1)+10*ho (2*r) =
      a (2*r)+b (2*r)+hi (2*r))
    (ho0 : ∀ r, a (2*r+2)+10*li (2*r+1) =
      a (2*r+1)+b (2*r+1)+lo (2*r+1))
    (ho1 : ∀ r, D r+10*ho (2*r+1) =
      a (2*r+1)+b (2*r+1)+hi (2*r+1)),
    InverseFamily k (fun t => lo (t+2)) (fun t => ho (t+2))
      (fun r => b (2*r+4)) :=
  @P196.OriginalMotifSaturatedInverseCells.inverse_family_tail

#print axioms P196.OriginalMotifSaturatedInverseCells.inverse_family_tail

example : ∀ (k : Nat) (l h D : Nat → Nat)
    (hf : InverseFamily k l h D)
    (hl : ∀ t, l t = 0) (hD : ∀ r, D r = 1),
    False :=
  @P196.OriginalMotifSaturatedInverseCells.inverse_family_outer_contradiction

#print axioms P196.OriginalMotifSaturatedInverseCells.inverse_family_outer_contradiction
