import P196.UniformSixRelaxationProbe.SharedPredecessorSix

/-! Pure rejections of the seven null-witness port tuples in the saved
six-row refinement. These are propositions about the existing Supported
predicate itself. Witnesses are eliminated explicitly; no existential
decision search, physical converse, or new odd-turn theorem is used. -/
namespace UniformSixRelaxationProbe.SixRejectedPorts
open SharedPredecessorSix

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- The two first-port variants share the impossible hidden triple 5,12,12. -/
private theorem reject_fall_five (a0 a1 l0 h0 : Nat) :
    ¬ Supported a0 a1 4 7 16 12 l0 0 1 1 0 h0 1 0 0 1 := by
  intro hs
  unfold Supported at hs
  rcases hs with
    ⟨v0,hv0,k0,hk0,v1,hv1,k1,hk1,v2,hv2,k2,hk2,
      v3,hv3,k3,hk3,v4,hv4,k4,hk4,
      hl0,hl1,hl2,hl3,hl4,he0,he2,he4,
      hlo0,hhi0,ho1,hlo2,hhi2,ho3,rise,fall⟩
  clear hl0 he0 hlo0 hhi0 rise
  clear hv0 hk0 v0 k0
  have h2 : v2=12 := by clear fall; omega
  have h1 : v1=5 := by clear fall; omega
  have h4 : v4=5 := by clear fall; omega
  have h3 : v3=12 := by clear fall; omega
  have bad := fall (by omega) (by omega) (by omega)
  omega

/-- The two next first-port variants share the impossible hidden triple 4,10,10. -/
private theorem reject_fall_four (a0 a1 l0 h0 : Nat) :
    ¬ Supported a0 a1 9 0 2 2 l0 0 1 1 0 h0 1 0 0 0 := by
  intro hs
  unfold Supported at hs
  rcases hs with
    ⟨v0,hv0,k0,hk0,v1,hv1,k1,hk1,v2,hv2,k2,hk2,
      v3,hv3,k3,hk3,v4,hv4,k4,hk4,
      hl0,hl1,hl2,hl3,hl4,he0,he2,he4,
      hlo0,hhi0,ho1,hlo2,hhi2,ho3,rise,fall⟩
  clear hl0 he0 hlo0 hhi0 rise
  clear hv0 hk0 v0 k0
  have h2 : v2=10 := by clear fall; omega
  have h1 : v1=4 := by clear fall; omega
  have h4 : v4=0 := by clear fall; omega
  have h3 : v3=10 := by clear fall; omega
  have bad := fall (by omega) (by omega) (by omega)
  omega

/-- This is the pure predicate rejection of the earlier physical control.
The same three hidden states are 10,0,0; the imported rise guard is retained. -/
private theorem reject_rise_ten (a0 a1 l0 h0 : Nat) :
    ¬ Supported a0 a1 11 2 4 4 l0 1 0 0 0 h0 0 1 0 0 := by
  intro hs
  unfold Supported at hs
  rcases hs with
    ⟨v0,hv0,k0,hk0,v1,hv1,k1,hk1,v2,hv2,k2,hk2,
      v3,hv3,k3,hk3,v4,hv4,k4,hk4,
      hl0,hl1,hl2,hl3,hl4,he0,he2,he4,
      hlo0,hhi0,ho1,hlo2,hhi2,ho3,rise,fall⟩
  clear hl0 he0 hlo0 hhi0 fall
  clear hv0 hk0 v0 k0
  have h2 : v2=0 := by clear rise; omega
  have h1 : v1=10 := by clear rise; omega
  have h4 : v4=0 := by clear rise; omega
  have h3 : v3=0 := by clear rise; omega
  have bad := rise (by omega) (by omega) (by omega)
  omega

/-- Both final-port variants force the same hidden triple 11,2,2. -/
private theorem reject_rise_eleven (a0 a1 l0 h0 a5 : Nat)
    (h5lo : 12≤a5) (h5hi : a5≤13) :
    ¬ Supported a0 a1 11 4 8 a5 l0 1 0 0 0 h0 0 1 0 0 := by
  intro hs
  unfold Supported at hs
  rcases hs with
    ⟨v0,hv0,k0,hk0,v1,hv1,k1,hk1,v2,hv2,k2,hk2,
      v3,hv3,k3,hk3,v4,hv4,k4,hk4,
      hl0,hl1,hl2,hl3,hl4,he0,he2,he4,
      hlo0,hhi0,ho1,hlo2,hhi2,ho3,rise,fall⟩
  clear hl0 he0 hlo0 hhi0 fall
  clear hv0 hk0 v0 k0
  have h2 : v2=2 := by clear rise; omega
  have h1 : v1=11 := by clear rise; omega
  have h4lo : 4≤v4 := by clear rise; omega
  have h4hi : v4≤5 := by clear rise; omega
  have h3 : v3=2 := by clear rise; omega
  have bad := rise (by omega) (by omega) (by omega)
  omega

/-- Saved null-witness tuple 0; the sixteen arguments are copied from the pinned result. -/
theorem ports0_unsupported :
    ¬ Supported 6 12 4 7 16 12 1 0 1 1 0 0 1 0 0 1 := by
  exact reject_fall_five 6 12 1 0

/-- Saved null-witness tuple 1; the sixteen arguments are copied from the pinned result. -/
theorem ports1_unsupported :
    ¬ Supported 15 12 4 7 16 12 1 0 1 1 0 1 1 0 0 1 := by
  exact reject_fall_five 15 12 1 1

/-- Saved null-witness tuple 2; the sixteen arguments are copied from the pinned result. -/
theorem ports2_unsupported :
    ¬ Supported 4 9 9 0 2 2 1 0 1 1 0 0 1 0 0 0 := by
  exact reject_fall_four 4 9 1 0

/-- Saved null-witness tuple 3; the sixteen arguments are copied from the pinned result. -/
theorem ports3_unsupported :
    ¬ Supported 13 9 9 0 2 2 1 0 1 1 0 1 1 0 0 0 := by
  exact reject_fall_four 13 9 1 1

/-- Saved null-witness tuple 4; the sixteen arguments are copied from the pinned result. -/
theorem ports4_unsupported :
    ¬ Supported 15 5 11 2 4 4 0 1 0 0 0 1 0 1 0 0 := by
  exact reject_rise_ten 15 5 0 1

/-- Saved null-witness tuple 5; the sixteen arguments are copied from the pinned result. -/
theorem ports5_unsupported :
    ¬ Supported 15 5 11 4 8 12 0 1 0 0 0 1 0 1 0 0 := by
  exact reject_rise_eleven 15 5 0 1 12 (by omega) (by omega)

/-- Saved null-witness tuple 6; the sixteen arguments are copied from the pinned result. -/
theorem ports6_unsupported :
    ¬ Supported 15 5 11 4 8 13 0 1 0 0 0 1 0 1 0 0 := by
  exact reject_rise_eleven 15 5 0 1 13 (by omega) (by omega)

#print axioms ports0_unsupported
#print axioms ports1_unsupported
#print axioms ports2_unsupported
#print axioms ports3_unsupported
#print axioms ports4_unsupported
#print axioms ports5_unsupported
#print axioms ports6_unsupported
end UniformSixRelaxationProbe.SixRejectedPorts
