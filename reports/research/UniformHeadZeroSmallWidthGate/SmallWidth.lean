import P196.FixedTraceK4Cut.Thin

/-! The actual final frame rules out a zero/zero prefix at source widths
below four whenever the source head is the uniform value ten. This is a
new free-second statement; the prior fixed-pair Short theorem is unchanged.
Only already verified physical imports are needed for this standalone proof. -/
namespace N76UniformHeadZeroCut
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76LiteralBridge

set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

/-- No artificial missing coefficient is introduced. Both output cells
are extracted directly from the complete accepted final physical window. -/
theorem short_last_edge_positive_second (W Z : List Nat)
    (hW : W.length<4) (ha : W.headD 0=10) (hz : Z.headD 0=0)
    (h : Accept (rightFrame (tableFrame 75) 1 1 2)
      ([10,10]++W) ([2,2]++Z)) :
    0<Z.tail.headD 0 := by
  have hw := h.2.2.1
  change frameWindow (rightFrame (tableFrame 75) 1 1 2)
    ([10,10]++W)=(2::2::2::Z)++[] at hw
  simp only [List.append_nil] at hw
  have hf : tableFrame 75 =
      (⟨1,0,1,[2],[],[2],true,true,[3],[],[2],false,true,[13],[]⟩ : CapFrame) := rfl
  simp only [frameWindow,rightFrame,hf,List.length_nil,List.length_cons,
    List.replicate_zero,List.replicate_succ,ite_self] at hw
  cases W with
  | nil => simp at ha
  | cons a W =>
    simp only [List.headD_cons] at ha
    subst a
    cases W with
    | nil =>
      have hc := congrArg (fun L : List Nat => (L.drop 2).headD 0) hw
      change 1=2 at hc
      omega
    | cons b W =>
      cases W with
      | nil =>
        have hb : b≤18 := h.1 b (by simp)
        have hc := congrArg (fun L : List Nat => (L.drop 3).headD 0) hw
        change (b+1)%10+b%10=Z.headD 0 at hc
        rw [hz] at hc
        omega
      | cons c W =>
        have he : W=[] := List.eq_nil_of_length_eq_zero (by
          simp only [List.length_cons] at hW
          omega)
        subst W
        have hb : b≤18 := h.1 b (by simp)
        have hc : c≤18 := h.1 c (by simp)
        have hh := congrArg (fun L : List Nat => (L.drop 3).headD 0) hw
        have hs := congrArg (fun L : List Nat => (L.drop 4).headD 0) hw
        change (b+1)%10+(b+c/10)%10=Z.headD 0 at hh
        have htail : (List.drop 4 (2::2::2::Z)).headD 0=Z.tail.headD 0 := by
          cases Z <;> rfl
        have hs' := hs.trans htail
        change (c+(b+1)/10)%10+c%10=Z.tail.headD 0 at hs'
        rw [hz] at hh
        have hb9 : b=9 := by omega
        have hc10 : 10≤c := by omega
        subst b
        omega

#print axioms short_last_edge_positive_second
end N76UniformHeadZeroCut
