import P196.Boundaries.UniformCaps.NeutralNineCap.Arithmetic

namespace NeutralNineCap
set_option Elab.async false
set_option maxHeartbeats 1000000

private theorem flip_table : ∀ (x : Fin 19) (c b k : Fin 2),
    c.val+(x.val+b.val)/10=1 → x.val≠9 →
      ((x.val+c.val)%10+9*c.val+k.val)/10=c.val := by decide

/-- A nonneutral head changes sides of9 under the shifted, nonmoving
neutral-collar map. Its next high carry is independent of the inward bit. -/
theorem nonnine_head_flip (x c b k : Nat)
    (hx : x≤18) (hc : c≤1) (hb : b≤1) (hk : k≤1)
    (hopp : c+(x+b)/10=1) (hn : x≠9) :
    ((x+c)%10+9*c+k)/10=c := by
  exact flip_table ⟨x,by omega⟩ ⟨c,by omega⟩ ⟨b,by omega⟩ ⟨k,by omega⟩ hopp hn

#print axioms nonnine_head_flip
end NeutralNineCap
