import Lean.Elab.Tactic.Omega

namespace N228ClosingPrefix856FourEdges.Finite
set_option Elab.async false
set_option maxHeartbeats 4000000

private theorem odd_head_ten : ∀ a : Fin 19, ∀ g : Fin 2,
    (a.val+g.val)/10=1 →
    (a.val+1)%10+(a.val+g.val)%10=10 → a.val=14 := by
  decide +kernel

private theorem odd_tail_129 : ∀ b c : Fin 19, ∀ k : Fin 2,
    (14+1)%10+(14+(b.val+(c.val+k.val)/10)/10)%10=10 →
    (b.val+(14+1)/10)%10+(b.val+(c.val+k.val)/10)%10=12 →
    (c.val+(b.val+(14+1)/10)/10)%10+(c.val+k.val)%10=9 →
    b.val=15 ∧ c.val=14 := by
  decide +kernel

theorem inverse73_ten129 (a b c k : Nat)
    (ha : a≤18) (hb : b≤18) (hc : c≤18) (hk : k≤1)
    (hg : (a+(b+(c+k)/10)/10)/10=1)
    (h0 : (a+1)%10+(a+(b+(c+k)/10)/10)%10=10)
    (h1 : (b+(a+1)/10)%10+(b+(c+k)/10)%10=12)
    (h2 : (c+(b+(a+1)/10)/10)%10+(c+k)%10=9) :
    a=14 ∧ b=15 ∧ c=14 := by
  have he : (c+k)/10≤1 := by omega
  have hf : (b+(c+k)/10)/10≤1 := by omega
  have ha14 := odd_head_ten ⟨a,by omega⟩
    ⟨(b+(c+k)/10)/10,by omega⟩ hg h0
  change a=14 at ha14
  subst a
  exact ⟨rfl,odd_tail_129 ⟨b,by omega⟩ ⟨c,by omega⟩
    ⟨k,by omega⟩ h0 h1 h2⟩

private theorem even_head_fourteen : ∀ a : Fin 19, ∀ g : Fin 2,
    (a.val+1)%10+(8+(a.val+g.val)/10)=14 →
    a.val=5 ∨ a.val=14 := by
  decide +kernel

private theorem even_tail_1514 : ∀ s : Fin 2, ∀ b c : Fin 19, ∀ k : Fin 2,
    let a := if s.val=0 then 5 else 14
    (b.val+(a+1)/10)%10+(a+(b.val+(c.val+k.val)/10)/10)%10=15 →
    (c.val+(b.val+(a+1)/10)/10)%10+(b.val+(c.val+k.val)/10)%10=14 →
    False := by
  decide +kernel

theorem impossible72_141514 (a b c k : Nat)
    (ha : a≤18) (hb : b≤18) (hc : c≤18) (hk : k≤1)
    (h0 : (a+1)%10+(8+(a+(b+(c+k)/10)/10)/10)=14)
    (h1 : (b+(a+1)/10)%10+(a+(b+(c+k)/10)/10)%10=15)
    (h2 : (c+(b+(a+1)/10)/10)%10+(b+(c+k)/10)%10=14) :
    False := by
  have he : (c+k)/10≤1 := by omega
  have hf : (b+(c+k)/10)/10≤1 := by omega
  have ah := even_head_fourteen ⟨a,by omega⟩
    ⟨(b+(c+k)/10)/10,by omega⟩ h0
  rcases ah with ha5 | ha14
  · change a=5 at ha5
    subst a
    exact even_tail_1514 ⟨0,by decide⟩ ⟨b,by omega⟩
      ⟨c,by omega⟩ ⟨k,by omega⟩ h1 h2
  · change a=14 at ha14
    subst a
    exact even_tail_1514 ⟨1,by decide⟩ ⟨b,by omega⟩
      ⟨c,by omega⟩ ⟨k,by omega⟩ h1 h2

#print axioms inverse73_ten129
#print axioms impossible72_141514
end N228ClosingPrefix856FourEdges.Finite
