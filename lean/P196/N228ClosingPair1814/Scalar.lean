import Lean.Elab.Tactic.Omega
namespace N228ClosingPair1814
set_option Elab.async false
set_option maxHeartbeats 8000000
private theorem head74 : ∀ a : Fin 19, ∀ g : Fin 2,
  a.val%10+(5+(a.val+g.val)/10)=6 → a.val=1 ∨ a.val=10 := by decide +kernel
private def Inv74 (a b c k : Nat) : Prop :=
  a%10+(5+(a+(b+(c+k)/10)/10)/10)=6 →
  (b+a/10)%10+(a+(b+(c+k)/10)/10)%10=9 →
  (c+(b+a/10)/10)%10+(b+(c+k)/10)%10=7 →
  (a=1 ∨ a=10) ∧ b=17 ∧ c=9
private theorem finite74 : ∀ a : Fin 2, ∀ b c : Fin 19, ∀ k : Fin 2,
  Inv74 (if a.val=0 then 1 else 10) b.val c.val k.val := by unfold Inv74; decide +kernel
private theorem head73 : ∀ a : Fin 19, ∀ g : Fin 2,
  (a.val+g.val)/10=1 → ((a.val+1)%10+(a.val+g.val)%10=1 ∨
  (a.val+1)%10+(a.val+g.val)%10=10) → a.val=10 ∨ a.val=14 := by decide +kernel
private def Inv73 (a b c k : Nat) : Prop :=
  (a+(b+(c+k)/10)/10)/10=1 →
  ((a+1)%10+(a+(b+(c+k)/10)/10)%10=1 ∨ (a+1)%10+(a+(b+(c+k)/10)/10)%10=10) →
  (b+(a+1)/10)%10+(b+(c+k)/10)%10=17 →
  (c+(b+(a+1)/10)/10)%10+(c+k)%10=9 →
  (a=10 ∧ b=8 ∧ c=4) ∨ (a=14 ∧ b=18 ∧ (c=4 ∨ c=9))
private theorem finite73 : ∀ a : Fin 2, ∀ b c : Fin 19, ∀ k : Fin 2,
  Inv73 (if a.val=0 then 10 else 14) b.val c.val k.val := by unfold Inv73; decide +kernel
private theorem head72ten : ∀ a : Fin 19, ∀ g : Fin 2,
  (a.val+1)%10+(8+(a.val+g.val)/10)=10 → a.val=1 ∨ a.val=10 := by decide +kernel
private theorem head72fourteen : ∀ a : Fin 19, ∀ g : Fin 2,
  (a.val+1)%10+(8+(a.val+g.val)/10)=14 → a.val=5 ∨ a.val=14 := by decide +kernel
private def Imp72 (a b c k : Nat) : Prop :=
  (a+1)%10+(8+(a+(b+(c+k)/10)/10)/10)=10 →
  (b+(a+1)/10)%10+(a+(b+(c+k)/10)/10)%10=8 →
  (c+(b+(a+1)/10)/10)%10+(b+(c+k)/10)%10=4 → False
private theorem finite72ten : ∀ a : Fin 2, ∀ b c : Fin 19, ∀ k : Fin 2,
  Imp72 (if a.val=0 then 1 else 10) b.val c.val k.val := by unfold Imp72; decide +kernel
private theorem finite72fourteen : ∀ a : Fin 2, ∀ b : Fin 19, ∀ e : Fin 2,
  let x := if a.val=0 then 5 else 14
  (b.val+(x+1)/10)%10+(x+(b.val+e.val)/10)%10≠18 := by decide +kernel

theorem inverse74 (a b c k : Nat)
    (ha : a ≤ 18) (hb : b ≤ 18) (hc : c ≤ 18) (hk : k ≤ 1)
    (h0 : a%10 + (5 + (a+(b+(c+k)/10)/10)/10) = 6)
    (h1 : (b+a/10)%10 + (a+(b+(c+k)/10)/10)%10 = 9)
    (h2 : (c+(b+a/10)/10)%10 + (b+(c+k)/10)%10 = 7) :
    (a=1 ∨ a=10) ∧ b=17 ∧ c=9 := by
  have he : (c+k)/10≤1 := by omega
  have hf : (b+(c+k)/10)/10≤1 := by omega
  have ah := head74 ⟨a,by omega⟩ ⟨(b+(c+k)/10)/10,by omega⟩ h0
  rcases ah with rfl|rfl
  · exact finite74 ⟨0,by decide⟩ ⟨b,by omega⟩ ⟨c,by omega⟩ ⟨k,by omega⟩ h0 h1 h2
  · exact finite74 ⟨1,by decide⟩ ⟨b,by omega⟩ ⟨c,by omega⟩ ⟨k,by omega⟩ h0 h1 h2

theorem inverse73 (a b c k : Nat)
    (ha : a ≤ 18) (hb : b ≤ 18) (hc : c ≤ 18) (hk : k ≤ 1)
    (hg : (a+(b+(c+k)/10)/10)/10 = 1)
    (h0 : (a+1)%10 + (a+(b+(c+k)/10)/10)%10 = 1 ∨
          (a+1)%10 + (a+(b+(c+k)/10)/10)%10 = 10)
    (h1 : (b+(a+1)/10)%10 + (b+(c+k)/10)%10 = 17)
    (h2 : (c+(b+(a+1)/10)/10)%10 + (c+k)%10 = 9) :
    (a=10 ∧ b=8 ∧ c=4) ∨ (a=14 ∧ b=18 ∧ (c=4 ∨ c=9)) := by
  have he : (c+k)/10≤1 := by omega
  have hf : (b+(c+k)/10)/10≤1 := by omega
  have ah := head73 ⟨a,by omega⟩ ⟨(b+(c+k)/10)/10,by omega⟩ hg h0
  rcases ah with rfl|rfl
  · exact finite73 ⟨0,by decide⟩ ⟨b,by omega⟩ ⟨c,by omega⟩ ⟨k,by omega⟩ hg h0 h1 h2
  · exact finite73 ⟨1,by decide⟩ ⟨b,by omega⟩ ⟨c,by omega⟩ ⟨k,by omega⟩ hg h0 h1 h2

theorem impossible72 (a b c k : Nat)
    (ha : a ≤ 18) (hb : b ≤ 18) (hc : c ≤ 18) (hk : k ≤ 1)
    (h :
      ((a+1)%10 + (8+(a+(b+(c+k)/10)/10)/10) = 10 ∧
       (b+(a+1)/10)%10 + (a+(b+(c+k)/10)/10)%10 = 8 ∧
       (c+(b+(a+1)/10)/10)%10 + (b+(c+k)/10)%10 = 4) ∨
      ((a+1)%10 + (8+(a+(b+(c+k)/10)/10)/10) = 14 ∧
       (b+(a+1)/10)%10 + (a+(b+(c+k)/10)/10)%10 = 18)) : False := by
  have he : (c+k)/10≤1 := by omega
  have hf : (b+(c+k)/10)/10≤1 := by omega
  rcases h with ⟨h0,h1,h2⟩|⟨h0,h1⟩
  · have ah := head72ten ⟨a,by omega⟩ ⟨(b+(c+k)/10)/10,by omega⟩ h0
    rcases ah with rfl|rfl
    · exact finite72ten ⟨0,by decide⟩ ⟨b,by omega⟩ ⟨c,by omega⟩ ⟨k,by omega⟩ h0 h1 h2
    · exact finite72ten ⟨1,by decide⟩ ⟨b,by omega⟩ ⟨c,by omega⟩ ⟨k,by omega⟩ h0 h1 h2
  · have ah := head72fourteen ⟨a,by omega⟩ ⟨(b+(c+k)/10)/10,by omega⟩ h0
    rcases ah with rfl|rfl
    · exact finite72fourteen ⟨0,by decide⟩ ⟨b,by omega⟩ ⟨(c+k)/10,by omega⟩ h1
    · exact finite72fourteen ⟨1,by decide⟩ ⟨b,by omega⟩ ⟨(c+k)/10,by omega⟩ h1

#print axioms inverse74
#print axioms inverse73
#print axioms impossible72
end N228ClosingPair1814
