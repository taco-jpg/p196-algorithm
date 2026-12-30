import P196.W20ScalarT240.Terminal55SevenEighthAlgebra

namespace W20ScalarT240.Terminal55SevenEighthBoundary
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def PhysicalEight (base x t alpha beta delta epsilon zeta : Nat) : Prop :=
  (base=0 ∧ x=16 ∧ t=14 ∧ alpha=1 ∧ beta=1 ∧ delta=1 ∧ epsilon=1 ∧ zeta=1) ∨
  (base=80 ∧ x=10 ∧ t=2 ∧ alpha=1 ∧ beta=0 ∧ delta=1 ∧ epsilon=0 ∧ zeta=0) ∨
  (base=160 ∧ x=4 ∧ t=8 ∧ alpha=0 ∧ beta=0 ∧ delta=0 ∧ epsilon=0 ∧ zeta=1)

def NineSourceEight (base z u r a l gamma : Nat) : Prop :=
  (base=0 ∧ r=14 ∧ a=1 ∧ z≤8 ∧ u=2*(z+1) ∧ l=4+u/10 ∧ gamma=0) ∨
  (base=80 ∧ r=14 ∧ a=1 ∧ z≤8 ∧ u=2*(z+1) ∧ l=11+u/10 ∧ gamma=1) ∨
  (base=160 ∧ r=4 ∧ a=0 ∧ 9≤z ∧
    u=(z+1)%10+z%10 ∧ l=17+u/10 ∧ gamma=1)

private theorem high_source (z u r a x t : Nat)
    (hz : z≤18) (hr : r≤18)
    (choice : (x=16 ∧ t=14) ∨ (x=10 ∧ t=2))
    (hs : Terminal55SevenSeventh.seventh56 z r 1=9)
    (link : (r+1)/10=a) (hu : u=Terminal55SevenSixth.sixth56 z a)
    (ht : t=Terminal55SevenEighth.eighth56 z r x 1) :
    r=14 ∧ a=1 ∧ z≤8 ∧ u=2*(z+1) := by
  have selection := Terminal55SevenNine.source_nine z r 1 hz hr (by decide) hs
  have relation := selection.2
  have qz : (z+1)/10=0 := by omega
  have low_bound : Terminal55SevenNine.low55 z r≤1 := by
    unfold Terminal55SevenNine.low55
    rw [qz]
    omega
  have low_one : Terminal55SevenNine.low55 z r=1 := by
    rcases choice with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · change 14=(16+Terminal55SevenNine.low55 z r)%10+7 at ht
      omega
    · change 2=(10+Terminal55SevenNine.low55 z r)%10+1 at ht
      omega
  have r14 : r=14 := by
    unfold Terminal55SevenNine.low55 at low_one
    rw [qz] at low_one
    rcases selection.1 with h4 | h9 | h14 <;> omega
  have a1 : a=1 := by rw [r14] at link; omega
  have small : z+1<10 := by omega
  have uval : u=2*(z+1) := by
    unfold Terminal55SevenSixth.sixth56 at hu
    rw [a1,Nat.mod_eq_of_lt small] at hu
    omega
  exact ⟨r14,a1,by omega,uval⟩

private theorem low_source (z u r a : Nat) (hz : z≤18) (hr : r≤18)
    (hs : Terminal55SevenSeventh.seventh56 z r 0=9)
    (link : (r+0)/10=a) (hu : u=Terminal55SevenSixth.sixth56 z a)
    (ht : 8=Terminal55SevenEighth.eighth56 z r 4 0) :
    r=4 ∧ a=0 ∧ 9≤z ∧ u=(z+1)%10+z%10 := by
  have selection := Terminal55SevenNine.source_nine z r 0 hz hr (by decide) hs
  have qz : (z+1)/10=1 := by simpa only [Nat.add_zero] using selection.2
  have low_bound : Terminal55SevenNine.low55 z r≤1 := by
    unfold Terminal55SevenNine.low55
    rw [qz]
    omega
  have low_zero : Terminal55SevenNine.low55 z r=0 := by
    change 8=(4+Terminal55SevenNine.low55 z r)%10+4 at ht
    omega
  have r4 : r=4 := by
    unfold Terminal55SevenNine.low55 at low_zero
    rw [qz] at low_zero
    rcases selection.1 with h4 | h9 | h14 <;> omega
  have a0 : a=0 := by rw [r4] at link; omega
  have uval : u=(z+1)%10+z%10 := by
    simpa only [Terminal55SevenSixth.sixth56,a0,Nat.add_zero] using hu
  exact ⟨r4,a0,by omega,uval⟩

theorem nine_source_at_eight
    (base z u r a x t l alpha beta gamma delta epsilon zeta : Nat)
    (hz : z≤18) (hu18 : u≤18) (hr : r≤18)
    (hs : Terminal55SevenSeventh.seventh56 z r alpha=9)
    (link55 : (r+alpha)/10=a)
    (hu : u=Terminal55SevenSixth.sixth56 z a)
    (ht : t=Terminal55SevenEighth.eighth56 z r x delta)
    (hl : l=Terminal55SevenEighth.seventh57 u 9 t epsilon)
    (link57 : (l+zeta)/10=gamma)
    (physical : PhysicalEight base x t alpha beta delta epsilon zeta) :
    NineSourceEight base z u r a l gamma := by
  have qu : u/10≤1 := by omega
  have low : (9+u/10)/10=u/10 := by omega
  rcases physical with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · have source := high_source z u r a 16 14 hz hr (Or.inl ⟨rfl,rfl⟩)
      hs link55 hu ht
    have lval : l=4+u/10 := by
      unfold Terminal55SevenEighth.seventh57 at hl
      rw [low] at hl
      omega
    exact Or.inl ⟨rfl,source.1,source.2.1,source.2.2.1,source.2.2.2,lval,by omega⟩
  · have source := high_source z u r a 10 2 hz hr (Or.inr ⟨rfl,rfl⟩)
      hs link55 hu ht
    have lval : l=11+u/10 := by
      unfold Terminal55SevenEighth.seventh57 at hl
      rw [low] at hl
      omega
    exact Or.inr (Or.inl
      ⟨rfl,source.1,source.2.1,source.2.2.1,source.2.2.2,lval,by omega⟩)
  · have source := low_source z u r a hz hr hs link55 hu ht
    have lval : l=17+u/10 := by
      unfold Terminal55SevenEighth.seventh57 at hl
      rw [low] at hl
      omega
    exact Or.inr (Or.inr
      ⟨rfl,source.1,source.2.1,source.2.2.1,source.2.2.2,lval,by omega⟩)

theorem nine_source_parity (base z u r a l gamma : Nat) (hz : z≤18)
    (source : NineSourceEight base z u r a l gamma) :
    u%2=(if base=160 then 1 else 0) := by
  rcases source with ⟨rfl,_,_,_,hu,_,_⟩ | ⟨rfl,_,_,_,hu,_,_⟩ |
    ⟨rfl,_,_,hz9,hu,_,_⟩
  · simp only [↓reduceIte]
    omega
  · simp only [↓reduceIte]
    omega
  · simp only [↓reduceIte]
    by_cases hz_eq : z=9
    · rw [hz_eq] at hu
      omega
    · have hz10 : 10≤z := by omega
      have first : (z+1)%10=z-9 := by omega
      have second : z%10=z-10 := by omega
      rw [first,second] at hu
      omega

def last57 (h k l x f : Nat) : Nat :=
  (x+(l+(k+(h+1)/10)/10)/10)%10+(x+f)%10

theorem last57_literal (v h k l x f : Nat) (hv : v=3 ∨ v=7) :
    ((step 57 [8,9,5,10+v,h,k,l,x] f).take 8).getD 7 0=
      last57 h k l x f := by
  rcases hv with rfl | rfl <;> rfl

theorem physical57_nine_early_excluded (base z u r a l gamma h k : Nat)
    (hu : u≤18) (hh : h≤18) (hk : k≤18)
    (source : NineSourceEight base z u r a l gamma)
    (early : base=0 ∨ base=80)
    (tail : last57 h k l (scalar (base+57)) (scalarCarry (base+57))=
      scalar (base+58)) : False := by
  have fifth : (h+1)/10≤1 := by omega
  have sixth : (k+(h+1)/10)/10≤1 := by omega
  rcases source with ⟨rfl,_,_,_,_,hl,_⟩ | ⟨rfl,_,_,_,_,hl,_⟩ |
    ⟨rfl,_,_,_,_,_,_⟩
  · have lastlow : (l+(k+(h+1)/10)/10)/10=0 := by omega
    change (10+(l+(k+(h+1)/10)/10)/10)%10+1=2 at tail
    rw [lastlow] at tail
    omega
  · have lastlow : (l+(k+(h+1)/10)/10)/10=1 := by omega
    change (4+(l+(k+(h+1)/10)/10)/10)%10+4=8 at tail
    rw [lastlow] at tail
    omega
  · omega

#print axioms nine_source_at_eight
#print axioms nine_source_parity
#print axioms last57_literal
#print axioms physical57_nine_early_excluded
end W20ScalarT240.Terminal55SevenEighthBoundary
