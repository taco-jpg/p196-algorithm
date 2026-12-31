import P196.W20ScalarT240.Terminal2ElevenNineLowEightFifteenReturnAlgebra

namespace W20ScalarT240.Terminal2ElevenNineLowEightFifteenHighClosed
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

def eighth7 (r a : Nat) : Nat :=
  (r+1)%10+(9+(r+a)/10)%10

def eighth8 (s b : Nat) : Nat := s%10+(s+b)%10

def seventh9 (t d : Nat) : Nat := t%10+(3+d)%10

theorem image6_eighth (r a : Nat) :
    (step 6 [15,0,13,10,17,10,9,r] a).getD 7 0=eighth7 r a := by
  rfl

theorem image7_eighth (s b : Nat) :
    (step 7 [10,6,4,5,9,9,1,s] b).getD 7 0=eighth8 s b := by
  rfl

theorem image8_seventh (t c : Nat) :
    (step 8 [1,13,8,10,18,18,3,t] c).getD 6 0=
      seventh9 t ((t+c)/10) := by
  rfl

theorem ninth_sixth (d : Nat) (db : d≤1) :
    Terminal5TenSixEightSeventh.sixth9 3 d=12 := by
  have quotient : (3+d)/10=0 := by omega
  unfold Terminal5TenSixEightSeventh.sixth9
  rw [quotient]
  rfl

theorem shifted_selected (r a b : Nat)
    (rb : r≤18) (ab : a≤1) (bb : b≤1)
    (source : (r+a)/10=1)
    (target : (eighth7 r a+b)/10=1) :
    r=18 ∧ eighth7 r a=9 ∧ b=1 := by
  have image : eighth7 r a=(r+1)%10 := by
    unfold eighth7
    rw [source]
    rfl
  have small : eighth7 r a≤9 := by
    rw [image]
    have bound := Nat.mod_lt (r+1) (by decide : 0<10)
    omega
  have nine : eighth7 r a=9 := by omega
  have bone : b=1 := by omega
  have residue : (r+1)%10=9 := image.symm.trans nine
  have reighteen : r=18 := by omega
  exact ⟨reighteen,nine,bone⟩

theorem column_selected (r s t v a b c d e i : Nat)
    (rb : r≤18) (ab : a≤1) (bb : b≤1) (cb : c≤1)
    (db : d≤1) (eb : e≤1)
    (source : (r+a)/10=1)
    (middle : (s+b)/10=1)
    (same8 : d=(t+c)/10)
    (same9 : i=(v+e)/10)
    (image6 : s=eighth7 r a)
    (image7 : t=eighth8 s b)
    (image8 : v=seventh9 t d) :
    r=18 ∧ s=9 ∧ b=1 ∧ t=9 ∧ d=c ∧ v=12+d ∧ i=1 := by
  have target : (eighth7 r a+b)/10=1 := by
    rw [←image6]
    exact middle
  obtain ⟨reighteen,snine,bone⟩ := shifted_selected r a b rb ab bb source target
  have svalue : s=9 := image6.trans snine
  have tvalue : t=9 := by
    rw [svalue,bone] at image7
    exact image7
  have quotient : (9+c)/10=c := by omega
  have dc : d=c := by
    rw [tvalue,quotient] at same8
    exact same8
  have small : 3+d<10 := by omega
  have vvalue : v=12+d := by
    unfold seventh9 at image8
    rw [tvalue,Nat.mod_eq_of_lt small] at image8
    change v=9+(3+d) at image8
    omega
  have ione : i=1 := by
    rw [vvalue] at same9
    omega
  exact ⟨reighteen,svalue,bone,tvalue,dc,vvalue,ione⟩

/-- The complete prior return relation remains a premise. This refinement
only removes its two branches with b=c=1 and i=0. All omitted bits stay free. -/
def RefinedReturnPort (b c i k m K V A z u : Nat) : Prop :=
  (b=0 ∧ c=1 ∧ i=0 ∧ k=0 ∧ z=10 ∧ u=1 ∧ K=0 ∧ V=4 ∧ A=0) ∨
  (b=0 ∧ c=1 ∧ i=1 ∧ k=0 ∧ z=11 ∧ u=3 ∧ K=0 ∧ V=6) ∨
  (b=0 ∧ c=1 ∧ i=1 ∧ k=1 ∧ z=11 ∧ u=4 ∧ K=0 ∧ V=7 ∧ A=1) ∨
  (b=1 ∧ c=0 ∧ i=0 ∧ k=0 ∧ z=12 ∧ u=5 ∧ K=0 ∧ V=8 ∧ A=1) ∨
  (b=1 ∧ c=1 ∧ i=1 ∧ k=1 ∧ z=15 ∧ u=12 ∧ K=0 ∧ V=6)

theorem return_refined (b c i k m K V A z u : Nat)
    (old : Terminal2ElevenNineLowEightFifteenReturn.ReturnPort b c i k m K V A z u)
    (middle : b=1 → c=1 → i=1) :
    RefinedReturnPort b c i k m K V A z u := by
  have forbidden : ¬ (b=1 ∧ c=1 ∧ i=0) := by
    intro bad
    have one := middle bad.1 bad.2.1
    omega
  unfold Terminal2ElevenNineLowEightFifteenReturn.ReturnPort at old
  unfold RefinedReturnPort
  rcases old with p0 | p1 | p2 | p3 | bad0 | bad1 | p4
  · exact Or.inl p0
  · exact Or.inr (Or.inl p1)
  · exact Or.inr (Or.inr (Or.inl p2))
  · exact Or.inr (Or.inr (Or.inr (Or.inl p3)))
  · exact False.elim (forbidden ⟨bad0.1,bad0.2.1,bad0.2.2.1⟩)
  · exact False.elim (forbidden ⟨bad1.1,bad1.2.1,bad1.2.2.1⟩)
  · exact Or.inr (Or.inr (Or.inr (Or.inr p4)))

theorem refined_values (b c i k m K V A z u : Nat)
    (ports : RefinedReturnPort b c i k m K V A z u) :
    K=0 ∧ (V=4 ∨ V=6 ∨ V=7 ∨ V=8) := by
  unfold RefinedReturnPort at ports
  rcases ports with p0 | p1 | p2 | p3 | p4
  · rcases p0 with ⟨_,_,_,_,_,_,hK,hV,_⟩
    exact ⟨hK,Or.inl hV⟩
  · rcases p1 with ⟨_,_,_,_,_,_,hK,hV⟩
    exact ⟨hK,Or.inr (Or.inl hV)⟩
  · rcases p2 with ⟨_,_,_,_,_,_,hK,hV,_⟩
    exact ⟨hK,Or.inr (Or.inr (Or.inl hV))⟩
  · rcases p3 with ⟨_,_,_,_,_,_,hK,hV,_⟩
    exact ⟨hK,Or.inr (Or.inr (Or.inr hV))⟩
  · rcases p4 with ⟨_,_,_,_,_,_,hK,hV⟩
    exact ⟨hK,Or.inr (Or.inl hV)⟩

theorem refined_both_one (b c i k m K V A z u : Nat)
    (ports : RefinedReturnPort b c i k m K V A z u)
    (bone : b=1) (cone : c=1) :
    i=1 ∧ k=1 ∧ z=15 ∧ u=12 ∧ K=0 ∧ V=6 := by
  unfold RefinedReturnPort at ports
  rcases ports with p0 | p1 | p2 | p3 | p4
  · have bad : (0:Nat)=1 := p0.1.symm.trans bone
    cases bad
  · have bad : (0:Nat)=1 := p1.1.symm.trans bone
    cases bad
  · have bad : (0:Nat)=1 := p2.1.symm.trans bone
    cases bad
  · have bad : (0:Nat)=1 := p3.2.1.symm.trans cone
    cases bad
  · rcases p4 with ⟨_,_,hi,hk,hz,hu,hK,hV⟩
    exact ⟨hi,hk,hz,hu,hK,hV⟩

#print axioms image6_eighth
#print axioms image7_eighth
#print axioms image8_seventh
#print axioms ninth_sixth
#print axioms shifted_selected
#print axioms column_selected
#print axioms return_refined
#print axioms refined_values
#print axioms refined_both_one
end W20ScalarT240.Terminal2ElevenNineLowEightFifteenHighClosed
