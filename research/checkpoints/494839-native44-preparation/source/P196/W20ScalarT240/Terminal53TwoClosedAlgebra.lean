import P196.W20ScalarT240.Terminal53IncomingBoundsAlgebra
import P196.W20ScalarT240.Terminal53TwoFifteenRefinedAlgebra

namespace W20ScalarT240.Terminal53TwoClosed
open Terminal53IncomingBounds
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

/-- The old second53 inverse is reused. Third53two leaves only these
source52 fourth/carry ports; the depth4 and depth5 inlets remain separate. -/
theorem two_source (s t u v d : Nat)
    (source : Source52 s t) (hu : u≤18) (hv : v≤18) (hd : d≤1)
    (second : second53 s t (cut3 u v d)=10)
    (third : third53 s t u (cut3 u v d)=2) :
    (u=0 ∧ (low3 s t=0 ∨ low3 s t=1)) ∨
      (u=9 ∧ low3 s t=1 ∧ (v+d)/10=1) := by
  have Cbound : (v+d)/10≤1 := by omega
  have Bbound : cut3 u v d≤1 := by
    unfold cut3
    omega
  have Bcases : cut3 u v d=0 ∨ cut3 u v d=1 := by omega
  rcases second_ten s t (cut3 u v d) source Bbound second with
    ⟨rfl,Lzero⟩ | ⟨rfl,Lone⟩
  · rcases Bcases with Bzero | Bone
    · have image : u%10+2=2 := by
        simpa only [third53,Lzero,Bzero] using third
      have quotient : (u+(v+d)/10)/10=0 := Bzero
      have zero : u=0 := by omega
      exact Or.inl ⟨zero,Or.inl Lzero⟩
    · have image : u%10+3=2 := by
        simpa only [third53,Lzero,Bone] using third
      omega
  · rcases Bcases with Bzero | Bone
    · have image : (u+1)%10+1=2 := by
        simpa only [third53,Lone,Bzero] using third
      have quotient : (u+(v+d)/10)/10=0 := Bzero
      have zero : u=0 := by omega
      exact Or.inl ⟨zero,Or.inr Lone⟩
    · have image : (u+1)%10+2=2 := by
        simpa only [third53,Lone,Bone] using third
      have quotient : (u+(v+d)/10)/10=1 := Bone
      have nine : u=9 := by omega
      have Cone : (v+d)/10=1 := by omega
      exact Or.inr ⟨nine,Lone,Cone⟩

theorem fourth_upper (s t u v d : Nat)
    (source : Source52 s t) (hu : u≤18) (hv : v≤18) (hd : d≤1)
    (second : second53 s t (cut3 u v d)=10)
    (third : third53 s t u (cut3 u v d)=2) :
    fourth53 s t u v ((v+d)/10)≤10 := by
  have Cbound : (v+d)/10≤1 := by omega
  have Cmod : ((v+d)/10)%10=(v+d)/10 :=
    Nat.mod_eq_of_lt (by omega)
  rcases two_source s t u v d source hu hv hd second third with
    ⟨rfl,low⟩ | ⟨rfl,Lone,Cone⟩
  · rcases low with Lzero | Lone
    · rw [fourth53,Lzero]
      simp only [Nat.zero_add]
      change v%10+((v+d)/10)%10≤10
      rw [Cmod]
      omega
    · rw [fourth53,Lone]
      simp only [Nat.zero_add]
      change v%10+((v+d)/10)%10≤10
      rw [Cmod]
      omega
  · rw [fourth53,Lone,Cone]
    change (v+1)%10≤10
    omega

/-- This uses the newly retained eight-case profile, not a new source
classifier. The incoming upper bound leaves its first alternative only. -/
theorem selected_small (x a b c d w z : Nat)
    (prior : Terminal53TwoFifteenRefined.Selection x a b c d w z)
    (upper : x≤10) :
    x=9 ∧ a=1 ∧ b=0 ∧ c=0 ∧ w=10 ∧ z=7 := by
  rcases prior with h | h | h | h | h | h | h | h
  all_goals omega

#print axioms two_source
#print axioms fourth_upper
#print axioms selected_small
end W20ScalarT240.Terminal53TwoClosed
