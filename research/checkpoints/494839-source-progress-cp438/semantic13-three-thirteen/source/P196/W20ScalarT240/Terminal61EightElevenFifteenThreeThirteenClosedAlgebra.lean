import P196.W20ScalarT240.Terminal61EightElevenFifteenThreeEighteenClosedAlgebra

namespace W20ScalarT240.Terminal61EightElevenFifteenThreeThirteenClosed
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem row62_ten :
    Terminal61EightElevenFifteen.row62 10 ⟨0,by decide⟩=[15,17,3,12,1] := by
  decide +kernel
private theorem row62_fourteen :
    Terminal61EightElevenFifteen.row62 14 ⟨1,by decide⟩=[15,17,3,12,10] := by
  decide +kernel

theorem source62_port (x : Nat) (a b c d e : Fin 2)
    (h : Terminal61EightElevenFifteen.Result x a b c d e)
    (q : Terminal61EightElevenFifteen.row65 x a b c d=[5,13,7,3]) :
    Terminal61EightElevenFifteen.row62 x a=[15,17,3,12,1] ∨
    Terminal61EightElevenFifteen.row62 x a=[15,17,3,12,10] := by
  have sourceCases : (x=10 ∧ a.val=0) ∨ (x=14 ∧ a.val=1) := by
    unfold Terminal61EightElevenFifteen.Result at h
    rcases h with h | h | h | h | h | h
    · rcases h with ⟨_,_,_,_,p | p⟩
      · simp_all
      · simp_all
    · simp_all
    · simp_all
    · exact h.1
    · rcases h with ⟨_,p | p⟩ <;> simp_all
    · simp_all
  rcases sourceCases with ⟨rfl,ha⟩ | ⟨rfl,ha⟩
  · have af : a=(⟨0,by decide⟩ : Fin 2) := Fin.ext ha
    subst a
    exact Or.inl row62_ten
  · have af : a=(⟨1,by decide⟩ : Fin 2) := Fin.ext ha
    subst a
    exact Or.inr row62_fourteen

theorem source63_preimage (t k : Nat) (ht : t≤18) (hk : k≤1)
    (cut : (t+k)/10=1)
    (image : ((step 63 [7,14,11,6,4,t] k).take 6).getD 5 0=3) :
    t=11 ∧ k=1 := by
  change t%10+(t+k)%10=3 at image
  by_cases small : t<10
  · rw [Nat.mod_eq_of_lt small] at image
    omega
  · have quotient : t/10=1 := by omega
    omega

theorem shifted62_one_preimage (u k : Nat) (hu : u≤18) (hk : k≤1)
    (image : ((step 62 [15,17,3,12,1,u] k).take 6).getD 5 0=11) :
    u=9 ∧ k=1 := by
  change u%10+(1+(u+k)/10)%10=11 at image
  have quotient : (u+k)/10≤1 := by omega
  have small : 1+(u+k)/10<10 := by omega
  rw [Nat.mod_eq_of_lt small] at image
  omega

theorem shifted62_ten_upper (u k : Nat) (hu : u≤18) (hk : k≤1) :
    ((step 62 [15,17,3,12,10,u] k).take 6).getD 5 0≤10 := by
  change (u+1)%10+(10+(u+k)/10)%10≤10
  have quotient : (u+k)/10≤1 := by omega
  have remainder : (10+(u+k)/10)%10=(u+k)/10 := by omega
  rw [remainder]
  omega

theorem low62_six (l : Nat) (hl : l≤1) :
    (norm [15,17,3,12,1,9] l).2=0 := by
  have casesL : l=0 ∨ l=1 := by omega
  rcases casesL with rfl | rfl <;> rfl

#print axioms source62_port
#print axioms source63_preimage
#print axioms shifted62_one_preimage
#print axioms shifted62_ten_upper
#print axioms low62_six
end W20ScalarT240.Terminal61EightElevenFifteenThreeThirteenClosed
