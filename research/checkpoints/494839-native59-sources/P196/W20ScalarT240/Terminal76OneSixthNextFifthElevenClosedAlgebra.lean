import P196.W20ScalarT240.Terminal76OneSixthNextFifthAlgebra
import P196.W20ScalarT240.Terminal0SixOneFifthAlgebra

namespace W20ScalarT240.Terminal76OneSixthNextFifthElevenClosed
open Terminal76OneSixthNextFifth
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

theorem fifth77_eleven_inverse (n a : Nat) (hn : n≤18) (ha : a≤1)
    (image : fifth77 n a=11) : n=9 ∧ a=1 := by
  have qbound : (n+a)/10≤1 := by omega
  have rbound : n%10≤9 := by omega
  unfold fifth77 at image
  have remainder : n%10=9 := by omega
  have quotient : (n+a)/10=1 := by omega
  have source_quotient : n/10≤1 := by omega
  have source_split := Nat.mod_add_div n 10
  have n9 : n=9 := by omega
  have a1 : a=1 := by omega
  exact ⟨n9,a1⟩

theorem flow_eleven_ports (r s t : Nat) (b c d : Fin 2)
    (selected : Flow r s t 11 b.val c.val d.val) :
    r=11 ∧ b.val=1 := by
  have db : d.val≤1 := Nat.le_of_lt_succ d.isLt
  unfold Flow at selected
  omega

theorem low_prefix (l : Nat) (hl : l≤1) :
    (norm [1,2,0,4,1,9] l).2=0 := by
  have choices : l=0 ∨ l=1 := by omega
  rcases choices with rfl | rfl <;> rfl

theorem refined_fifth_values (z : Nat)
    (values : z∈[5,6,10,11]) (not_eleven : z≠11) :
    z∈[5,6,10] := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at values ⊢
  omega

theorem refined_phase2_values (z y p b : Nat)
    (port : Terminal0SixOneFifth.SourcePort z y p b)
    (values : z∈[5,6,10]) : p∈[4,5,13,14,15] := by
  unfold Terminal0SixOneFifth.SourcePort at port
  simp only [List.mem_cons,List.not_mem_nil,or_false] at values ⊢
  omega

#print axioms fifth77_eleven_inverse
#print axioms flow_eleven_ports
#print axioms low_prefix
#print axioms refined_fifth_values
#print axioms refined_phase2_values
end W20ScalarT240.Terminal76OneSixthNextFifthElevenClosed
