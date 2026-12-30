import Lean
import P196.W20ScalarT240.Terminal56SixTwelveSixthAlgebra

namespace W20ScalarT240.Terminal53FiveSixSevenIncoming
open Terminal53IncomingBounds
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

/-- Resolve the existing private proof by its exact canonical kernel name. -/
elab "p196FiveSixSevenCoordinates" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal56SixTwelveSixthAlgebra
    `W20ScalarT240.Terminal56SixTwelveSixth.five_coordinates)

private theorem take_value (q p : List Nat) (n i : Nat) (hi : i<n)
    (hp : q.take n=p) : q.getD i 0=p.getD i 0 := by
  have value : (q.take n).getD i 0=p.getD i 0 :=
    congrArg (fun s : List Nat => s.getD i 0) hp
  simpa only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte] using value

/-- New odd target7, using the same genuine two inlet carries. -/
theorem reflected_seven (v w L e : Nat)
    (hv : v=3 ∨ v=12) (hw : w≤18) (hL : L≤1) (he : e≤1)
    (image : (w+(v+L)/10)%10+(v+(w+e)/10)%10=7) :
    w=4 ∨ w=13 := by
  have hq : (w+e)/10≤1 := by omega
  have qcases : (w+e)/10=0 ∨ (w+e)/10=1 := by omega
  have rr : w%10+10*(w/10)=w := Nat.mod_add_div w 10
  have rr1 : (w+1)%10+10*((w+1)/10)=w+1 := Nat.mod_add_div (w+1) 10
  have rq : w/10≤1 := by omega
  have rq1 : (w+1)/10≤1 := by omega
  rcases hv with rfl | rfl
  · have low : (3+L)/10=0 := by omega
    have high : (3+(w+e)/10)%10=3+(w+e)/10 := by omega
    rw [low,Nat.add_zero,high] at image
    rcases qcases with qzero | qone
    · have upper : w+e≤9 := by omega
      rw [qzero] at image
      exact Or.inl (by omega)
    · have lower : 10≤w+e := by omega
      rw [qone] at image
      exact Or.inr (by omega)
  · have low : (12+L)/10=1 := by omega
    have high : (12+(w+e)/10)%10=2+(w+e)/10 := by omega
    rw [low,high] at image
    rcases qcases with qzero | qone
    · have upper : w+e≤9 := by omega
      rw [qzero] at image
      exact Or.inl (by omega)
    · have lower : 10≤w+e := by omega
      rw [qone] at image
      exact Or.inr (by omega)

/-- The accepted private four-coordinate inverse is referenced directly by
its canonical Lean4.19 internal name; its proof is not reconstructed. -/
theorem incoming_sixth_ports (s t u v w z f : Nat)
    (hsrc : Source52 s t) (hu : u≤18) (hv : v≤18)
    (hw : w≤18) (hz : z≤18) (hf : f≤1)
    (hp : (row53wide s t u v w z f).take 5=[12,10,5,6,7]) :
    (w=4 ∨ w=13) ∧ 3≤(row53wide s t u v w z f).getD 5 0 := by
  have hp4 : (row53wide s t u v w z f).take 4=[12,10,5,6] := by
    simpa only [List.take_take] using congrArg (List.take 4) hp
  obtain ⟨selectedU,selectedV⟩ :=
    p196FiveSixSevenCoordinates
      s t u v w z f hsrc hu hv hw hz hf hp4
  have hL : low3 s t≤1 := by
    rcases hsrc with ⟨rfl,ht⟩ | ⟨rfl,ht⟩
    · rcases ht with rfl | rfl | rfl <;> decide
    · rcases ht with rfl | rfl | rfl | rfl <;> decide
  have hL4 : (u+low3 s t)/10≤1 := by omega
  have hE : (z+f)/10≤1 := by omega
  have fifth := take_value _ [12,10,5,6,7] 5 4 (by decide) hp
  change (row53wide s t u v w z f).getD 4 0=7 at fifth
  rw [wide_fifth] at fifth
  have image :
      (w+(v+(u+low3 s t)/10)/10)%10+
        (v+(w+(z+f)/10)/10)%10=7 := by
    simpa only [cut5wide] using fifth
  have selectedW := reflected_seven v w ((u+low3 s t)/10) ((z+f)/10)
    selectedV hw hL4 hE image
  have hV10 : v/10≤1 := by omega
  have low5 : (v+(u+low3 s t)/10)/10=v/10 := by
    rcases selectedV with rfl | rfl <;> omega
  have low6 : (w+v/10)/10=w/10 := by
    rcases selectedW with rfl | rfl <;> omega
  have value : (row53wide s t u v w z f).getD 5 0=
      (z+w/10)%10+(w+(z+f)/10)%10 := by
    rw [wide_sixth,low5,low6]
  refine ⟨selectedW,?_⟩
  rw [value]
  rcases selectedW with rfl | rfl
  · have high : (4+(z+f)/10)%10=4+(z+f)/10 := by omega
    change 3≤z%10+(4+(z+f)/10)%10
    rw [high]
    omega
  · have high : (13+(z+f)/10)%10=3+(z+f)/10 := by omega
    change 3≤(z+1)%10+(13+(z+f)/10)%10
    rw [high]
    omega

#print axioms reflected_seven
#print axioms incoming_sixth_ports
end W20ScalarT240.Terminal53FiveSixSevenIncoming
