import P196.Boundaries.Seam152.CarrySeparation.PhaseSevenCutJoin

/-! Actual left boundary restriction at the first moving cut. All carries
are actual complete-word exits, not independently selected parameters.
The alternate free-middle family starting [8,10] cannot reach phase11.
This is a necessary local interface for the periodic construction. -/
namespace N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation NeutralRunInverse NeutralEvenBarrier TerminalPrefixProduct
set_option Elab.async false
set_option maxHeartbeats 4000000

def f10 : Frame := ⟨0,1,0,[0],[6],[],true,true,[1],[7],[],true,true,[],[5]⟩

theorem accept10 (Q Z : List Nat) : Accept f10 Q Z ↔ bounded Q ∧
    window Q 0 1 [exitCarry Q 0] [6+exitCarry Q.reverse 1] []=Z++[5] := by
  by_cases b : bounded Q
  · have l := exit_bound Q 0 (by decide) b
    have h := exit_bound Q.reverse 1 (by decide) (by simpa [bounded] using b)
    have ll : exitCarry Q 0=0 ∨ exitCarry Q 0=1 := by omega
    have hh : exitCarry Q.reverse 1=0 ∨ exitCarry Q.reverse 1=1 := by omega
    rcases ll with l|l <;> rcases hh with h|h <;> simp [Accept,frameWindow,f10,b,l,h]
  · simp [Accept,b]

theorem even_head_exact (a : Nat) (A Z : List Nat) (l h L b k : Nat)
    (hw : window (a::A) l h [L] [b] [] = Z++[k]) :
    ∃ R, Z=((a+l)%10+b)::R := by
  have hl := congrArg List.length hw
  simp [window,digits_length] at hl
  cases Z with
  | nil => simp at hl
  | cons z R =>
    refine ⟨R,?_⟩
    rw [window_cons] at hw
    simp only [List.cons_append,List.cons.injEq] at hw
    rw [hw.1]

theorem odd_head_exact (a : Nat) (A Z : List Nat) (l h L R k : Nat)
    (hw : window (a::A) l h [L] [] [R] = Z++[k]) :
    ∃ T, Z=((a+l)%10+(a+exitCarry A.reverse h)%10)::T := by
  rw [odd_window,aligned_cons] at hw
  have hl := congrArg List.length hw
  simp [aligned,digits_length] at hl
  cases Z with
  | nil => simp at hl
  | cons z T =>
    refine ⟨T,?_⟩
    simp only [List.cons_append,List.cons.injEq] at hw
    rw [hw.1]

-- Scalar gate from the first retained column across the exact frames.
-- The callers below supply the actual complete-word exits.
theorem renewal_head_scalar (x g h8 g9 h10 : Nat)
    (bx : x≤18) (bg : g≤1) (bh8 : h8≤1) (bg9 : g9≤1) (bh10 : h10≤1)
    (e7 : (x+g)/10=1)
    (e8 : h8 = (x%10+(x+g)%10)/10 ∨
          h8 = (x%10+(x+g)%10+1)/10)
    (e9 : 9≤(x%10+(x+g)%10+1)%10+7+h8)
    (e9actual : ((x%10+(x+g)%10+1)%10+7+h8+g9)/10=1)
    (e10 : h10 = ((((x%10+(x+g)%10+1)%10+7+h8)+1)%10+
      (((x%10+(x+g)%10+1)%10+7+h8)+g9)%10)/10 ∨
      h10 = ((((x%10+(x+g)%10+1)%10+7+h8)+1)%10+
      (((x%10+(x+g)%10+1)%10+7+h8)+g9)%10+1)/10)
    (e11 : 9≤ (((((x%10+(x+g)%10+1)%10+7+h8)+1)%10+
      (((x%10+(x+g)%10+1)%10+7+h8)+g9)%10)%10)+6+h10) :
    (x=11 ∧ g=1) ∨ x=12 ∨ x=13 ∨ (x=14 ∧ g=0) ∨ 16≤x := by
  have hx : x=9 ∨ x=10 ∨ x=11 ∨ x=12 ∨ x=13 ∨ x=14 ∨ x=15 ∨ 16≤x := by omega
  rcases hx with h|h|h|h|h|h|h|h <;> omega

/-- Exact necessary left-head restriction for five consecutive literal
checks across the first moving cut. -/
theorem phase7_11_head_gate (x : Nat) (A Q8 Q9 Q10 Q11 Q12 : List Nat)
    (h7 : Accept f7 (8::x::A) Q8) (h8 : Accept f8 Q8 Q9)
    (h9 : Accept f1 Q9 Q10) (h10 : Accept f10 Q10 Q11)
    (h11 : Accept f1 Q11 Q12) :
    (x=11 ∧ exitCarry A.reverse 0=1) ∨ x=12 ∨ x=13 ∨
      (x=14 ∧ exitCarry A.reverse 0=0) ∨ 16≤x := by
  obtain ⟨B,he,b,g,l,z⟩ := (phase7_8_join_iff _ _).mp ⟨h7,⟨Q9,h8⟩⟩
  simp only [List.cons.injEq,true_and] at he
  subst B
  let y := x%10+(x+exitCarry A.reverse 0)%10
  rw [aligned_cons] at z
  simp only [Nat.add_zero,List.cons_append] at z
  change Q8=y::(NeutralRunInverse.aligned A (x/10) 0++[10]) at z
  subst Q8
  have h8' := (accept8 _ _).mp h8
  have bA : bounded A := fun v hv => b v (by simp [hv])
  have bx : x≤18 := b x (by simp)
  have bg := exit_bound A.reverse 0 (by decide) (by simpa [bounded] using bA)
  rw [high_cons] at g
  let S := NeutralRunInverse.aligned A (x/10) 0++[10]
  let d := exitCarry (y::S).reverse 0
  have bS : bounded S := fun v hv => h8'.1 v (by simp [S,hv])
  have bd : d≤1 := exit_bound (y::S).reverse 0 (by decide) (fun v hv => h8'.1 v (List.mem_reverse.mp hv))
  have bs := exit_bound S.reverse 0 (by decide) (by simpa [bounded] using bS)
  have ed : d=(y+exitCarry S.reverse 0)/10 := high_cons y S 0
  have ed' : d=y/10 ∨ d=(y+1)/10 := by omega
  obtain ⟨T,hT⟩ := even_head_exact y S Q9 1 0 _ (7+d) 5 h8'.2
  let p := (y+1)%10+7+d
  have hT' : Q9=p::T := by simpa [p,Nat.add_assoc] using hT
  clear hT
  subst Q9
  have h9' := (accept1 _ _).mp h9
  have bT : bounded T := fun v hv => h9'.1 v (by simp [hv])
  have bgt := exit_bound T.reverse 0 (by decide) (by simpa [bounded] using bT)
  have e9 := h9'.2.1
  rw [high_cons] at e9
  have p9 : 9≤p := by omega
  obtain ⟨U,hU⟩ := odd_head_exact p T Q10 1 0 _ 5 10 h9'.2.2
  let q := (p+1)%10+(p+exitCarry T.reverse 0)%10
  change Q10=q::U at hU
  subst Q10
  have h10' := (accept10 _ _).mp h10
  let j := exitCarry (q::U).reverse 1
  have bj : j≤1 := exit_bound (q::U).reverse 1 (by decide) (fun v hv => h10'.1 v (List.mem_reverse.mp hv))
  have bu : bounded U := fun v hv => h10'.1 v (by simp [hv])
  have bgu := exit_bound U.reverse 1 (by decide) (by simpa [bounded] using bu)
  have ej : j=(q+exitCarry U.reverse 1)/10 := high_cons q U 1
  have ej' : j=q/10 ∨ j=(q+1)/10 := by omega
  obtain ⟨V,hV⟩ := even_head_exact q U Q11 0 1 _ (6+j) 5 h10'.2
  let w := q%10+6+j
  have hV' : Q11=w::V := by simpa [w,Nat.add_assoc] using hV
  clear hV
  subst Q11
  have h11' := (accept1 _ _).mp h11
  have bV : bounded V := fun v hv => h11'.1 v (by simp [hv])
  have bgv := exit_bound V.reverse 0 (by decide) (by simpa [bounded] using bV)
  have e11 := h11'.2.1
  rw [high_cons] at e11
  have w9 : 9≤w := by omega
  apply renewal_head_scalar x (exitCarry A.reverse 0) d (exitCarry T.reverse 0) j bx bg bd bgt bj g
  · simpa [y] using ed'
  · exact p9
  · exact e9
  · exact ej'
  · exact w9

/-- The previously free local family [8,10]++M++[0] cannot be used
unchanged to continue through phase11; the remainder may be arbitrary. -/
theorem phase7_ten_no_renewal (A Q8 Q9 Q10 Q11 Q12 : List Nat)
    (h7 : Accept f7 (8::10::A) Q8) (h8 : Accept f8 Q8 Q9)
    (h9 : Accept f1 Q9 Q10) (h10 : Accept f10 Q10 Q11)
    (h11 : Accept f1 Q11 Q12) : False := by
  have h := phase7_11_head_gate 10 A Q8 Q9 Q10 Q11 Q12 h7 h8 h9 h10 h11
  omega

#print axioms accept10
#print axioms even_head_exact
#print axioms odd_head_exact
#print axioms renewal_head_scalar
#print axioms phase7_11_head_gate
#print axioms phase7_ten_no_renewal
end N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
