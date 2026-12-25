import Lean.PrivateName
import P196.NeutralNineCap.EightBulkSeventeenRefinedPredecessors

/-! A second actual predecessor in the remaining root17 branch.
The phase1 pair and its actual phase2/3 images are exposed separately.
Every carry is the exit of the displayed prefix in its own row. -/
namespace NeutralNineCap.EightBulkSeventeenSecondPredecessors
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction N76RootSuffixCarry.Root114Windows
open NeutralNineCap.EightBulkRotation NeutralNineCap.EightBulkCuts
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 20000

macro "existingSeventeenSecondPhaseOneImages" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkSeventeenBranches
    `NeutralNineCap.EightBulkSeventeenBranches.phase_one_images))
macro "existingSeventeenSecondEvenZero" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkSeventeenRefinedPredecessors
    `NeutralNineCap.EightBulkSeventeenRefinedPredecessors.even_zero_double))

private theorem quotient_bit (a c : Nat) (ha : a≤18) (hc : c≤1) :
    (a+c)/10≤1 := by omega

private theorem odd_one_ten (B c : Nat) (hB : B≤18) (hc : c≤1) :
    oddTail [B,10,7,10,1,2,5] c 5=
      [(B+c)%10+(B+1)%10,(B+c)/10,16,0,3,4,10,10] := by
  have hq : (B+c)/10≤1 := quotient_bit B c hB hc
  have hm : (10+(B+c)/10)%10=(B+c)/10 := by omega
  have hd : (10+(B+c)/10)/10=1 := by omega
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hm,hd]

private theorem even_two_zero (W c : Nat) (hW : W≤18) (hc : c≤1) :
    evenTail [W,0,16,0,3,4,10] c 1 0=
      [(W+c)/10+W%10,7,7,3,7,5,2] := by
  have hq : (W+c)/10≤1 := quotient_bit W c hW hc
  have hm : ((W+c)/10)%10=(W+c)/10 := Nat.mod_eq_of_lt (by omega)
  have hd : ((W+c)/10)/10=0 := Nat.div_eq_of_lt (by omega)
  simp [evenTail,digits,exitCarry,hm,hd]

private theorem seven_from_bit (q c L : Nat) (hq : q≤1) (hc : c≤1)
    (hL : L=6+(q+c)/10+(q+1)%10) (h7 : L=7) : q=0 := by
  have hd : (q+c)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm : (q+1)%10=q+1 := Nat.mod_eq_of_lt (by omega)
  omega

private theorem last_prefix_options (W c d : Nat)
    (hW : W≤18) (hc : c≤1) (hd : d≤1)
    (h : ((W+c)/10+W%10+d)/10=1) : W=9 ∨ W=18 := by
  by_cases h9 : W=9
  · exact Or.inl h9
  · by_cases hl : W<9
    · have hq : (W+c)/10=0 := Nat.div_eq_of_lt (by omega)
      have hm : W%10=W := Nat.mod_eq_of_lt (by omega)
      have hz : (W+d)/10=0 := Nat.div_eq_of_lt (by omega)
      omega
    · have hq : (W+c)/10=1 := by omega
      have hm : W%10=W-10 := by omega
      right
      omega

private theorem phase_one_scalar_pairs (B c W : Nat)
    (hB : B≤18) (hc : c≤1) (hq : (B+c)/10=0)
    (hW : W=(B+c)%10+(B+1)%10) (hopts : W=9 ∨ W=18) :
    (B=4 ∧ c=0) ∨ (B=8 ∧ c=1) ∨ (B=9 ∧ c=0) := by
  have hsmall : B+c<10 := by omega
  have hm : (B+c)%10=B+c := Nat.mod_eq_of_lt hsmall
  by_cases h9 : B=9
  · right; right
    exact ⟨h9,by omega⟩
  · have hm' : (B+1)%10=B+1 := Nat.mod_eq_of_lt (by omega)
    rcases hopts with h9|h18
    · left
      exact ⟨by omega,by omega⟩
    · right; left
      exact ⟨by omega,by omega⟩

private theorem phase_three_scalar_options (W c S : Nat)
    (hW : W=9 ∨ W=18) (hc : c≤1)
    (hS : S=(W+c)/10+W%10) : S=9 ∨ S=10 := by
  rcases hW with h9|h18
  · have hq : (W+c)/10=c := by omega
    have hm : W%10=9 := by omega
    omega
  · have hq : (W+c)/10=1 := by omega
    have hm : W%10=8 := by omega
    left
    omega

private theorem root_head_ten (a g : Nat)
    (ha : a=2 ∨ a=11) (hg : g≤1) :
    7+(a+g)/10+(a+1)%10=10 := by
  rcases ha with h2|h11
  · have hq : (a+g)/10=0 := Nat.div_eq_of_lt (by omega)
    have hm : (a+1)%10=3 := by omega
    omega
  · have hq : (a+g)/10=1 := by omega
    have hm : (a+1)%10=2 := by omega
    omega

private theorem root_second_inverse (z a c B : Nat)
    (hz : z≤18) (ha : a=2 ∨ a=11) (hc : c≤1)
    (hB : B=(a+(z+c)/10)%10+(z+(a+1)/10)%10)
    (hopts : B=4 ∨ B=8 ∨ B=9) :
    z∈[2,6,7,11,15,16] := by
  simp only [List.mem_cons,List.mem_nil_iff,or_false]
  have hg : (z+c)/10≤1 := quotient_bit z c hz hc
  by_cases h9 : z=9
  · have hg' : (z+c)/10=c := by omega
    rcases ha with h2|h11
    · have hlo : (a+c)%10=a+c := Nat.mod_eq_of_lt (by omega)
      have hhi : (z+(a+1)/10)%10=9 := by omega
      rw [hg',hlo,hhi] at hB
      omega
    · have hlo : (a+c)%10=1+c := by omega
      have hhi : (z+(a+1)/10)%10=0 := by omega
      rw [hg',hlo,hhi] at hB
      omega
  · by_cases hl : z<9
    · have hg0 : (z+c)/10=0 := Nat.div_eq_of_lt (by omega)
      rcases ha with h2|h11
      · have hlo : (a+(z+c)/10)%10=2 := by omega
        have hhi : (z+(a+1)/10)%10=z := by omega
        rw [hlo,hhi] at hB
        omega
      · have hlo : (a+(z+c)/10)%10=1 := by omega
        have hhi : (z+(a+1)/10)%10=z+1 := by omega
        rw [hlo,hhi] at hB
        omega
    · have hg1 : (z+c)/10=1 := by omega
      rcases ha with h2|h11
      · have hlo : (a+(z+c)/10)%10=3 := by omega
        have hhi : (z+(a+1)/10)%10=z-10 := by omega
        rw [hlo,hhi] at hB
        omega
      · have hlo : (a+(z+c)/10)%10=2 := by omega
        have hhi : (z+(a+1)/10)%10=z-9 := by omega
        rw [hlo,hhi] at hB
        omega

def PhaseOnePairs (B e : Nat) : Prop :=
  (B=4 ∧ e=0) ∨ (B=8 ∧ e=1) ∨ (B=9 ∧ e=0)

def PhaseTwoThreeImages (R : Nat → List Nat) : Prop :=
  ∃ P2 W P3 S,
    word 2++R 2=P2++[W,0,16,0,3,4,10] ∧ (W=9 ∨ W=18) ∧
    word 3++R 3=P3++[S,7,7,3,7,5] ∧ (S=9 ∨ S=10) ∧
    S=(W+exitCarry P2 1)/10+W%10 ∧ exitCarry (P3++[S]) 0=1

/-- The actual phase1 prefix pair together with its unchanged full
phase2 and phase3 images and correlated exits. -/
theorem phase_one_ten_prefix_corridor
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P1 : List Nat) (B : Nat)
    (hsource : word 1++R 1=P1++[B,10,7,10,1,2,5]) :
    PhaseOnePairs B (exitCarry P1 0) ∧ PhaseTwoThreeImages R := by
  let X : Nat → List Nat := fun t => word t++R t
  let C : Nat → Nat := fun t => if t%2=0 then 1 else 0
  have hW : OpeningWindows X C (fun _ => 9) :=
    existingSevenTailOpeningWindows k R hk h
  have prefix_bound : ∀ t, t<5 → ∀ U T,
      X t=U++T → exitCarry U (C t)≤1 := by
    intro t ht U T hs
    exact exit_bound U (C t) (hW.low_binary t (by omega)) (by
      intro d hd
      apply hW.source_bounded t (by omega) d
      rw [hs]
      exact List.mem_append_left T hd)
  change X 1=P1++[B,10,7,10,1,2,5] at hsource
  have hB18 : B≤18 := hW.source_bounded 1 (by decide) B (by rw [hsource]; simp)
  let e1 := exitCarry P1 (C 1)
  have he1 : e1≤1 := prefix_bound 1 (by decide) P1 _ hsource
  let q := (B+e1)/10
  have hq : q≤1 := quotient_bit B e1 hB18 he1
  let W := (B+e1)%10+(B+1)%10
  have hw1 := hW.window1
  rw [hsource] at hw1
  obtain ⟨P2,hP2⟩ := odd_window_split P1 [B,10,7,10,1,2,5] (C 1) 5
  have hs2 : X 2=P2++[W,q,16,0,3,4,10] := by
    have he := hP2.symm.trans hw1
    change P2++oddTail [B,10,7,10,1,2,5] e1 5=X 2++[10] at he
    rw [odd_one_ten B e1 hB18 he1] at he
    have hh : (P2++[W,q,16,0,3,4,10])++[10]=X 2++[10] := by
      simpa only [W,q,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hW18 : W≤18 := hW.source_bounded 2 (by decide) W (by rw [hs2]; simp)
  have hs2short : X 2=(P2++[W])++[q,16,0,3,4,10] := by
    simpa only [List.append_assoc,List.singleton_append] using hs2
  let c2 := exitCarry (P2++[W]) (C 2)
  have hc2 : c2≤1 := prefix_bound 2 (by decide) (P2++[W]) _ hs2short
  let L := 6+(q+c2)/10+(q+1)%10
  have hw2 := hW.window2
  rw [hs2short] at hw2
  obtain ⟨Q3,hQ3⟩ := even_window_split (P2++[W]) [16,0,3,4,10] q (C 2) 1 0 9
  have hs3 : X 3=Q3++[L,7,3,7,5] := by
    have he := hQ3.symm.trans (by simpa only [Nat.zero_add] using hw2)
    change Q3++evenTail [q,16,0,3,4,10] c2 1 0=X 3++[2] at he
    rw [existingSeventeenBranchesEvenTwo q c2 (Nat.le_trans hq (by decide)) hc2] at he
    have hh : (Q3++[L,7,3,7,5])++[2]=X 3++[2] := by
      simpa only [L,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hbase : word 1++R 1=(P1++[B,10])++[7,10,1,2,5] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using hsource
  obtain ⟨T3,hT3,hcT3⟩ : ∃ T3,
      word 3++R 3=T3++[7,7,3,7,5] ∧ exitCarry T3 0=1 := by
    rcases existingSeventeenSecondPhaseOneImages k R hk h (P1++[B,10]) hbase with h7|h8
    · exact h7
    · obtain ⟨P3,h3,hc3⟩ := h8
      exact False.elim (EightBulkEightSevenTail.returning_phase_three_eight_seven_impossible
        k R hk h P3 h3 hc3)
  have hL7 : L=7 := by
    have he : (Q3++[L])++[7,3,7,5]=(T3++[7])++[7,3,7,5] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hs3.symm.trans hT3
    have hh := congrArg (fun A : List Nat => A.getLastD 0) (List.append_cancel_right he)
    simpa only [List.getLastD_concat] using hh
  have hq0 : q=0 := seven_from_bit q c2 L hq hc2 rfl hL7
  have hs2zero : X 2=P2++[W,0,16,0,3,4,10] := by
    simpa only [hq0] using hs2
  let e2 := exitCarry P2 (C 2)
  have he2 : e2≤1 := prefix_bound 2 (by decide) P2 _ hs2
  let S := (W+e2)/10+W%10
  have hw2zero := hW.window2
  rw [hs2zero] at hw2zero
  obtain ⟨P3,hP3⟩ := even_window_split P2 [0,16,0,3,4,10] W (C 2) 1 0 9
  have hs3long : X 3=P3++[S,7,7,3,7,5] := by
    have he := hP3.symm.trans (by simpa only [Nat.zero_add] using hw2zero)
    change P3++evenTail [W,0,16,0,3,4,10] e2 1 0=X 3++[2] at he
    rw [even_two_zero W e2 hW18 he2] at he
    have hh : (P3++[S,7,7,3,7,5])++[2]=X 3++[2] := by
      simpa only [S,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hpref : T3=P3++[S] := by
    have he : T3++[7,7,3,7,5]=(P3++[S])++[7,7,3,7,5] := by
      simpa only [List.append_assoc,List.singleton_append] using hT3.symm.trans hs3long
    exact List.append_cancel_right he
  have hcarry3 : exitCarry (P3++[S]) 0=1 := by
    simpa only [hpref] using hcT3
  let e3 := exitCarry P3 (C 3)
  have he3 : e3≤1 := prefix_bound 3 (by decide) P3 _ hs3long
  have hscalar3 : ((W+e2)/10+W%10+e3)/10=1 := by
    rw [hpref,exit_append] at hcT3
    simpa only [exitCarry,S,e3,C] using hcT3
  have hWopts := last_prefix_options W e2 e3 hW18 he2 he3 hscalar3
  have hSopts := phase_three_scalar_options W e2 S hWopts he2 rfl
  have hBpairs := phase_one_scalar_pairs B e1 W hB18 he1 hq0 rfl hWopts
  refine ⟨hBpairs,P2,W,P3,S,hs2zero,hWopts,hs3long,hSopts,?_,hcarry3⟩
  rfl

/-- The phase1 pair alone, without discarding the original return premise. -/
theorem phase_one_ten_prefix_options
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P1 : List Nat) (B : Nat)
    (hsource : word 1++R 1=P1++[B,10,7,10,1,2,5]) :
    PhaseOnePairs B (exitCarry P1 0) :=
  (phase_one_ten_prefix_corridor k R hk h P1 B hsource).1

/-- Full-root predecessor restrictions together with the actual phase1
pair and complete phase2/3 continuation needed by later consumers. -/
theorem returning_full_seventeen_second_corridor
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (z a : Nat)
    (hroot : word 0++R 0=P++[z,a,17,9,0,1,1,4]) :
    (a=2 ∨ a=11) ∧ z∈[2,6,7,11,15,16] ∧
      (∃ P1 B, word 1++R 1=P1++[B,10,7,10,1,2,5] ∧
        PhaseOnePairs B (exitCarry P1 0)) ∧ PhaseTwoThreeImages R := by
  have hroota : word 0++R 0=(P++[z])++[a,17,9,0,1,1,4] := by
    simpa only [List.append_assoc,List.singleton_append] using hroot
  have ha :=
    EightBulkSeventeenRefinedPredecessors.returning_full_seventeen_predecessor_options
      k R hk h (P++[z]) a hroota
  let X : Nat → List Nat := fun t => word t++R t
  let C : Nat → Nat := fun t => if t%2=0 then 1 else 0
  have hW : OpeningWindows X C (fun _ => 9) :=
    existingSevenTailOpeningWindows k R hk h
  change X 0=P++[z,a,17,9,0,1,1,4] at hroot
  have hz18 : z≤18 := hW.source_bounded 0 (by decide) z (by rw [hroot]; simp)
  have ha18 : a≤18 := hW.source_bounded 0 (by decide) a (by rw [hroot]; simp)
  let c0 := exitCarry P (C 0)
  have hc0 : c0≤1 := exit_bound P (C 0) (hW.low_binary 0 (by decide)) (by
    intro d hd
    apply hW.source_bounded 0 (by decide) d
    rw [hroot]
    exact List.mem_append_left [z,a,17,9,0,1,1,4] hd)
  let g := (z+c0)/10
  have hg : g≤1 := quotient_bit z c0 hz18 hc0
  let B := (a+g)%10+(z+(a+1)/10)%10
  have hs10 := root_head_ten a g ha hg
  have hw0 := hW.window0
  rw [hroot] at hw0
  obtain ⟨P1,hP1⟩ := even_window_split P [a,17,9,0,1,1,4] z (C 0) 1 0 9
  have hs1 : word 1++R 1=P1++[B,10,7,10,1,2,5] := by
    have he := hP1.symm.trans (by simpa only [Nat.zero_add] using hw0)
    change P1++evenTail [z,a,17,9,0,1,1,4] c0 1 0=X 1++[5] at he
    rw [existingSeventeenSecondEvenZero z a c0 hz18 ha18 hc0] at he
    have hh : (P1++[B,10,7,10,1,2,5])++[5]=X 1++[5] := by
      simpa only [B,g,hs10,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  obtain ⟨hpairs,himages⟩ := phase_one_ten_prefix_corridor k R hk h P1 B hs1
  have hBopts : B=4 ∨ B=8 ∨ B=9 := by
    rcases hpairs with h4|h8|h9
    · exact Or.inl h4.1
    · exact Or.inr (Or.inl h8.1)
    · exact Or.inr (Or.inr h9.1)
  have hzopts := root_second_inverse z a c0 B hz18 ha hc0 rfl hBopts
  exact ⟨ha,hzopts,⟨P1,B,hs1,hpairs⟩,himages⟩

/-- Free-cap form of the two predecessor alphabets. -/
theorem returning_cap_seventeen_second_predecessor_options
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (z a : Nat)
    (hroot : R 0=P++[z,a,17,9,0,1,1,4]) :
    (a=2 ∨ a=11) ∧ z∈[2,6,7,11,15,16] := by
  have hs : word 0++R 0=(word 0++P)++[z,a,17,9,0,1,1,4] := by
    rw [hroot,List.append_assoc]
  have hh := returning_full_seventeen_second_corridor k R hk h (word 0++P) z a hs
  exact ⟨hh.1,hh.2.1⟩

#print axioms phase_one_ten_prefix_corridor
#print axioms phase_one_ten_prefix_options
#print axioms returning_full_seventeen_second_corridor
#print axioms returning_cap_seventeen_second_predecessor_options
end NeutralNineCap.EightBulkSeventeenSecondPredecessors
