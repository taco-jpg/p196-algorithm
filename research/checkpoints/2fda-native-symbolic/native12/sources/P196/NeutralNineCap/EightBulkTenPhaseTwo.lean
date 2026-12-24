import Lean.PrivateName
import P196.NeutralNineCap.EightBulkCorridorRefinement

/-! A local obstruction through the actual first moving crop.
Every row has the full eight-cell collar, and every prefix carry is the
exit of its displayed row. The old independent-carry six-tail projection
does not supply these correlations. No finite table is regenerated. -/
namespace NeutralNineCap.EightBulkTenPhaseTwo

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction N76LiteralBridge
open NeutralNineCap.EightBulkCuts NeutralNineCap.EightBulkWidth
open NeutralNineCap.EightBulkCorridorRefinement

set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 20000

private def evenFrame (l hi base d border : Nat) : PeriodicCapGluing.CapFrame :=
  ⟨l,hi,0,[base],[d],[],true,true,[base+1],[d],[],true,true,[],[border]⟩

private def oddFrame (l base : Nat) : PeriodicCapGluing.CapFrame :=
  ⟨l,0,0,[base],[],[base],true,true,[base+1],[],[base],true,true,[],[2*base]⟩

private theorem window2 (r : Nat) (X Z : List Nat)
    (h : Accept (rightFrameAtCut r 2) X Z) :
    window X (lowInAt r 2) 1 [exitCarry X (lowInAt r 2)]
      [highAAt r 2] []=Z++[2] := by
  change Accept (evenFrame (lowInAt r 2) 1 0 (highAAt r 2) 2) X Z at h
  have hb := exit_bound X (lowInAt r 2) (lowInAt_le r 2) h.1
  have he : exitCarry X (lowInAt r 2)=0 ∨ exitCarry X (lowInAt r 2)=1 := by omega
  rcases he with he|he
  all_goals simpa [frameWindow,evenFrame,he] using h.2.2.1

private theorem window3 (r : Nat) (X Z : List Nat)
    (h : Accept (rightFrameAtCut r 3) X Z) :
    window X (lowInAt r 3) 0 [2+exitCarry X (lowInAt r 3)] [] [2]=Z++[4] := by
  change Accept (oddFrame (lowInAt r 3) 2) X Z at h
  have hb := exit_bound X (lowInAt r 3) (lowInAt_le r 3) h.1
  have he : exitCarry X (lowInAt r 3)=0 ∨ exitCarry X (lowInAt r 3)=1 := by omega
  rcases he with he|he
  all_goals simpa [frameWindow,oddFrame,he] using h.2.2.1

private theorem window4 (r : Nat) (X Z : List Nat)
    (h : Accept (rightFrameAtCut r 4) X Z) :
    window X (lowInAt r 4) 0 [4+exitCarry X (lowInAt r 4)]
      [highAAt r 4] []=Z++[5] := by
  change Accept (evenFrame (lowInAt r 4) 0 4 (highAAt r 4) 5) X Z at h
  have hb := exit_bound X (lowInAt r 4) (lowInAt_le r 4) h.1
  have he : exitCarry X (lowInAt r 4)=0 ∨ exitCarry X (lowInAt r 4)=1 := by omega
  rcases he with he|he
  all_goals simpa [frameWindow,evenFrame,he] using h.2.2.1

private theorem even_two (z c q : Nat) (hdiv : (z+c)/10=q) (hq : q≤1) :
    evenTail [z,9,2,0,3,4,10] c 1 0=
      [(9+q)%10+z%10,11+q,2,3,7,5,2] := by
  have hd9 : (9+q)/10=q := by omega
  have hm2 : (2+q)%10=2+q := Nat.mod_eq_of_lt (by omega)
  have hd2 : (2+q)/10=0 := Nat.div_eq_of_lt (by omega)
  have ha : 2+q+9=11+q := by omega
  simp [evenTail,digits,exitCarry,hdiv,hd9,hm2,hd2,ha]

private theorem odd_three (a c q j : Nat)
    (hdiv : (a+c)/10=j) (hq : q≤1) (hj : j≤1) :
    oddTail [a,11+q,2,3,7,5] c 2=
      [(a+c)%10+(a+1)%10,2+2*q+j,5,6,14,10,4] := by
  have hml : (11+q+j)%10=1+q+j := by omega
  have hdl : (11+q+j)/10=1 := by omega
  have hmh : (11+q)%10=1+q := by omega
  have hdh : (11+q)/10=1 := by omega
  have ha : (1+q+j)+(1+q)=2+2*q+j := by omega
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,
    hdiv,hml,hdl,hmh,hdh,ha]

private theorem even_four (a c q j k : Nat)
    (hdiv : (a+c)/10=k) (hq : q≤1) (hj : j≤1) (hk : k≤1) :
    evenTail [a,2+2*q+j,5,6,14,10] c 0 4=
      [2+2*q+j+k+a%10,7+2*q+j,11,11,6,5] := by
  have hml : (2+2*q+j+k)%10=2+2*q+j+k := Nat.mod_eq_of_lt (by omega)
  have hdl : (2+2*q+j+k)/10=0 := Nat.div_eq_of_lt (by omega)
  have hmh : (2+2*q+j)%10=2+2*q+j := Nat.mod_eq_of_lt (by omega)
  have hdh : (2+2*q+j)/10=0 := Nat.div_eq_of_lt (by omega)
  have ha : 5+(2+2*q+j)=7+2*q+j := by omega
  simp [evenTail,digits,exitCarry,hdiv,hml,hdl,hmh,hdh,ha]

private theorem odd_five (a c j s : Nat)
    (hdiv : (a+c)/10=s) (hj : j≤1)
    (hcarry : (9+j+s)/10=1) :
    oddTail [a,9+j,11,11,6] c 5=
      [(a+c)%10+(a+1)%10,(9+j+s)%10+j,4,3,13,10] := by
  have hmh : (9+j+1)%10=j := by omega
  have hdh : (9+j+1)/10=1 := by omega
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hdiv,hcarry,hmh,hdh]

private theorem even_six (a c d q : Nat)
    (hdiv : (a+c)/10=q) (hd : d≤2) (hq : q≤1) :
    evenTail [a,d,4,3,13] c 1 0=
      [d+q+a%10,4+d,7,7,5] := by
  have hml : (d+q)%10=d+q := Nat.mod_eq_of_lt (by omega)
  have hdl : (d+q)/10=0 := Nat.div_eq_of_lt (by omega)
  have hmh : d%10=d := Nat.mod_eq_of_lt (by omega)
  have hdh : d/10=0 := Nat.div_eq_of_lt (by omega)
  simp [evenTail,digits,exitCarry,hdiv,hml,hdl,hmh,hdh]

private theorem aligned_seven (y c : Nat) (hy : y≤6) (hc : c≤1) :
    NeutralRunInverse.aligned [y,7,7] c 0=[2*y+c,14,14] := by
  have hm : (y+c)%10=y+c := Nat.mod_eq_of_lt (by omega)
  have hd : (y+c)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm0 : y%10=y := Nat.mod_eq_of_lt (by omega)
  have hd0 : y/10=0 := Nat.div_eq_of_lt (by omega)
  have ha : y+c+y=2*y+c := by omega
  simp [NeutralRunInverse.aligned,digits,exitCarry,hm,hd,hm0,hd0,ha]

/- Keep scalar arithmetic outside the complete-window proof contexts.
The failed predecessor had no accepted object or diagnostic location. -/
private theorem binary_quotient (a c : Nat) (ha : a≤18) (hc : c≤1) :
    (a+c)/10≤1 := by omega

private theorem forced_first_carry (q j s : Nat)
    (hq : q≤1) (hj : j≤1) (hs : s≤1)
    (hcarry : (7+2*q+j+s)/10=1) : q=1 := by
  by_cases hq0 : q=0
  · have hd : (7+2*q+j+s)/10=0 := Nat.div_eq_of_lt (by omega)
    omega
  · omega

private theorem small_middle_coefficient (j s : Nat)
    (hj : j≤1) (hs : s≤1) (hcarry : (9+j+s)/10=1) :
    (9+j+s)%10+j≤2 := by
  have hmod : (9+j+s)%10=j+s-1 := by omega
  omega

private theorem shifted_small_bounds (d : Nat) (hd : d≤2) :
    4≤4+d ∧ 4+d≤6 := by omega

private theorem crop_scalar_contradiction (y c a : Nat)
    (hy0 : 4≤y) (hy1 : y≤6) (hc : c≤1) (hya : 2*y+c=a)
    (ha : (a=5 ∨ a=14) ∨ (a=6 ∨ a=15) ∨
      (a=7 ∨ a=16) ∨ a=18) : False := by
  rcases ha with ha|ha|ha|ha <;> omega

private theorem phase_five_eleven_carry (r : Nat) (R : Nat → List Nat)
    (P : List Nat) (hroot : wordAt r 5++R 5=P++[11,11,6])
    (hsteps : ∀ t, 5≤t → t≤12 →
      Accept (rightFrameAtCut r t) (wordAt r t++R t) (wordAt r (t+1)++R (t+1))) :
    exitCarry P (lowInAt r 5)=1 := by
  have hs : wordAt r 5++R 5=(P++[11])++[11,6] := by
    simpa only [List.append_assoc,List.singleton_append] using hroot
  obtain ⟨Q,d,_,_,_,_,_,hQ,hopts,_,_,_,_,_,_⟩ :=
    first_crop_corridor_refined r (R 5) (R 6) (R 7) (R 8) (R 9)
      (R 10) (R 11) (R 12) (R 13) (P++[11]) hs
      (hsteps 5 (by decide) (by decide)) (hsteps 6 (by decide) (by decide))
      (hsteps 7 (by decide) (by decide)) (hsteps 8 (by decide) (by decide))
      (hsteps 9 (by decide) (by decide)) (hsteps 10 (by decide) (by decide))
      (hsteps 11 (by decide) (by decide)) (hsteps 12 (by decide) (by decide))
  have hp : P++[11]=Q++[d] := by
    have he : (P++[11])++[11,6]=(Q++[d])++[11,6] := by
      simpa only [List.append_assoc,List.singleton_append] using hroot.symm.trans hQ
    exact List.append_cancel_right he
  have hd : 11=d := by
    have hh := congrArg (fun L : List Nat => L.getLastD 0) hp
    simpa only [List.getLastD_concat] using hh
  have hc : exitCarry Q (lowInAt r 5)=1 := by
    rcases hopts with h11|h16
    · exact h11.2.1
    · exact False.elim ((by decide : (11:Nat)≠16) (hd.trans h16.1))
  have hpq : P=Q := List.append_cancel_right (by simpa only [←hd] using hp)
  rw [hpq]
  exact hc

private theorem phase_seven_small_predecessor_impossible
    (r : Nat) (R : Nat → List Nat) (P : List Nat) (y : Nat)
    (hy0 : 4≤y) (hy1 : y≤6)
    (hroot : wordAt r 7++R 7=P++[y,7,7])
    (hsteps : ∀ t, 7≤t → t≤14 →
      Accept (rightFrameAtCut r t) (wordAt r t++R t) (wordAt r (t+1)++R (t+1))) :
    False := by
  have h7 := hsteps 7 (by decide) (by decide)
  have h8 := hsteps 8 (by decide) (by decide)
  let c := exitCarry P (lowInAt r 7)
  have hc : c≤1 := exit_bound P (lowInAt r 7) (lowInAt_le r 7) (by
    intro a ha
    apply h7.1 a
    rw [hroot]
    exact List.mem_append_left [y,7,7] ha)
  have ho := EightBulkOuterTail.first_crop_outer_tail r (R 7) (R 8) (R 9) h7 h8
  have hcrop := ho.2.2.2
  rw [hroot,aligned_append] at hcrop
  have hr : exitCarry [y,7,7].reverse 0=0 := by
    simp only [List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append,
      List.append_nil,exitCarry,Nat.add_zero,Nat.reduceDiv]
    exact Nat.div_eq_of_lt (by omega)
  rw [hr,aligned_seven y c hy1 hc] at hcrop
  cases hw : NeutralRunInverse.aligned P (lowInAt r 7) 0 with
  | nil =>
      rw [hw] at hcrop
      have hl := congrArg List.length hcrop
      simp only [List.length_append,List.length_cons,List.length_nil,wordAt_length] at hl
      omega
  | cons v Q8 =>
      rw [hw] at hcrop
      have hs8 : wordAt r 8++R 8=Q8++[2*y+c,14,14,10] := by
        have hh := congrArg List.tail hcrop
        simpa only [List.cons_append,List.tail_cons,List.append_assoc,List.nil_append]
          using hh.symm
      have hroot8 : wordAt r 8++R 8=(Q8++[2*y+c])++[14,14,10] := by
        simpa only [List.append_assoc,List.singleton_append] using hs8
      obtain ⟨P8,a,_,_,ha,_,hopts⟩ :=
        phase8_double_fourteen_predecessor r (R 8) (R 9) (R 10) (R 11)
          (R 12) (R 13) (R 14) (R 15) (Q8++[2*y+c]) hroot8 h8
          (hsteps 9 (by decide) (by decide)) (hsteps 10 (by decide) (by decide))
          (hsteps 11 (by decide) (by decide)) (hsteps 12 (by decide) (by decide))
          (hsteps 13 (by decide) (by decide)) (hsteps 14 (by decide) (by decide))
      have he : (Q8++[2*y+c])++[14,14,10]=(P8++[a])++[14,14,10] := by
        simpa only [List.append_assoc,List.singleton_append] using hs8.symm.trans ha
      have hlast := congrArg (fun L : List Nat => L.getLastD 0)
        (List.append_cancel_right he)
      have hya : 2*y+c=a := by
        simpa only [List.getLastD_concat] using hlast
      have haopts : (a=5 ∨ a=14) ∨ (a=6 ∨ a=15) ∨
          (a=7 ∨ a=16) ∨ a=18 := by
        rcases hopts with h5|h6|h7|h18
        · exact Or.inl h5.1
        · exact Or.inr (Or.inl h6.1)
        · exact Or.inr (Or.inr (Or.inl h7.1))
        · exact Or.inr (Or.inr (Or.inr h18.1))
      exact crop_scalar_contradiction y c a hy0 hy1 hc hya haopts

/-- The full phase2 suffix [9,2,0,3,4,10] cannot persist through the
actual edges2…14. The full bulk supplies its predecessor, and the true
phase7 crop is retained. No temporal row is equated to another row. -/
theorem phase_two_nine_two_suffix_impossible (r : Nat) (R : Nat → List Nat)
    (P : List Nat)
    (hroot : wordAt r 2++R 2=P++[9,2,0,3,4,10])
    (hsteps : ∀ t, 2≤t → t≤14 →
      Accept (rightFrameAtCut r t) (wordAt r t++R t) (wordAt r (t+1)++R (t+1))) :
    False := by
  have h2 := hsteps 2 (by decide) (by decide)
  have h3 := hsteps 3 (by decide) (by decide)
  have h4 := hsteps 4 (by decide) (by decide)
  have h5 := hsteps 5 (by decide) (by decide)
  have h6 := hsteps 6 (by decide) (by decide)
  have hPn : P≠[] := by
    intro hz
    have hl := congrArg List.length hroot
    simp only [hz,List.length_append,wordAt_length,List.length_cons,List.length_nil] at hl
    omega
  rcases List.eq_nil_or_concat P with hz|⟨P2,z,hP⟩
  · exact False.elim (hPn hz)
  · rw [List.concat_eq_append] at hP
    have hs2 : wordAt r 2++R 2=P2++[z,9,2,0,3,4,10] := by
      simpa only [hP,List.append_assoc,List.singleton_append] using hroot
    have hz : z≤18 := h2.1 z (by rw [hs2]; simp)
    let c2 := exitCarry P2 (lowInAt r 2)
    have hc2 : c2≤1 := exit_bound P2 (lowInAt r 2) (lowInAt_le r 2) (by
      intro a ha
      apply h2.1 a
      rw [hs2]
      exact List.mem_append_left [z,9,2,0,3,4,10] ha)
    let q := (z+c2)/10
    have hq : q≤1 := binary_quotient z c2 hz hc2
    let L := (9+q)%10+z%10
    have hw2 := window2 r (wordAt r 2++R 2) (wordAt r 3++R 3) h2
    rw [hs2] at hw2
    obtain ⟨P3,hP3⟩ := even_window_split P2 [9,2,0,3,4,10] z
      (lowInAt r 2) 1 0 (highAAt r 2)
    have hs3 : wordAt r 3++R 3=P3++[L,11+q,2,3,7,5] := by
      have he := hP3.symm.trans (by simpa only [Nat.zero_add] using hw2)
      change P3++evenTail [z,9,2,0,3,4,10] c2 1 0=(wordAt r 3++R 3)++[2] at he
      rw [even_two z c2 q rfl hq] at he
      have hh : (P3++[L,11+q,2,3,7,5])++[2]=(wordAt r 3++R 3)++[2] := by
        simpa only [L,List.append_assoc,List.cons_append,List.nil_append] using he
      exact (List.append_cancel_right hh).symm
    have hL : L≤18 := h3.1 L (by rw [hs3]; simp)
    let c3 := exitCarry P3 (lowInAt r 3)
    have hc3 : c3≤1 := exit_bound P3 (lowInAt r 3) (lowInAt_le r 3) (by
      intro a ha
      apply h3.1 a
      rw [hs3]
      exact List.mem_append_left [L,11+q,2,3,7,5] ha)
    let j := (L+c3)/10
    have hj : j≤1 := binary_quotient L c3 hL hc3
    let N := (L+c3)%10+(L+1)%10
    have hw3 := window3 r (wordAt r 3++R 3) (wordAt r 4++R 4) h3
    rw [hs3] at hw3
    obtain ⟨P4,hP4⟩ := odd_window_split P3 [L,11+q,2,3,7,5] (lowInAt r 3) 2
    have hs4 : wordAt r 4++R 4=P4++[N,2+2*q+j,5,6,14,10] := by
      have he := hP4.symm.trans hw3
      change P4++oddTail [L,11+q,2,3,7,5] c3 2=(wordAt r 4++R 4)++[4] at he
      rw [odd_three L c3 q j rfl hq hj] at he
      have hh : (P4++[N,2+2*q+j,5,6,14,10])++[4]=(wordAt r 4++R 4)++[4] := by
        simpa only [N,List.append_assoc,List.cons_append,List.nil_append] using he
      exact (List.append_cancel_right hh).symm
    have hN : N≤18 := h4.1 N (by rw [hs4]; simp)
    let c4 := exitCarry P4 (lowInAt r 4)
    have hc4 : c4≤1 := exit_bound P4 (lowInAt r 4) (lowInAt_le r 4) (by
      intro a ha
      apply h4.1 a
      rw [hs4]
      exact List.mem_append_left [N,2+2*q+j,5,6,14,10] ha)
    let k4 := (N+c4)/10
    have hk4 : k4≤1 := binary_quotient N c4 hN hc4
    let T := 2+2*q+j+k4+N%10
    have hw4 := window4 r (wordAt r 4++R 4) (wordAt r 5++R 5) h4
    rw [hs4] at hw4
    obtain ⟨P5,hP5⟩ := even_window_split P4 [2+2*q+j,5,6,14,10] N
      (lowInAt r 4) 0 4 (highAAt r 4)
    have hs5 : wordAt r 5++R 5=P5++[T,7+2*q+j,11,11,6] := by
      have he := hP5.symm.trans hw4
      change P5++evenTail [N,2+2*q+j,5,6,14,10] c4 0 4=(wordAt r 5++R 5)++[5] at he
      rw [even_four N c4 q j k4 rfl hq hj hk4] at he
      have hh : (P5++[T,7+2*q+j,11,11,6])++[5]=(wordAt r 5++R 5)++[5] := by
        simpa only [T,List.append_assoc,List.cons_append,List.nil_append] using he
      exact (List.append_cancel_right hh).symm
    have hT : T≤18 := h5.1 T (by rw [hs5]; simp)
    let c5 := exitCarry P5 (lowInAt r 5)
    have hc5 : c5≤1 := exit_bound P5 (lowInAt r 5) (lowInAt_le r 5) (by
      intro a ha
      apply h5.1 a
      rw [hs5]
      exact List.mem_append_left [T,7+2*q+j,11,11,6] ha)
    let s := (T+c5)/10
    have hs : s≤1 := binary_quotient T c5 hT hc5
    have hprefix5 : exitCarry (P5++[T,7+2*q+j]) (lowInAt r 5)=1 :=
      phase_five_eleven_carry r R (P5++[T,7+2*q+j])
        (by simpa only [List.append_assoc,List.cons_append,List.nil_append] using hs5)
        (fun t ht0 ht1 => hsteps t
          (Nat.le_trans (by decide : 2≤5) ht0)
          (Nat.le_trans ht1 (by decide : 12≤14)))
    have hcarry : (7+2*q+j+s)/10=1 := by
      rw [exit_append] at hprefix5
      simpa only [exitCarry,c5,s] using hprefix5
    have hq1 : q=1 := forced_first_carry q j s hq hj hs hcarry
    have hs5' : wordAt r 5++R 5=P5++[T,9+j,11,11,6] := by
      simpa only [hq1,Nat.reduceMul,Nat.reduceAdd] using hs5
    have hcarry' : (9+j+s)/10=1 := by
      simpa only [hq1,Nat.reduceMul,Nat.reduceAdd] using hcarry
    let U := (T+c5)%10+(T+1)%10
    let D := (9+j+s)%10+j
    have hD : D≤2 := small_middle_coefficient j s hj hs hcarry'
    have hw5 := existingCorridorRefinementWindow5 r
      (wordAt r 5++R 5) (wordAt r 6++R 6) h5
    rw [hs5'] at hw5
    obtain ⟨P6,hP6⟩ := odd_window_split P5 [T,9+j,11,11,6] (lowInAt r 5) 5
    have hs6 : wordAt r 6++R 6=P6++[U,D,4,3,13] := by
      have he := hP6.symm.trans hw5
      change P6++oddTail [T,9+j,11,11,6] c5 5=(wordAt r 6++R 6)++[10] at he
      rw [odd_five T c5 j s rfl hj hcarry'] at he
      have hh : (P6++[U,D,4,3,13])++[10]=(wordAt r 6++R 6)++[10] := by
        simpa only [U,D,List.append_assoc,List.cons_append,List.nil_append] using he
      exact (List.append_cancel_right hh).symm
    have hU : U≤18 := h6.1 U (by rw [hs6]; simp)
    let c6 := exitCarry P6 (lowInAt r 6)
    have hc6 : c6≤1 := exit_bound P6 (lowInAt r 6) (lowInAt_le r 6) (by
      intro a ha
      apply h6.1 a
      rw [hs6]
      exact List.mem_append_left [U,D,4,3,13] ha)
    let q6 := (U+c6)/10
    have hq6 : q6≤1 := binary_quotient U c6 hU hc6
    let V := D+q6+U%10
    have hw6 := existingCorridorRefinementWindow6 r
      (wordAt r 6++R 6) (wordAt r 7++R 7) h6
    rw [hs6] at hw6
    obtain ⟨P7,hP7⟩ := even_window_split P6 [D,4,3,13] U
      (lowInAt r 6) 1 0 (highAAt r 6)
    have hs7 : wordAt r 7++R 7=P7++[V,4+D,7,7] := by
      have he := hP7.symm.trans (by simpa only [Nat.zero_add] using hw6)
      change P7++evenTail [U,D,4,3,13] c6 1 0=(wordAt r 7++R 7)++[5] at he
      rw [even_six U c6 D q6 rfl hD hq6] at he
      have hh : (P7++[V,4+D,7,7])++[5]=(wordAt r 7++R 7)++[5] := by
        simpa only [V,List.append_assoc,List.cons_append,List.nil_append] using he
      exact (List.append_cancel_right hh).symm
    exact phase_seven_small_predecessor_impossible r R (P7++[V]) (4+D)
      (shifted_small_bounds D hD).1 (shifted_small_bounds D hD).2
      (by simpa only [List.append_assoc,List.singleton_append] using hs7)
      (fun t ht0 ht1 => hsteps t (Nat.le_trans (by decide : 2≤7) ht0) ht1)

#print axioms phase_two_nine_two_suffix_impossible
end NeutralNineCap.EightBulkTenPhaseTwo
