import P196.N228RootSuffixCarry.Root114Windows
import P196.NeutralNineCap.EightBulkPhaseNineBeforeThirteenPredecessors

/-! A genuine nine/eighteen phase3 prefix reaches the later reset only
through a carry-one inner phase5 prefix. The crop7 identity is retained. -/
namespace NeutralNineCap.EightBulkPhaseThreeNineEighteenCarryOne
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction N76RootSuffixCarry.Root114Windows
open NeutralNineCap.EightBulkCuts

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

private theorem bit (c : Nat) (hc : c≤1) : c=0 ∨ c=1 := by omega

private theorem prefix_bound (X : Nat → List Nat) (C J : Nat → Nat)
    (h : OpeningWindows X C J) (t : Nat) (ht : t<7)
    (P S : List Nat) (hs : X t=P++S) : exitCarry P (C t)≤1 :=
  exit_bound P (C t) (h.low_binary t ht) (fun a ha => by
    apply h.source_bounded t ht a
    rw [hs]
    exact List.mem_append_left S ha)

private theorem last_cell_eq (P Q : List Nat) (a b : Nat)
    (h : P++[a]=Q++[b]) : a=b := by
  have hh := congrArg (fun L : List Nat => L.getLastD 0) h
  simpa only [List.getLastD_concat] using hh

private theorem image3 :
    oddTail [9,18,10,1,1,9,14,10,5,2,5,5] 0 2=
      [9,17,1,3,3,9,9,1,11,4,10,10,4] := rfl

private theorem image4 (c : Nat) (hc : c≤1) :
    evenTail [9,17,1,3,3,9,9,1,11,4,10,10] c 0 4=
      [7+c,9,4,6,12,18,10,3,6,5,2,5] := by
  rcases bit c hc with rfl|rfl <;> rfl

private theorem image5 (c d : Nat) (hc : c≤1) (hd : d≤1) :
    oddTail [7+c,9,4,6,12,18,10,3,6,5,2] d 5=
      [14+2*c+d,18,8,13,5,18,1,7,12,10,4,10] := by
  rcases bit c hc with rfl|rfl <;> rcases bit d hd with rfl|rfl <;> rfl

private theorem image6 (a c : Nat) (hlo : 14≤a) (hhi : a≤17) (hc : c≤1) :
    evenTail [a,18,8,13,5,18,1,7,12,10,4] c 1 0=
      [a,17,12,9,14,10,8,10,4,5,5] := by
  have ha : a=14 ∨ a=15 ∨ a=16 ∨ a=17 := by omega
  rcases ha with rfl|rfl|rfl|rfl <;> rcases bit c hc with rfl|rfl <;> rfl

private theorem seventh_bounds (c d : Nat) (hc : c≤1) (hd : d≤1) :
    14≤14+2*c+d ∧ 14+2*c+d≤17 := by omega

private theorem crop_bounds (a c : Nat) (hlo : 14≤a) (hhi : a≤17) (hc : c≤1) :
    9≤2*a+c-19 ∧ 2*a+c-19≤16 := by omega

private theorem crop_pair (P : List Nat) (l a : Nat)
    (hlo : 14≤a) (hhi : a≤17) (hc : exitCarry P l≤1) :
    aligned (P++[a,17]) l 1=
      aligned P l 1++[2*a+exitCarry P l-19,16] := by
  rw [aligned_append]
  have ha : a=14 ∨ a=15 ∨ a=16 ∨ a=17 := by omega
  rcases ha with rfl|rfl|rfl|rfl
  all_goals
    rcases bit (exitCarry P l) hc with h0|h1
    · simp [NeutralRunInverse.aligned,digits,exitCarry,h0]
    · simp [NeutralRunInverse.aligned,digits,exitCarry,h1]

private theorem strip_zero_two (A X : List Nat) (b : Nat) (hb : 0<b)
    (h : A++[b,16]=[0]++X) :
    ∃ Y : List Nat, X=Y++[b,16] ∧ A=[0]++Y := by
  have hXne : X≠[] := by
    intro hn
    have hh : (A++[b])++[16]=[]++[0] := by
      simpa only [hn,List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using h
    exact (by decide : 16≠0) (last_cell_eq (A++[b]) [] 16 0 hh)
  rcases List.eq_nil_or_concat X with hn|⟨T,z,hX⟩
  · exact False.elim (hXne hn)
  rw [List.concat_eq_append] at hX
  have hz : z=16 := by
    have hh : (A++[b])++[16]=([0]++T)++[z] := by
      simpa only [hX,List.append_assoc,List.cons_append,List.nil_append] using h
    exact (last_cell_eq (A++[b]) ([0]++T) 16 z hh).symm
  have hh : A++[b]=[0]++T := by
    have he : (A++[b])++[16]=([0]++T)++[16] := by
      simpa only [hX,hz,List.append_assoc,List.cons_append,List.nil_append] using h
    exact List.append_cancel_right he
  have hTne : T≠[] := by
    intro hn
    have he : A++[b]=[]++[0] := by
      simpa only [hn,List.append_nil,List.nil_append] using hh
    exact (Nat.ne_of_gt hb) (last_cell_eq A [] b 0 he)
  rcases List.eq_nil_or_concat T with hn|⟨Y,y,hT⟩
  · exact False.elim (hTne hn)
  rw [List.concat_eq_append] at hT
  have hy : y=b := by
    have he : A++[b]=([0]++Y)++[y] := by
      simpa only [hT,List.append_assoc] using hh
    exact (last_cell_eq A ([0]++Y) b y he).symm
  have hA : A=[0]++Y := by
    have he : A++[b]=([0]++Y)++[b] := by
      simpa only [hT,hy,List.append_assoc] using hh
    exact List.append_cancel_right he
  refine ⟨Y,?_,hA⟩
  simp only [hX,hT,hz,hy,List.append_assoc,List.cons_append,List.nil_append]

private def ninth (b c : Nat) : Nat := if b=9 then 6+c else b-2

private theorem image8 (b c : Nat) (hlo : 9≤b) (hhi : b≤16) (hc : c≤1) :
    evenTail [b,16,6,0,10,1,18,0,9,10,10] c 0 4=
      [ninth b c,13,6,1,2,10,9,10,0,2,5] := by
  have hb : b=9 ∨ b=10 ∨ b=11 ∨ b=12 ∨ b=13 ∨ b=14 ∨ b=15 ∨ b=16 := by omega
  rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases bit c hc with rfl|rfl <;> rfl

private theorem ninth_bounds (b c : Nat) (hlo : 9≤b) (hhi : b≤16) (hc : c≤1) :
    6≤ninth b c ∧ ninth b c≤14 := by
  by_cases h : b=9
  · simp only [ninth,h,if_pos rfl]
    omega
  · simp only [ninth,if_neg h]
    omega

private theorem select_carry (c4 c5 c7 c8 c9 : Nat)
    (h4 : c4≤1) (h5 : c5≤1) (h7 : c7≤1) (h8 : c8≤1) (h9 : c9≤1)
    (h : EightBulkPhaseNineBeforeThirteenPredecessors.PredecessorOptions
      (ninth (2*(14+2*c4+c5)+c7-19) c8) c9) : c5=1 := by
  rcases bit c4 h4 with rfl|rfl <;> rcases bit c5 h5 with rfl|rfl <;>
    rcases bit c7 h7 with rfl|rfl <;> rcases bit c8 h8 with rfl|rfl <;>
    rcases bit c9 h9 with rfl|rfl <;>
    simp_all [ninth,EightBulkPhaseNineBeforeThirteenPredecessors.PredecessorOptions]

private theorem one_formula (c : Nat) : 14+2*c+1=15+2*c := by omega

def PrefixProfile (r : Nat) (R : Nat → List Nat) (C : Nat → Nat)
    (P7 P8 : List Nat) : Prop :=
  ∃ P4 U5 U6 U7 U8 V9 : List Nat, ∃ c4 A B a : Nat,
    c4=exitCarry P4 (C 4) ∧ c4≤1 ∧
    wordAt r 4++R 4=P4++[9,17,1,3,3,9,9,1,11,4,10,10] ∧
    wordAt r 5++R 5=U5++[7+c4,9,4,6,12,18,10,3,6,5,2] ∧
    exitCarry U5 (C 5)=1 ∧ A=15+2*c4 ∧
    wordAt r 6++R 6=U6++[A,18,8,13,5,18,1,7,12,10,4] ∧
    wordAt r 7++R 7=U7++[A,17,12,9,14,10,8,10,4,5] ∧ P7=U7++[A,17] ∧
    B=2*A+exitCarry U7 (lowInAt r 7)-19 ∧ 9≤B ∧ B≤16 ∧
    P8=U8++[B,16] ∧ aligned U7 (lowInAt r 7) 1=[0]++U8 ∧
    a=ninth B (exitCarry U8 (lowInAt r 8)) ∧
    wordAt r 9++R 9=V9++[a,13,6,1,2,10,9,10,0,2] ∧
    EightBulkPhaseNineBeforeThirteenPredecessors.PredecessorOptions a (exitCarry V9 (lowInAt r 9)) ∧
    exitCarry (V9++[a]) (lowInAt r 9)=1


theorem phase3_nine_eighteen_carry_one
    (r : Nat) (R : Nat → List Nat) (C J : Nat → Nat)
    (hW : OpeningWindows (fun t => wordAt r t++R t) C J)
    (D P7 P8 Q21 : List Nat)
    (hrow3 : wordAt r 3++R 3=D++[9,18,10,1,1,9,14,10,5,2,5,5])
    (hzero3 : exitCarry D (C 3)=0)
    (hrow7 : wordAt r 7++R 7=P7++[12,9,14,10,8,10,4,5])
    (hcrop : aligned P7 (lowInAt r 7) 1=[0]++P8)
    (hrow8 : wordAt r 8++R 8=P8++[6,0,10,1,18,0,9,10,10])
    (hrow21 : wordAt r 21++R 21=Q21++[2,5])
    (hzero21 : exitCarry Q21 (lowInAt r 21)=0)
    (hsteps : ∀ t, 7≤t → t<27 →
      Accept (rightFrameAtCut r t) (wordAt r t++R t) (wordAt r (t+1)++R (t+1))) :
    PrefixProfile r R C P7 P8 := by
  let X : Nat → List Nat := fun t => wordAt r t++R t
  have hW' : OpeningWindows X C J := hW
  have h3 : X 3=D++[9,18,10,1,1,9,14,10,5,2,5,5] := hrow3
  obtain ⟨P4,hs3⟩ := odd_window_split D [9,18,10,1,1,9,14,10,5,2,5,5] (C 3) 2
  have h4 : X 4=P4++[9,17,1,3,3,9,9,1,11,4,10,10] := by
    have hw := hW'.window3
    rw [h3] at hw
    have hh := hs3.symm.trans hw
    rw [hzero3,image3] at hh
    have he : (P4++[9,17,1,3,3,9,9,1,11,4,10,10])++[4]=X 4++[4] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right he).symm
  let c4 := exitCarry P4 (C 4)
  have hc4 : c4≤1 := prefix_bound X C J hW' 4 (by decide)
    P4 [9,17,1,3,3,9,9,1,11,4,10,10] h4
  obtain ⟨U5,hs4⟩ := even_window_split P4 [17,1,3,3,9,9,1,11,4,10,10] 9
    (C 4) 0 4 (J 4)
  have h5 : X 5=U5++[7+c4,9,4,6,12,18,10,3,6,5,2] := by
    have hw := hW'.window4
    rw [h4] at hw
    have hh := hs4.symm.trans hw
    rw [image4 c4 hc4] at hh
    have he : (U5++[7+c4,9,4,6,12,18,10,3,6,5,2])++[5]=X 5++[5] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right he).symm
  let c5 := exitCarry U5 (C 5)
  have hc5 : c5≤1 := prefix_bound X C J hW' 5 (by decide)
    U5 [7+c4,9,4,6,12,18,10,3,6,5,2] h5
  obtain ⟨U6,hs5⟩ := odd_window_split U5 [7+c4,9,4,6,12,18,10,3,6,5,2] (C 5) 5
  let A := 14+2*c4+c5
  have hA := seventh_bounds c4 c5 hc4 hc5
  have h6 : X 6=U6++[A,18,8,13,5,18,1,7,12,10,4] := by
    have hw := hW'.window5
    rw [h5] at hw
    have hh := hs5.symm.trans hw
    rw [image5 c4 c5 hc4 hc5] at hh
    have he : (U6++[A,18,8,13,5,18,1,7,12,10,4])++[10]=X 6++[10] := by
      simpa only [A,List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right he).symm
  let c6 := exitCarry U6 (C 6)
  have hc6 : c6≤1 := prefix_bound X C J hW' 6 (by decide)
    U6 [A,18,8,13,5,18,1,7,12,10,4] h6
  obtain ⟨U7,hs6⟩ := even_window_split U6 [18,8,13,5,18,1,7,12,10,4] A
    (C 6) 1 0 (J 6)
  simp only [Nat.zero_add] at hs6
  have h7 : X 7=U7++[A,17,12,9,14,10,8,10,4,5] := by
    have hw := hW'.window6
    rw [h6] at hw
    have hh := hs6.symm.trans hw
    rw [image6 A c6 hA.1 hA.2 hc6] at hh
    have he : (U7++[A,17,12,9,14,10,8,10,4,5])++[5]=X 7++[5] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right he).symm
  have hP7 : P7=U7++[A,17] := by
    have hh : P7++[12,9,14,10,8,10,4,5]=(U7++[A,17])++[12,9,14,10,8,10,4,5] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hrow7.symm.trans h7
    exact List.append_cancel_right hh
  have h7edge := hsteps 7 (by decide) (by decide)
  let c7 := exitCarry U7 (lowInAt r 7)
  have hc7 : c7≤1 := exit_bound U7 (lowInAt r 7) (lowInAt_le r 7) (fun a ha => h7edge.1 a (by
    change a∈X 7
    rw [h7]
    exact List.mem_append_left _ ha))
  let B := 2*A+c7-19
  have hB := crop_bounds A c7 hA.1 hA.2 hc7
  have hcroppair : aligned U7 (lowInAt r 7) 1++[B,16]=[0]++P8 := by
    have hh := hcrop
    rw [hP7,crop_pair U7 (lowInAt r 7) A hA.1 hA.2 hc7] at hh
    exact hh
  have hBpos : 0<B := Nat.lt_of_lt_of_le (by decide : 0<9) hB.1
  obtain ⟨U8,hP8,hcropinner⟩ := strip_zero_two
    (aligned U7 (lowInAt r 7) 1) P8 B hBpos hcroppair
  have h8 : X 8=U8++[B,16,6,0,10,1,18,0,9,10,10] := by
    simpa only [hP8,List.append_assoc,List.cons_append,List.nil_append] using hrow8
  have h8edge := hsteps 8 (by decide) (by decide)
  have h8' : Accept (rightFrameAtCut r 8) (U8++[B,16,6,0,10,1,18,0,9,10,10])
      (wordAt r 9++R 9) := by
    rw [←h8]
    exact h8edge
  let c8 := exitCarry U8 (lowInAt r 8)
  have hc8 : c8≤1 := exit_bound U8 (lowInAt r 8) (lowInAt_le r 8)
    (fun a ha => h8'.1 a (List.mem_append_left _ ha))
  have hw8 := existingEightAfterCropWindow8 r
    (U8++[B,16,6,0,10,1,18,0,9,10,10]) (wordAt r 9++R 9) h8'
  obtain ⟨V9,hs8⟩ := even_window_split U8 [16,6,0,10,1,18,0,9,10,10] B
    (lowInAt r 8) 0 4 (highAAt r 8)
  let a := ninth B c8
  have ha := ninth_bounds B c8 hB.1 hB.2 hc8
  have h9 : wordAt r 9++R 9=V9++[a,13,6,1,2,10,9,10,0,2] := by
    have hh := hs8.symm.trans hw8
    rw [image8 B c8 hB.1 hB.2 hc8] at hh
    have he : (V9++[a,13,6,1,2,10,9,10,0,2])++[5]=(wordAt r 9++R 9)++[5] := by
      simpa only [a,List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right he).symm
  have h9edge := hsteps 9 (by decide) (by decide)
  let c9 := exitCarry V9 (lowInAt r 9)
  have hc9 : c9≤1 := exit_bound V9 (lowInAt r 9) (lowInAt_le r 9) (fun x hx => h9edge.1 x (by
    rw [h9]
    exact List.mem_append_left _ hx))
  have hs := EightBulkPhaseNineBeforeThirteenPredecessors.phase9_before_thirteen_predecessors
    r R V9 Q21 a ha.1 ha.2 h9 hrow21 hzero21
    (fun t ht htt => hsteps t (Nat.le_trans (by decide : 7≤9) ht) htt)
  have hc5one : c5=1 := select_carry c4 c5 c7 c8 c9 hc4 hc5 hc7 hc8 hc9 hs.1
  have hAone : A=15+2*c4 := by
    dsimp only [A]
    rw [hc5one]
    exact one_formula c4
  exact ⟨P4,U5,U6,U7,U8,V9,c4,A,B,a,rfl,hc4,h4,h5,hc5one,hAone,h6,h7,hP7,
    rfl,hB.1,hB.2,hP8,hcropinner,rfl,h9,hs.1,hs.2⟩

#print axioms phase3_nine_eighteen_carry_one
end NeutralNineCap.EightBulkPhaseThreeNineEighteenCarryOne
