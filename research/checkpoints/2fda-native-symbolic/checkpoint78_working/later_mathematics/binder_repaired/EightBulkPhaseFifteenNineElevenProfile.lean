import Lean.PrivateName
import P196.NeutralNineCap.EightBulkAfterSecondCrop
import P196.NeutralNineCap.EightBulkPhaseTwentyOneTerminal
import P196.N228RootSuffixObstruction.Bridge

/-! Propagate the actual phase15 [9,11,4] zero-prefix branch through
the original crop15 and the original even crop22. The two resulting
prefix carries are retained with the exact cropped-prefix identity. -/
namespace NeutralNineCap.EightBulkPhaseFifteenNineElevenProfile
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction N76LiteralBridge
open NeutralNineCap.EightBulkCuts NeutralNineCap.EightBulkWidth
open NeutralNineCap.EightBulkPhaseTwentyOneTerminal

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

macro "existingNineElevenWindow16" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkAfterSecondCrop
    `NeutralNineCap.EightBulkAfterSecondCrop.window16))
macro "existingNineElevenWindow17" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkAfterSecondCrop
    `NeutralNineCap.EightBulkAfterSecondCrop.window17))
macro "existingNineElevenWindow18" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkAfterSecondCrop
    `NeutralNineCap.EightBulkAfterSecondCrop.window18))

def LateProfile (r : Nat) (R : Nat → List Nat) (P : List Nat) : Prop :=
  ∃ P16 P17 P18 P19 P20 P21 : List Nat, ∃ b : Nat,
    b≤1 ∧
    aligned P (lowInAt r 15) 1=[vPrevAt r 15]++P16 ∧
    wordAt r 16++R 16=P16++[9,2,9,10] ∧
    exitCarry P16 (lowInAt r 16)=1 ∧
    wordAt r 17++R 17=P17++[12,12,0] ∧
    exitCarry P17 (lowInAt r 17)=b ∧
    wordAt r 18++R 18=P18++[5+b,5,1] ∧
    wordAt r 19++R 19=P19++[10+b,6] ∧
    exitCarry P19 (lowInAt r 19)=1 ∧
    wordAt r 20++R 20=P20++[1+2*b,13] ∧
    wordAt r 21++R 21=P21++[5+2*b] ∧
    exitCarry P21 (lowInAt r 21)=0

private theorem bit_options (c : Nat) (hc : c≤1) : c=0 ∨ c=1 := by omega

private theorem last_cell_eq (P Q : List Nat) (a b : Nat)
    (h : P++[a]=Q++[b]) : a=b := by
  have hh := congrArg (fun L : List Nat => L.getLastD 0) h
  simpa only [List.getLastD_concat] using hh

private theorem prefix_bound (r t : Nat) (P S X : List Nat)
    (h : Accept (rightFrameAtCut r t) (P++S) X) :
    exitCarry P (lowInAt r t)≤1 :=
  exit_bound P (lowInAt r t) (lowInAt_le r t)
    (fun a ha => h.1 a (List.mem_append_left S ha))

private def frame19 (l : Nat) : PeriodicCapGluing.CapFrame :=
  ⟨l,0,0,[5],[],[5],true,true,[6],[],[5],true,true,[],[10]⟩

private def frame20 (l j : Nat) : PeriodicCapGluing.CapFrame :=
  ⟨l,1,0,[0],[j],[],true,true,[1],[j],[],true,true,[],[5]⟩

private theorem window19 (r : Nat) (X Z : List Nat)
    (h : Accept (rightFrameAtCut r 19) X Z) :
    window X (lowInAt r 19) 0 [5+exitCarry X (lowInAt r 19)] [] [5]=Z++[10] := by
  change Accept (frame19 (lowInAt r 19)) X Z at h
  have hb := exit_bound X (lowInAt r 19) (lowInAt_le r 19) h.1
  rcases bit_options (exitCarry X (lowInAt r 19)) hb with he|he
  all_goals simpa [frameWindow,frame19,he] using h.2.2.1

private theorem window20 (r : Nat) (X Z : List Nat)
    (h : Accept (rightFrameAtCut r 20) X Z) :
    window X (lowInAt r 20) 1 [exitCarry X (lowInAt r 20)]
      [highAAt r 20] []=Z++[5] := by
  change Accept (frame20 (lowInAt r 20) (highAAt r 20)) X Z at h
  have hb := exit_bound X (lowInAt r 20) (lowInAt_le r 20) h.1
  rcases bit_options (exitCarry X (lowInAt r 20)) hb with he|he
  all_goals simpa [frameWindow,frame20,he] using h.2.2.1

private def crop15Frame (l v : Nat) : PeriodicCapGluing.CapFrame :=
  ⟨l,0,1,[5],[],[5],true,true,[6],[],[5],true,true,[v],[]⟩

private theorem crop15_window (r : Nat) (X Z : List Nat)
    (h : Accept (rightFrameAtCut r 15) X Z) :
    aligned X (lowInAt r 15) 0++[10+exitCarry X (lowInAt r 15)]=
      [vPrevAt r 15]++Z := by
  change Accept (crop15Frame (lowInAt r 15) (vPrevAt r 15)) X Z at h
  have hb := exit_bound X (lowInAt r 15) (lowInAt_le r 15) h.1
  have he : exitCarry X (lowInAt r 15)=0 ∨ exitCarry X (lowInAt r 15)=1 := by omega
  have hw : window X (lowInAt r 15) 0 [5+exitCarry X (lowInAt r 15)] [] [5]=
      [vPrevAt r 15]++Z := by
    rcases he with he|he
    all_goals simpa [frameWindow,crop15Frame,he] using h.2.2.1
  rw [odd_window] at hw
  have hs : (5+exitCarry X (lowInAt r 15))+5=10+exitCarry X (lowInAt r 15) := by omega
  simpa only [List.zipWith_cons_cons,List.zipWith_nil_left,hs] using hw

private theorem fifth_border (q : Nat) (h : 4+q=5) : q=1 := by omega

private theorem aligned_nine_eleven (P : List Nat) (l : Nat)
    (hzero : exitCarry P l=0) :
    aligned (P++[9,11,4]) l 0=aligned P l 1++[9,2,9] := by
  rw [aligned_append]
  simp [NeutralRunInverse.aligned,digits,exitCarry,hzero]

private theorem crop_length_impossible (n : Nat) (h : 4=1+(8+n)) : False := by omega

private theorem crop_nine_eleven_image (r : Nat) (P R16 : List Nat)
    (h15 : Accept (rightFrameAtCut r 15) (P++[9,11,4]) (wordAt r 16++R16))
    (hzero : exitCarry P (lowInAt r 15)=0) :
    ∃ P16, wordAt r 16++R16=P16++[9,2,9,10] ∧
      aligned P (lowInAt r 15) 1=[vPrevAt r 15]++P16 := by
  have he : exitCarry (P++[9,11,4]) (lowInAt r 15)=0 := by
    simp only [exit_append,exitCarry,hzero,Nat.reduceAdd,Nat.reduceDiv]
  have hw := crop15_window r (P++[9,11,4]) (wordAt r 16++R16) h15
  rw [he,aligned_nine_eleven P (lowInAt r 15) hzero] at hw
  simp only [Nat.add_zero,List.append_assoc,List.cons_append,List.nil_append] at hw
  obtain ⟨P16,hX16⟩ : ∃ P16, wordAt r 16++R16=P16++[9,2,9,10] := by
    cases hp : aligned P (lowInAt r 15) 1 with
    | nil =>
      have hl := congrArg List.length hw
      have hbad : 4=1+(8+R16.length) := by
        simpa only [hp,List.length_append,List.length_cons,List.length_nil,
          wordAt_length,Nat.zero_add,Nat.add_zero,Nat.reduceAdd] using hl
      exact False.elim (crop_length_impossible R16.length hbad)
    | cons v P16 =>
      have ht := congrArg List.tail hw
      refine ⟨P16,?_⟩
      simpa only [hp,List.cons_append,List.nil_append,List.tail_cons] using ht.symm
  refine ⟨P16,hX16,?_⟩
  have hh : aligned P (lowInAt r 15) 1++[9,2,9,10]=
      ([vPrevAt r 15]++P16)++[9,2,9,10] := by
    rw [hX16] at hw
    simpa only [List.append_assoc] using hw
  exact List.append_cancel_right hh

private theorem image16 (c : Nat) (hc : c≤1) :
    evenTail [9,2,9,10] c 1 0=[11+c,12,0,2] := by
  rcases bit_options c hc with rfl|rfl <;>
    simp [evenTail,digits,exitCarry]

private theorem image17 (x c : Nat) (hx : x≤1) (hc : c≤1) :
    oddTail [11+x,12,0] c 2=[3+2*x+c,5,1,4] := by
  rcases bit_options x hx with rfl|rfl
  all_goals rcases bit_options c hc with rfl|rfl <;>
    simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry]

private theorem third_bounds (x c : Nat) (hx : x≤1) (hc : c≤1) :
    3≤3+2*x+c ∧ 3+2*x+c≤6 := by omega

private theorem image18 (b c : Nat) (hb : b≤6) (hc : c≤1) :
    evenTail [b,5,1] c 0 4=[5+b,6,5] := by
  have hd : (b+c)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm : b%10=b := Nat.mod_eq_of_lt (by omega)
  simp [evenTail,digits,exitCarry,hd,hm]

private theorem fourth_bounds (b : Nat) (hb0 : 3≤b) (hb1 : b≤6) :
    8≤5+b ∧ 5+b≤11 := by omega

private theorem image19_two (d c : Nat) (hd : d≤11) (hc : c≤1) :
    oddTail [d,6] c 5=
      [(d+c)%10+d%10,12+(d+c)/10,10] := by
  have hq : (d+c)/10≤1 := by omega
  have hdiv : (6+(d+c)/10)/10=0 := Nat.div_eq_of_lt (by omega)
  have hmod : (6+(d+c)/10)%10=6+(d+c)/10 := Nat.mod_eq_of_lt (by omega)
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hdiv,hmod,
    Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

private theorem quotient_bound (d c : Nat) (hd : d≤11) (hc : c≤1) :
    (d+c)/10≤1 := by omega

private theorem image20_two (e q c : Nat) (he : e≤18) (hq : q≤1) (hc : c≤1) :
    evenTail [e,12+q] c 1 0=
      [2+q+(e+c)/10+(e+1)%10,4+q] := by
  have hk : (e+c)/10≤1 := by omega
  have hd : (12+q+(e+c)/10)/10=1 := by omega
  have hm : (12+q+(e+c)/10)%10=2+q+(e+c)/10 := by omega
  have hrdiv : (12+q+1)/10=1 := by omega
  have hrmod : (12+q+1)%10=3+q := by omega
  simp [evenTail,digits,exitCarry,hd,hm,hrdiv,hrmod,
    Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

private theorem terminal_select (d c e z : Nat)
    (hd0 : 8≤d) (hd1 : d≤11) (hc : c≤1) (he : e≤1)
    (hq : (d+c)/10=1)
    (ho : TerminalOptions
      (3+(((d+c)%10+d%10)+e)/10+(((d+c)%10+d%10)+1)%10) z) :
    (d=10 ∧ c=1 ∧ z=0) ∨ (d=11 ∧ c=1 ∧ z=0) := by
  have hd : d=8 ∨ d=9 ∨ d=10 ∨ d=11 := by omega
  rcases hd with rfl|rfl|rfl|rfl
  all_goals rcases bit_options c hc with rfl|rfl
  all_goals rcases bit_options e he with rfl|rfl
  all_goals
    simp only [TerminalOptions,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at ho hq <;> omega

private theorem coefficient_add (x b : Nat) :
    5+(3+2*x+b)=8+2*x+b := by omega

private theorem first_carry_select (x b : Nat) (hx : x≤1) (hb : b≤1)
    (h : 8+2*x+b=10 ∨ 8+2*x+b=11) : x=1 := by omega

private theorem selected_coefficient (b : Nat) :
    5+(3+2*1+b)=10+b := by omega

private theorem selected_middle (b : Nat) : 3+2*1+b=5+b := by omega

private theorem selected_image (b : Nat) (hb : b≤1) :
    (10+b+1)%10+(10+b)%10=1+2*b := by
  rcases bit_options b hb with rfl|rfl <;> decide

private theorem selected_terminal (b c : Nat) (hb : b≤1) (hc : c≤1) :
    3+(1+2*b+c)/10+(1+2*b+1)%10=5+2*b := by
  rcases bit_options b hb with rfl|rfl
  all_goals rcases bit_options c hc with rfl|rfl <;> decide

/-- The actual phase15 suffix [9,11,4] with zero prefix carry has a
correlated later profile. The real crop15 prefix is retained explicitly. -/
theorem phase15_nine_eleven_profile
    (r : Nat) (R : Nat → List Nat) (P : List Nat)
    (hroot : wordAt r 15++R 15=P++[9,11,4])
    (hzero : exitCarry P (lowInAt r 15)=0)
    (hsteps : ∀ t, 15≤t → t<25 →
      Accept (rightFrameAtCut r t) (wordAt r t++R t) (wordAt r (t+1)++R (t+1))) :
    LateProfile r R P := by
  have h15 := hsteps 15 (by decide) (by decide)
  have h16 := hsteps 16 (by decide) (by decide)
  have h17 := hsteps 17 (by decide) (by decide)
  have h18 := hsteps 18 (by decide) (by decide)
  have h19 := hsteps 19 (by decide) (by decide)
  have h20 := hsteps 20 (by decide) (by decide)
  have h15' : Accept (rightFrameAtCut r 15) (P++[9,11,4]) (wordAt r 16++R 16) := by
    rw [←hroot]
    exact h15
  obtain ⟨P16,hX16,hprefix16⟩ := crop_nine_eleven_image r P (R 16) h15' hzero
  have h16' : Accept (rightFrameAtCut r 16) (P16++[9,2,9,10])
      (wordAt r 17++R 17) := by
    rw [←hX16]
    exact h16
  let c16 := exitCarry P16 (lowInAt r 16)
  have hc16 : c16≤1 := prefix_bound r 16 P16 [9,2,9,10] (wordAt r 17++R 17) h16'
  have hw16 := existingNineElevenWindow16 r (P16++[9,2,9,10])
    (wordAt r 17++R 17) h16'
  obtain ⟨P17,hP17⟩ := even_window_split P16 [2,9,10] 9
    (lowInAt r 16) 1 0 (highAAt r 16)
  have hX17 : wordAt r 17++R 17=P17++[11+c16,12,0] := by
    have hh := hP17.symm.trans (by simpa only [Nat.zero_add] using hw16)
    change P17++evenTail [9,2,9,10] c16 1 0=(wordAt r 17++R 17)++[2] at hh
    rw [image16 c16 hc16] at hh
    have he : (P17++[11+c16,12,0])++[2]=(wordAt r 17++R 17)++[2] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right he).symm
  have h17' : Accept (rightFrameAtCut r 17) (P17++[11+c16,12,0])
      (wordAt r 18++R 18) := by
    rw [←hX17]
    exact h17
  let c17 := exitCarry P17 (lowInAt r 17)
  have hc17 : c17≤1 := prefix_bound r 17 P17 [11+c16,12,0] (wordAt r 18++R 18) h17'
  let B := 3+2*c16+c17
  have hBbounds : 3≤B ∧ B≤6 := third_bounds c16 c17 hc16 hc17
  have hw17 := existingNineElevenWindow17 r (P17++[11+c16,12,0])
    (wordAt r 18++R 18) h17'
  obtain ⟨P18,hP18⟩ := odd_window_split P17 [11+c16,12,0] (lowInAt r 17) 2
  have hX18 : wordAt r 18++R 18=P18++[B,5,1] := by
    have hh := hP18.symm.trans hw17
    change P18++oddTail [11+c16,12,0] c17 2=(wordAt r 18++R 18)++[4] at hh
    rw [image17 c16 c17 hc16 hc17] at hh
    have he : (P18++[B,5,1])++[4]=(wordAt r 18++R 18)++[4] := by
      simpa only [B,List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right he).symm
  have h18' : Accept (rightFrameAtCut r 18) (P18++[B,5,1])
      (wordAt r 19++R 19) := by
    rw [←hX18]
    exact h18
  let c18 := exitCarry P18 (lowInAt r 18)
  have hc18 : c18≤1 := prefix_bound r 18 P18 [B,5,1] (wordAt r 19++R 19) h18'
  let D := 5+B
  have hDbounds : 8≤D ∧ D≤11 := fourth_bounds B hBbounds.1 hBbounds.2
  have hw18 := existingNineElevenWindow18 r (P18++[B,5,1])
    (wordAt r 19++R 19) h18'
  obtain ⟨P19,hP19⟩ := even_window_split P18 [5,1] B
    (lowInAt r 18) 0 4 (highAAt r 18)
  have hX19 : wordAt r 19++R 19=P19++[D,6] := by
    have hh := hP19.symm.trans hw18
    change P19++evenTail [B,5,1] c18 0 4=(wordAt r 19++R 19)++[5] at hh
    rw [image18 B c18 hBbounds.2 hc18] at hh
    have he : (P19++[D,6])++[5]=(wordAt r 19++R 19)++[5] := by
      simpa only [D,List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right he).symm
  have h19' : Accept (rightFrameAtCut r 19) (P19++[D,6]) (wordAt r 20++R 20) := by
    rw [←hX19]
    exact h19
  let c19 := exitCarry P19 (lowInAt r 19)
  have hc19 : c19≤1 := prefix_bound r 19 P19 [D,6] (wordAt r 20++R 20) h19'
  let E := (D+c19)%10+D%10
  let q := (D+c19)/10
  have hq : q≤1 := quotient_bound D c19 hDbounds.2 hc19
  have hw19 := window19 r (P19++[D,6]) (wordAt r 20++R 20) h19'
  obtain ⟨P20,hP20⟩ := odd_window_split P19 [D,6] (lowInAt r 19) 5
  have hX20 : wordAt r 20++R 20=P20++[E,12+q] := by
    have hh := hP20.symm.trans hw19
    change P20++oddTail [D,6] c19 5=(wordAt r 20++R 20)++[10] at hh
    rw [image19_two D c19 hDbounds.2 hc19] at hh
    have he : (P20++[E,12+q])++[10]=(wordAt r 20++R 20)++[10] := by
      simpa only [E,q,List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right he).symm
  have h20' : Accept (rightFrameAtCut r 20) (P20++[E,12+q])
      (wordAt r 21++R 21) := by
    rw [←hX20]
    exact h20
  let c20 := exitCarry P20 (lowInAt r 20)
  have hc20 : c20≤1 := prefix_bound r 20 P20 [E,12+q] (wordAt r 21++R 21) h20'
  have hE : E≤18 := h20'.1 E (by simp)
  have hw20 := window20 r (P20++[E,12+q]) (wordAt r 21++R 21) h20'
  obtain ⟨P21,hP21⟩ := even_window_split P20 [12+q] E
    (lowInAt r 20) 1 0 (highAAt r 20)
  have he20 : P21++[2+q+(E+c20)/10+(E+1)%10,4+q]=
      (wordAt r 21++R 21)++[5] := by
    have hh := hP21.symm.trans (by simpa only [Nat.zero_add] using hw20)
    change P21++evenTail [E,12+q] c20 1 0=(wordAt r 21++R 21)++[5] at hh
    rw [image20_two E q c20 hE hq hc20] at hh
    exact hh
  have hborder20 : 4+q=5 :=
    last_cell_eq (P21++[2+q+(E+c20)/10+(E+1)%10]) (wordAt r 21++R 21) (4+q) 5 (by
      simpa only [List.append_assoc,List.singleton_append] using he20)
  have hq1 : q=1 := fifth_border q hborder20
  let F := 3+(E+c20)/10+(E+1)%10
  have hX21 : wordAt r 21++R 21=P21++[F] := by
    have hh : (P21++[F])++[5]=(wordAt r 21++R 21)++[5] := by
      simpa only [hq1,F,Nat.reduceAdd,List.append_assoc,List.singleton_append] using he20
    exact (List.append_cancel_right hh).symm
  have hterminal := phase21_terminal_options r R P21 F hX21
    (fun t htlo hthi => hsteps t (Nat.le_trans (by decide : 15≤21) htlo) hthi)
  have hselected := terminal_select D c19 c20 (exitCarry P21 (lowInAt r 21))
    hDbounds.1 hDbounds.2 hc19 hc20 hq1 hterminal
  have hDchoices : D=10 ∨ D=11 :=
    hselected.elim (fun hh => Or.inl hh.1) (fun hh => Or.inr hh.1)
  have hc19one : c19=1 := hselected.elim (fun hh => hh.2.1) (fun hh => hh.2.1)
  have hc21zero : exitCarry P21 (lowInAt r 21)=0 :=
    hselected.elim (fun hh => hh.2.2) (fun hh => hh.2.2)
  have hDformula : D=8+2*c16+c17 := coefficient_add c16 c17
  have hcalc : 8+2*c16+c17=10 ∨ 8+2*c16+c17=11 := by
    rw [←hDformula]
    exact hDchoices
  have hc16one : c16=1 := first_carry_select c16 c17 hc16 hc17 hcalc
  have hBvalue : B=5+c17 := by
    dsimp only [B]
    rw [hc16one]
    exact selected_middle c17
  have hDvalue : D=10+c17 := by
    dsimp only [D,B]
    rw [hc16one]
    exact selected_coefficient c17
  have hEvalue : E=1+2*c17 := by
    dsimp only [E]
    rw [hDvalue,hc19one]
    exact selected_image c17 hc17
  have hFvalue : F=5+2*c17 := by
    dsimp only [F]
    rw [hEvalue]
    exact selected_terminal c17 c20 hc17 hc20
  refine ⟨P16,P17,P18,P19,P20,P21,c17,hc17,hprefix16,hX16,hc16one,?_,rfl,
    ?_,?_,hc19one,?_,?_,hc21zero⟩
  · simpa only [hc16one,Nat.reduceAdd] using hX17
  · simpa only [hBvalue] using hX18
  · simpa only [hDvalue] using hX19
  · simpa only [hEvalue,hq1,Nat.reduceAdd] using hX20
  · simpa only [hFvalue] using hX21

#print axioms phase15_nine_eleven_profile
end NeutralNineCap.EightBulkPhaseFifteenNineElevenProfile
