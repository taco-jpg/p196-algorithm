import Lean.PrivateName
import P196.NeutralNineCap.EightBulkAfterSecondCrop
import P196.NeutralNineCap.EightBulkPhaseTwentyOneFivePredecessors

/-! Compare the genuine zero-profile predecessors from phase15 through21.
The original crop15 inlet depends on the extracted coefficient; all later
prefix carries refer to the same physical rows. -/
namespace NeutralNineCap.EightBulkPhaseFifteenLatePredecessors
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction N76LiteralBridge
open NeutralNineCap.EightBulkCuts NeutralNineCap.EightBulkWidth

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

macro "existingLateFifteenWindow16" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkAfterSecondCrop
    `NeutralNineCap.EightBulkAfterSecondCrop.window16))
macro "existingLateFifteenWindow17" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkAfterSecondCrop
    `NeutralNineCap.EightBulkAfterSecondCrop.window17))
macro "existingLateFifteenWindow18" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkAfterSecondCrop
    `NeutralNineCap.EightBulkAfterSecondCrop.window18))

def PredecessorOptions (s c : Nat) : Prop :=
  (s=4 ∧ c=0) ∨ (s=5 ∧ c=1) ∨ s=6 ∨
  (s=7 ∧ c=1) ∨ s=8 ∨ (s=9 ∧ c=0)

def PredecessorProfile (r : Nat) (R : Nat → List Nat) (P : List Nat) : Prop :=
  ∃ Q15 Q16 Q17 Q18 Q19 Q20 Q21 : List Nat, ∃ s h g f e d a : Nat,
    P=Q15++[s] ∧ PredecessorOptions s (exitCarry Q15 (lowInAt r 15)) ∧
    aligned Q15 (lowInAt r 15) ((s+1)/10)=[vPrevAt r 15]++Q16 ∧
    wordAt r 16++R 16=Q16++[h,9,2,9,10] ∧
    (h+exitCarry Q16 (lowInAt r 16))/10=1 ∧
    wordAt r 17++R 17=Q17++[g,12,12,0] ∧
    (g+exitCarry Q17 (lowInAt r 17))/10=0 ∧
    wordAt r 18++R 18=Q18++[f,5,5,1] ∧
    wordAt r 19++R 19=Q19++[e,10,6] ∧
    (e+exitCarry Q19 (lowInAt r 19))/10=1 ∧
    wordAt r 20++R 20=Q20++[d,1,13] ∧
    wordAt r 21++R 21=Q21++[a,5] ∧
    EightBulkPhaseTwentyOneFivePredecessors.PredecessorOptions
      a (exitCarry Q21 (lowInAt r 21))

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

private theorem prefix_nonempty (r : Nat) (Rs P : List Nat)
    (h : wordAt r 15++Rs=P++[9,11,4]) : P≠[] := by
  intro hp
  have hl := congrArg List.length h
  simp only [hp,List.length_append,List.length_cons,List.length_nil,
    wordAt_length,Nat.zero_add,Nat.add_zero,Nat.reduceAdd] at hl
  omega

private theorem aligned_extended (Q : List Nat) (s l : Nat)
    (hq : (s+exitCarry Q l)/10=0) :
    aligned (Q++[s,9,11,4]) l 0=
      aligned Q l ((s+1)/10)++[(s+exitCarry Q l)%10+(s+1)%10,9,2,9] := by
  rw [aligned_append]
  simp [NeutralRunInverse.aligned,digits,exitCarry,hq]

private theorem crop_length_impossible (n : Nat) (h : 5=1+(8+n)) : False := by omega

private theorem crop15_extended (r : Nat) (Q Rs : List Nat) (s : Nat)
    (h15 : Accept (rightFrameAtCut r 15) (Q++[s,9,11,4]) (wordAt r 16++Rs))
    (hq : (s+exitCarry Q (lowInAt r 15))/10=0) :
    ∃ Q16, wordAt r 16++Rs=
        Q16++[(s+exitCarry Q (lowInAt r 15))%10+(s+1)%10,9,2,9,10] ∧
      aligned Q (lowInAt r 15) ((s+1)/10)=[vPrevAt r 15]++Q16 := by
  have he : exitCarry (Q++[s,9,11,4]) (lowInAt r 15)=0 := by
    simp only [exit_append,exitCarry,hq,Nat.reduceAdd,Nat.reduceDiv]
  have hw := crop15_window r (Q++[s,9,11,4]) (wordAt r 16++Rs) h15
  rw [he,aligned_extended Q s (lowInAt r 15) hq] at hw
  simp only [Nat.add_zero,List.append_assoc,List.cons_append,List.nil_append] at hw
  obtain ⟨Q16,hX16⟩ : ∃ Q16, wordAt r 16++Rs=
      Q16++[(s+exitCarry Q (lowInAt r 15))%10+(s+1)%10,9,2,9,10] := by
    cases hp : aligned Q (lowInAt r 15) ((s+1)/10) with
    | nil =>
      have hl := congrArg List.length hw
      have hbad : 5=1+(8+Rs.length) := by
        simpa only [hp,List.length_append,List.length_cons,List.length_nil,
          wordAt_length,Nat.zero_add,Nat.add_zero,Nat.reduceAdd,Nat.add_comm] using hl
      exact False.elim (crop_length_impossible Rs.length hbad)
    | cons v Q16 =>
      have ht := congrArg List.tail hw
      refine ⟨Q16,?_⟩
      simpa only [hp,List.cons_append,List.nil_append,List.tail_cons] using ht.symm
  refine ⟨Q16,hX16,?_⟩
  have hh : aligned Q (lowInAt r 15) ((s+1)/10)++
        [(s+exitCarry Q (lowInAt r 15))%10+(s+1)%10,9,2,9,10]=
      ([vPrevAt r 15]++Q16)++
        [(s+exitCarry Q (lowInAt r 15))%10+(s+1)%10,9,2,9,10] := by
    rw [hX16] at hw
    simpa only [List.append_assoc] using hw
  exact List.append_cancel_right hh

private theorem image16_extended (h c : Nat) (hq : (h+c)/10=1) :
    evenTail [h,9,2,9,10] c 1 0=[h%10,12,12,0,2] := by
  simp [evenTail,digits,exitCarry,hq]

private theorem image17_extended (g c : Nat) (hq : (g+c)/10=0) :
    oddTail [g,12,12,0] c 2=[(g+c)%10+(g+1)%10,5,5,1,4] := by
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hq]

private theorem image18_extended (f c : Nat) (hf : f≤18) (hc : c≤1) :
    evenTail [f,5,5,1] c 0 4=[5+(f+c)/10+f%10,10,6,5] := by
  have hq : (f+c)/10≤1 := by omega
  have hd : (5+(f+c)/10)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm : (5+(f+c)/10)%10=5+(f+c)/10 := Nat.mod_eq_of_lt (by omega)
  simp [evenTail,digits,exitCarry,hd,hm]

private theorem fifth_upper (f c : Nat) (hf : f≤18) (hc : c≤1) :
    5+(f+c)/10+f%10≤15 := by
  have hq : (f+c)/10≤1 := by omega
  have hm : f%10<10 := Nat.mod_lt f (by decide)
  omega

private theorem image19_extended (e c : Nat) (hq : (e+c)/10=1) :
    oddTail [e,10,6] c 5=[(e+c)%10+(e+1)%10,1,13,10] := by
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hq]

private theorem image20_extended (d c : Nat) (hd : d≤18) (hc : c≤1) :
    evenTail [d,1,13] c 1 0=[1+(d+c)/10+d%10,5,5] := by
  have hq : (d+c)/10≤1 := by omega
  have hdiv : (1+(d+c)/10)/10=0 := Nat.div_eq_of_lt (by omega)
  have hmod : (1+(d+c)/10)%10=1+(d+c)/10 := Nat.mod_eq_of_lt (by omega)
  simp [evenTail,digits,exitCarry,hdiv,hmod]

private theorem sixth_inverse (d c : Nat) (hd : d≤18) (hc : c≤1)
    (h : 1+(d+c)/10+d%10=2 ∨ 1+(d+c)/10+d%10=4 ∨
      1+(d+c)/10+d%10=6) :
    d=1 ∨ d=3 ∨ d=5 ∨ d=10 ∨ d=12 ∨ d=14 := by
  by_cases hs : d≤8
  · have hdiv : (d+c)/10=0 := Nat.div_eq_of_lt (by omega)
    have hmod : d%10=d := Nat.mod_eq_of_lt (by omega)
    rw [hdiv,hmod] at h
    omega
  · by_cases hn : d=9
    · subst d
      rcases bit_options c hc with rfl|rfl <;>
        simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at h <;> omega
    · have hdiv : (d+c)/10=1 := by omega
      have hmod : d%10=d-10 := by omega
      rw [hdiv,hmod] at h
      omega

private theorem fifth_inverse (e c : Nat) (he : e≤15) (hc : c≤1)
    (hq : (e+c)/10=1)
    (h : (e+c)%10+(e+1)%10=1 ∨ (e+c)%10+(e+1)%10=3 ∨
      (e+c)%10+(e+1)%10=5 ∨ (e+c)%10+(e+1)%10=10 ∨
      (e+c)%10+(e+1)%10=12 ∨ (e+c)%10+(e+1)%10=14) :
    e=10 ∨ e=11 ∨ e=12 ∨ e=14 ∨ e=15 := by
  have hecases : e=9 ∨ e=10 ∨ e=11 ∨ e=12 ∨ e=13 ∨ e=14 ∨ e=15 := by omega
  rcases hecases with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals rcases bit_options c hc with rfl|rfl
  all_goals simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at h hq <;> omega

private theorem fourth_inverse (f c : Nat) (hf : f≤18) (hc : c≤1)
    (h : 5+(f+c)/10+f%10=10 ∨ 5+(f+c)/10+f%10=11 ∨
      5+(f+c)/10+f%10=12 ∨ 5+(f+c)/10+f%10=14 ∨
      5+(f+c)/10+f%10=15) :
    f=5 ∨ f=6 ∨ f=7 ∨ f=9 ∨ f=14 ∨ f=15 ∨ f=16 ∨ f=18 := by
  by_cases hs : f≤8
  · have hd : (f+c)/10=0 := Nat.div_eq_of_lt (by omega)
    have hm : f%10=f := Nat.mod_eq_of_lt (by omega)
    rw [hd,hm] at h
    omega
  · by_cases hn : f=9
    · exact Or.inr (Or.inr (Or.inr (Or.inl hn)))
    · have hd : (f+c)/10=1 := by omega
      have hm : f%10=f-10 := by omega
      rw [hd,hm] at h
      omega

private theorem third_inverse (g c : Nat) (hc : c≤1)
    (hq : (g+c)/10=0)
    (h : (g+c)%10+(g+1)%10=5 ∨ (g+c)%10+(g+1)%10=6 ∨
      (g+c)%10+(g+1)%10=7 ∨ (g+c)%10+(g+1)%10=9 ∨
      (g+c)%10+(g+1)%10=14 ∨ (g+c)%10+(g+1)%10=15 ∨
      (g+c)%10+(g+1)%10=16 ∨ (g+c)%10+(g+1)%10=18) :
    g=2 ∨ g=3 ∨ g=4 ∨ g=6 ∨ g=7 ∨ g=8 ∨ g=9 := by
  have hg : g+c<10 := by omega
  by_cases hn : g=9
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hn)))))
  · have hmod : (g+c)%10=g+c := Nat.mod_eq_of_lt hg
    have hr : (g+1)%10=g+1 := Nat.mod_eq_of_lt (by omega)
    rw [hmod,hr] at h
    omega

private theorem second_inverse (h c : Nat) (hh : h≤18) (hc : c≤1)
    (hq : (h+c)/10=1)
    (he : h%10=2 ∨ h%10=3 ∨ h%10=4 ∨ h%10=6 ∨ h%10=7 ∨ h%10=8 ∨ h%10=9) :
    h=9 ∨ h=12 ∨ h=13 ∨ h=14 ∨ h=16 ∨ h=17 ∨ h=18 := by
  by_cases hs : h<10
  · have hm : h%10=h := Nat.mod_eq_of_lt hs
    rw [hm] at he
    exact Or.inl (by omega)
  · have hm : h%10=h-10 := by omega
    rw [hm] at he
    omega

private theorem first_inverse (s c : Nat) (hc : c≤1)
    (hq : (s+c)/10=0)
    (h : (s+c)%10+(s+1)%10=9 ∨ (s+c)%10+(s+1)%10=12 ∨
      (s+c)%10+(s+1)%10=13 ∨ (s+c)%10+(s+1)%10=14 ∨
      (s+c)%10+(s+1)%10=16 ∨ (s+c)%10+(s+1)%10=17 ∨
      (s+c)%10+(s+1)%10=18) :
    PredecessorOptions s c := by
  have hs : s+c<10 := by omega
  by_cases hn : s=9
  · have hz : c=0 := by omega
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hn,hz⟩))))
  · have hm : (s+c)%10=s+c := Nat.mod_eq_of_lt hs
    have hr : (s+1)%10=s+1 := Nat.mod_eq_of_lt (by omega)
    rw [hm,hr] at h
    dsimp only [PredecessorOptions]
    omega

theorem phase15_zero_rows_predecessors
    (r : Nat) (R : Nat → List Nat) (P15 P16 P17 P19 P21 : List Nat)
    (h15 : wordAt r 15++R 15=P15++[9,11,4])
    (hc15 : exitCarry P15 (lowInAt r 15)=0)
    (h16 : wordAt r 16++R 16=P16++[9,2,9,10])
    (hc16 : exitCarry P16 (lowInAt r 16)=1)
    (h17 : wordAt r 17++R 17=P17++[12,12,0])
    (hc17 : exitCarry P17 (lowInAt r 17)=0)
    (h19 : wordAt r 19++R 19=P19++[10,6])
    (hc19 : exitCarry P19 (lowInAt r 19)=1)
    (h21 : wordAt r 21++R 21=P21++[5])
    (hc21 : exitCarry P21 (lowInAt r 21)=0)
    (hsteps : ∀ t, 15≤t → t<27 →
      Accept (rightFrameAtCut r t) (wordAt r t++R t) (wordAt r (t+1)++R (t+1))) :
    PredecessorProfile r R P15 := by
  have he15 := hsteps 15 (by decide) (by decide)
  have he16 := hsteps 16 (by decide) (by decide)
  have he17 := hsteps 17 (by decide) (by decide)
  have he18 := hsteps 18 (by decide) (by decide)
  have he19 := hsteps 19 (by decide) (by decide)
  have he20 := hsteps 20 (by decide) (by decide)
  have hn : P15≠[] := prefix_nonempty r (R 15) P15 h15
  let Q15 := P15.dropLast
  let s := P15.getLastD 0
  have hP15 : P15=Q15++[s] := (last_decomposition P15 hn).symm
  have hX15 : wordAt r 15++R 15=Q15++[s,9,11,4] := by
    rw [hP15] at h15
    simpa only [List.append_assoc,List.singleton_append] using h15
  have h15' : Accept (rightFrameAtCut r 15) (Q15++[s,9,11,4])
      (wordAt r 16++R 16) := by
    rw [←hX15]
    exact he15
  let c15 := exitCarry Q15 (lowInAt r 15)
  have hcb15 : c15≤1 := prefix_bound r 15 Q15 [s,9,11,4] (wordAt r 16++R 16) h15'
  have hqs : (s+c15)/10=0 := by
    rw [hP15,exit_append] at hc15
    exact hc15
  let H := (s+c15)%10+(s+1)%10
  obtain ⟨Q16,hX16,hcrop⟩ := crop15_extended r Q15 (R 16) s h15' hqs
  change wordAt r 16++R 16=Q16++[H,9,2,9,10] at hX16
  have hsame16 : P16=Q16++[H] := by
    have hh : P16++[9,2,9,10]=(Q16++[H])++[9,2,9,10] := by
      simpa only [List.append_assoc,List.singleton_append] using h16.symm.trans hX16
    exact List.append_cancel_right hh
  have h16' : Accept (rightFrameAtCut r 16) (Q16++[H,9,2,9,10])
      (wordAt r 17++R 17) := by
    rw [←hX16]
    exact he16
  have hH : H≤18 := h16'.1 H (by simp)
  let c16 := exitCarry Q16 (lowInAt r 16)
  have hcb16 : c16≤1 := prefix_bound r 16 Q16 [H,9,2,9,10]
    (wordAt r 17++R 17) h16'
  have hHreset : (H+c16)/10=1 := by
    rw [hsame16,exit_append] at hc16
    exact hc16
  let G := H%10
  have hw16 := existingLateFifteenWindow16 r (Q16++[H,9,2,9,10])
    (wordAt r 17++R 17) h16'
  obtain ⟨Q17,hQ17⟩ := even_window_split Q16 [9,2,9,10] H
    (lowInAt r 16) 1 0 (highAAt r 16)
  have hX17 : wordAt r 17++R 17=Q17++[G,12,12,0] := by
    have hh := hQ17.symm.trans (by simpa only [Nat.zero_add] using hw16)
    change Q17++evenTail [H,9,2,9,10] c16 1 0=(wordAt r 17++R 17)++[2] at hh
    rw [image16_extended H c16 hHreset] at hh
    have he : (Q17++[G,12,12,0])++[2]=(wordAt r 17++R 17)++[2] := by
      simpa only [G,List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right he).symm
  have hsame17 : P17=Q17++[G] := by
    have hh : P17++[12,12,0]=(Q17++[G])++[12,12,0] := by
      simpa only [List.append_assoc,List.singleton_append] using h17.symm.trans hX17
    exact List.append_cancel_right hh
  have h17' : Accept (rightFrameAtCut r 17) (Q17++[G,12,12,0])
      (wordAt r 18++R 18) := by
    rw [←hX17]
    exact he17
  let c17 := exitCarry Q17 (lowInAt r 17)
  have hcb17 : c17≤1 := prefix_bound r 17 Q17 [G,12,12,0]
    (wordAt r 18++R 18) h17'
  have hGreset : (G+c17)/10=0 := by
    rw [hsame17,exit_append] at hc17
    exact hc17
  let F := (G+c17)%10+(G+1)%10
  have hw17 := existingLateFifteenWindow17 r (Q17++[G,12,12,0])
    (wordAt r 18++R 18) h17'
  obtain ⟨Q18,hQ18⟩ := odd_window_split Q17 [G,12,12,0] (lowInAt r 17) 2
  have hX18 : wordAt r 18++R 18=Q18++[F,5,5,1] := by
    have hh := hQ18.symm.trans hw17
    change Q18++oddTail [G,12,12,0] c17 2=(wordAt r 18++R 18)++[4] at hh
    rw [image17_extended G c17 hGreset] at hh
    have he : (Q18++[F,5,5,1])++[4]=(wordAt r 18++R 18)++[4] := by
      simpa only [F,List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right he).symm
  have h18' : Accept (rightFrameAtCut r 18) (Q18++[F,5,5,1])
      (wordAt r 19++R 19) := by
    rw [←hX18]
    exact he18
  have hF : F≤18 := h18'.1 F (by simp)
  let c18 := exitCarry Q18 (lowInAt r 18)
  have hcb18 : c18≤1 := prefix_bound r 18 Q18 [F,5,5,1] (wordAt r 19++R 19) h18'
  let E := 5+(F+c18)/10+F%10
  have hE : E≤15 := fifth_upper F c18 hF hcb18
  have hw18 := existingLateFifteenWindow18 r (Q18++[F,5,5,1])
    (wordAt r 19++R 19) h18'
  obtain ⟨Q19,hQ19⟩ := even_window_split Q18 [5,5,1] F
    (lowInAt r 18) 0 4 (highAAt r 18)
  have hX19 : wordAt r 19++R 19=Q19++[E,10,6] := by
    have hh := hQ19.symm.trans hw18
    change Q19++evenTail [F,5,5,1] c18 0 4=(wordAt r 19++R 19)++[5] at hh
    rw [image18_extended F c18 hF hcb18] at hh
    have he : (Q19++[E,10,6])++[5]=(wordAt r 19++R 19)++[5] := by
      simpa only [E,List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right he).symm
  have hsame19 : P19=Q19++[E] := by
    have hh : P19++[10,6]=(Q19++[E])++[10,6] := by
      simpa only [List.append_assoc,List.singleton_append] using h19.symm.trans hX19
    exact List.append_cancel_right hh
  have h19' : Accept (rightFrameAtCut r 19) (Q19++[E,10,6])
      (wordAt r 20++R 20) := by
    rw [←hX19]
    exact he19
  let c19 := exitCarry Q19 (lowInAt r 19)
  have hcb19 : c19≤1 := prefix_bound r 19 Q19 [E,10,6] (wordAt r 20++R 20) h19'
  have hEreset : (E+c19)/10=1 := by
    rw [hsame19,exit_append] at hc19
    exact hc19
  let D := (E+c19)%10+(E+1)%10
  have hw19 := window19 r (Q19++[E,10,6]) (wordAt r 20++R 20) h19'
  obtain ⟨Q20,hQ20⟩ := odd_window_split Q19 [E,10,6] (lowInAt r 19) 5
  have hX20 : wordAt r 20++R 20=Q20++[D,1,13] := by
    have hh := hQ20.symm.trans hw19
    change Q20++oddTail [E,10,6] c19 5=(wordAt r 20++R 20)++[10] at hh
    rw [image19_extended E c19 hEreset] at hh
    have he : (Q20++[D,1,13])++[10]=(wordAt r 20++R 20)++[10] := by
      simpa only [D,List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right he).symm
  have h20' : Accept (rightFrameAtCut r 20) (Q20++[D,1,13])
      (wordAt r 21++R 21) := by
    rw [←hX20]
    exact he20
  have hD : D≤18 := h20'.1 D (by simp)
  let c20 := exitCarry Q20 (lowInAt r 20)
  have hcb20 : c20≤1 := prefix_bound r 20 Q20 [D,1,13] (wordAt r 21++R 21) h20'
  let A := 1+(D+c20)/10+D%10
  have hw20 := window20 r (Q20++[D,1,13]) (wordAt r 21++R 21) h20'
  obtain ⟨Q21,hQ21⟩ := even_window_split Q20 [1,13] D
    (lowInAt r 20) 1 0 (highAAt r 20)
  have hX21 : wordAt r 21++R 21=Q21++[A,5] := by
    have hh := hQ21.symm.trans (by simpa only [Nat.zero_add] using hw20)
    change Q21++evenTail [D,1,13] c20 1 0=(wordAt r 21++R 21)++[5] at hh
    rw [image20_extended D c20 hD hcb20] at hh
    have he : (Q21++[A,5])++[5]=(wordAt r 21++R 21)++[5] := by
      simpa only [A,List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right he).symm
  have hsame21 : P21=Q21++[A] := by
    have hh : P21++[5]=(Q21++[A])++[5] := by
      simpa only [List.append_assoc,List.singleton_append] using h21.symm.trans hX21
    exact List.append_cancel_right hh
  obtain ⟨Qfuture,_P25,_P26,a,hfuture,hoptions,_h25,_hc25,_h26⟩ :=
    EightBulkPhaseTwentyOneFivePredecessors.phase21_five_predecessors r R P21 h21 hc21
      (fun t htlo hthi => hsteps t (Nat.le_trans (by decide : 15≤21) htlo) hthi)
  have hlast : A=a := last_cell_eq Q21 Qfuture A a (hsame21.symm.trans hfuture)
  have hQsame : Q21=Qfuture := by
    have hh := hsame21.symm.trans hfuture
    rw [hlast] at hh
    exact List.append_cancel_right hh
  have hAoptions : EightBulkPhaseTwentyOneFivePredecessors.PredecessorOptions
      A (exitCarry Q21 (lowInAt r 21)) := by
    simpa only [hQsame,hlast] using hoptions
  have hAvalues : A=2 ∨ A=4 ∨ A=6 :=
    hAoptions.elim (fun hh => Or.inl hh.1)
      (fun hh => hh.elim (fun hh => Or.inr (Or.inl hh.1))
        (fun hh => Or.inr (Or.inr hh.1)))
  have hDchoices := sixth_inverse D c20 hD hcb20 hAvalues
  have hEchoices := fifth_inverse E c19 hE hcb19 hEreset hDchoices
  have hFchoices := fourth_inverse F c18 hF hcb18 hEchoices
  have hGchoices := third_inverse G c17 hcb17 hGreset hFchoices
  have hHchoices := second_inverse H c16 hH hcb16 hHreset hGchoices
  have hschoices := first_inverse s c15 hcb15 hqs hHchoices
  exact ⟨Q15,Q16,Q17,Q18,Q19,Q20,Q21,s,H,G,F,E,D,A,hP15,hschoices,hcrop,
    hX16,hHreset,hX17,hGreset,hX18,hX19,hEreset,hX20,hX21,hAoptions⟩

#print axioms phase15_zero_rows_predecessors
end NeutralNineCap.EightBulkPhaseFifteenLatePredecessors
