import P196.NeutralNineCap.EightBulkWidth
import P196.N228RootSuffixObstruction.Bridge

/-! Necessary terminal options at the actual phase21 window.
The intervening phase22 step is its genuine even crop, with its
original left boundary retained. No earlier clock is substituted. -/
namespace NeutralNineCap.EightBulkPhaseTwentyOneTerminal
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction N76LiteralBridge
open NeutralNineCap.EightBulkCuts NeutralNineCap.EightBulkWidth

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

def TerminalOptions (a c : Nat) : Prop :=
  (a=0 ∧ c=1) ∨ (a=2 ∧ c=1) ∨ (a=5 ∧ c=0) ∨ (a=7 ∧ c=0)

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

private theorem image19 (a c : Nat) :
    oddTail [a] c 5=[(a+c)%10+a%10,10+(a+c)/10] := by
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry]

private theorem image20 (a c : Nat) :
    evenTail [a] c 1 0=[(a+c)/10+(a+1)%10] := by
  simp [evenTail,digits,exitCarry]

private theorem tenth_border (q : Nat) (h : 10+q=10) : q=0 := by omega

private theorem zero_reset_sum (a c : Nat) (hq : (a+c)/10=0) :
    (a+c)%10+a%10=2*a+c := by
  have hs : a+c<10 := by omega
  have ha : a<10 := by omega
  rw [Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt ha]
  omega

private theorem twentieth_options (a c : Nat) (ha : a≤18) (hc : c≤1)
    (h : (a+c)/10+(a+1)%10=5) : a=4 ∨ a=13 := by
  by_cases hs : a≤8
  · have hd : (a+c)/10=0 := Nat.div_eq_of_lt (by omega)
    have hm : (a+1)%10=a+1 := Nat.mod_eq_of_lt (by omega)
    rw [hd,hm] at h
    exact Or.inl (by omega)
  · by_cases hn : a=9
    · subst a
      rcases bit_options c hc with rfl|rfl <;>
        simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at h <;> omega
    · have hd : (a+c)/10=1 := by omega
      have hm : (a+1)%10=a-9 := by omega
      rw [hd,hm] at h
      exact Or.inr (by omega)

private theorem nineteenth_options (a c : Nat) (hc : c≤1)
    (h : 2*a+c=4 ∨ 2*a+c=13) :
    (a=2 ∧ c=0) ∨ (a=6 ∧ c=1) := by
  rcases h with h4|h13
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

private def oddFiveFrame (l : Nat) : PeriodicCapGluing.CapFrame :=
  ⟨l,0,0,[5],[],[5],true,true,[6],[],[5],true,true,[],[10]⟩

private def evenFiveFrame (l j : Nat) : PeriodicCapGluing.CapFrame :=
  ⟨l,1,0,[0],[j],[],true,true,[1],[j],[],true,true,[],[5]⟩

private def evenCropFrame (l j v : Nat) : PeriodicCapGluing.CapFrame :=
  ⟨l,1,1,[0],[j],[],true,true,[1],[j],[],true,true,[v],[]⟩

private theorem odd_five_window (l : Nat) (X Z : List Nat)
    (hl : l≤1) (h : Accept (oddFiveFrame l) X Z) :
    window X l 0 [5+exitCarry X l] [] [5]=Z++[10] := by
  have hb := exit_bound X l hl h.1
  rcases bit_options (exitCarry X l) hb with he|he
  all_goals simpa [frameWindow,oddFiveFrame,he] using h.2.2.1

private theorem window21 (r : Nat) (X Z : List Nat)
    (h : Accept (rightFrameAtCut r 21) X Z) :
    window X (lowInAt r 21) 0 [5+exitCarry X (lowInAt r 21)] [] [5]=Z++[10] := by
  change Accept (oddFiveFrame (lowInAt r 21)) X Z at h
  exact odd_five_window (lowInAt r 21) X Z (lowInAt_le r 21) h

private theorem window22 (r : Nat) (X Z : List Nat)
    (h : Accept (rightFrameAtCut r 22) X Z) :
    window X (lowInAt r 22) 1 [exitCarry X (lowInAt r 22)]
      [highAAt r 22] []=[vPrevAt r 22]++Z := by
  change Accept (evenCropFrame (lowInAt r 22) (highAAt r 22) (vPrevAt r 22)) X Z at h
  have hb := exit_bound X (lowInAt r 22) (lowInAt_le r 22) h.1
  rcases bit_options (exitCarry X (lowInAt r 22)) hb with he|he
  all_goals simpa [frameWindow,evenCropFrame,he] using h.2.2.1

private theorem window23 (r : Nat) (X Z : List Nat)
    (h : Accept (rightFrameAtCut r 23) X Z) :
    window X (lowInAt r 23) 0 [5+exitCarry X (lowInAt r 23)] [] [5]=Z++[10] := by
  change Accept (oddFiveFrame (lowInAt r 23)) X Z at h
  exact odd_five_window (lowInAt r 23) X Z (lowInAt_le r 23) h

private theorem window24 (r : Nat) (X Z : List Nat)
    (h : Accept (rightFrameAtCut r 24) X Z) :
    window X (lowInAt r 24) 1 [exitCarry X (lowInAt r 24)]
      [highAAt r 24] []=Z++[5] := by
  change Accept (evenFiveFrame (lowInAt r 24) (highAAt r 24)) X Z at h
  have hb := exit_bound X (lowInAt r 24) (lowInAt_le r 24) h.1
  rcases bit_options (exitCarry X (lowInAt r 24)) hb with he|he
  all_goals simpa [frameWindow,evenFiveFrame,he] using h.2.2.1

private theorem crop_length_impossible (n : Nat) (h : 1=1+(8+n)) : False := by omega

private theorem cropped_inverse (t c : Nat) (ht : t≤18) (hc : c≤1)
    (h : (t+c)/10+(t+1)%10=2 ∨ (t+c)/10+(t+1)%10=6) :
    t=1 ∨ t=5 ∨ t=10 ∨ t=14 := by
  by_cases hs : t≤8
  · have hd : (t+c)/10=0 := Nat.div_eq_of_lt (by omega)
    have hm : (t+1)%10=t+1 := Nat.mod_eq_of_lt (by omega)
    rw [hd,hm] at h
    rcases h with h2|h6
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inl (by omega))
  · by_cases hn : t=9
    · subst t
      rcases bit_options c hc with rfl|rfl <;>
        simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at h <;> omega
    · have hd : (t+c)/10=1 := by omega
      have hm : (t+1)%10=t-9 := by omega
      rw [hd,hm] at h
      rcases h with h2|h6
      · exact Or.inr (Or.inr (Or.inl (by omega)))
      · exact Or.inr (Or.inr (Or.inr (by omega)))

private theorem first_inverse (a c : Nat) (hc : c≤1)
    (h : 2*a+c=1 ∨ 2*a+c=5 ∨ 2*a+c=10 ∨ 2*a+c=14) :
    TerminalOptions a c := by
  rcases h with h1|h5|h10|h14
  · exact Or.inl (by omega)
  · exact Or.inr (Or.inl (by omega))
  · exact Or.inr (Or.inr (Or.inl (by omega)))
  · exact Or.inr (Or.inr (Or.inr (by omega)))

theorem phase21_terminal_options
    (r : Nat) (R : Nat → List Nat) (P : List Nat) (a : Nat)
    (hroot : wordAt r 21++R 21=P++[a])
    (hsteps : ∀ t, 21≤t → t<25 →
      Accept (rightFrameAtCut r t) (wordAt r t++R t) (wordAt r (t+1)++R (t+1))) :
    TerminalOptions a (exitCarry P (lowInAt r 21)) := by
  have h21 := hsteps 21 (by decide) (by decide)
  have h22 := hsteps 22 (by decide) (by decide)
  have h23 := hsteps 23 (by decide) (by decide)
  have h24 := hsteps 24 (by decide) (by decide)
  have h21' : Accept (rightFrameAtCut r 21) (P++[a]) (wordAt r 22++R 22) := by
    rw [←hroot]
    exact h21
  let c21 := exitCarry P (lowInAt r 21)
  have hc21 : c21≤1 := prefix_bound r 21 P [a] (wordAt r 22++R 22) h21'
  let T := (a+c21)%10+a%10
  have hw21 := window21 r (P++[a]) (wordAt r 22++R 22) h21'
  obtain ⟨P22,hP22⟩ := odd_window_split P [a] (lowInAt r 21) 5
  have he21 : P22++[T,10+(a+c21)/10]=(wordAt r 22++R 22)++[10] := by
    have hh := hP22.symm.trans hw21
    change P22++oddTail [a] c21 5=(wordAt r 22++R 22)++[10] at hh
    rw [image19 a c21] at hh
    exact hh
  have hborder21 : 10+(a+c21)/10=10 :=
    last_cell_eq (P22++[T]) (wordAt r 22++R 22) (10+(a+c21)/10) 10 (by
      simpa only [List.append_assoc,List.singleton_append] using he21)
  have hq21 : (a+c21)/10=0 := tenth_border ((a+c21)/10) hborder21
  have hT : T=2*a+c21 := zero_reset_sum a c21 hq21
  have hX22 : wordAt r 22++R 22=P22++[T] := by
    have hh : (P22++[T])++[10]=(wordAt r 22++R 22)++[10] := by
      simpa only [hq21,Nat.add_zero,List.append_assoc,List.singleton_append] using he21
    exact (List.append_cancel_right hh).symm
  have h22' : Accept (rightFrameAtCut r 22) (P22++[T]) (wordAt r 23++R 23) := by
    rw [←hX22]
    exact h22
  have hTb : T≤18 := h22'.1 T (by simp)
  let c22 := exitCarry P22 (lowInAt r 22)
  have hc22 : c22≤1 := prefix_bound r 22 P22 [T] (wordAt r 23++R 23) h22'
  let B := (T+c22)/10+(T+1)%10
  have hw22 := window22 r (P22++[T]) (wordAt r 23++R 23) h22'
  obtain ⟨W,hW⟩ := even_window_split P22 [] T (lowInAt r 22) 1 0 (highAAt r 22)
  have he22 : W++[B]=[vPrevAt r 22]++(wordAt r 23++R 23) := by
    have hh := hW.symm.trans (by simpa only [Nat.zero_add] using hw22)
    change W++evenTail [T] c22 1 0=[vPrevAt r 22]++(wordAt r 23++R 23) at hh
    rw [image20 T c22] at hh
    exact hh
  obtain ⟨P23,hX23⟩ : ∃ P23, wordAt r 23++R 23=P23++[B] := by
    cases hw : W with
    | nil =>
      rw [hw] at he22
      have hl := congrArg List.length he22
      have hbad : 1=1+(8+(R 23).length) := by
        simpa only [List.length_append,List.length_cons,List.length_nil,
          wordAt_length,Nat.zero_add,Nat.add_zero,Nat.reduceAdd] using hl
      exact False.elim (crop_length_impossible (R 23).length hbad)
    | cons v P23 =>
      rw [hw] at he22
      have hh := congrArg List.tail he22
      refine ⟨P23,?_⟩
      simpa only [List.cons_append,List.nil_append,List.tail_cons] using hh.symm
  have h23' : Accept (rightFrameAtCut r 23) (P23++[B]) (wordAt r 24++R 24) := by
    rw [←hX23]
    exact h23
  let c23 := exitCarry P23 (lowInAt r 23)
  have hc23 : c23≤1 := prefix_bound r 23 P23 [B] (wordAt r 24++R 24) h23'
  let C := (B+c23)%10+B%10
  have hw23 := window23 r (P23++[B]) (wordAt r 24++R 24) h23'
  obtain ⟨P24,hP24⟩ := odd_window_split P23 [B] (lowInAt r 23) 5
  have he23 : P24++[C,10+(B+c23)/10]=(wordAt r 24++R 24)++[10] := by
    have hh := hP24.symm.trans hw23
    change P24++oddTail [B] c23 5=(wordAt r 24++R 24)++[10] at hh
    rw [image19 B c23] at hh
    exact hh
  have hborder23 : 10+(B+c23)/10=10 :=
    last_cell_eq (P24++[C]) (wordAt r 24++R 24) (10+(B+c23)/10) 10 (by
      simpa only [List.append_assoc,List.singleton_append] using he23)
  have hq23 : (B+c23)/10=0 := tenth_border ((B+c23)/10) hborder23
  have hC : C=2*B+c23 := zero_reset_sum B c23 hq23
  have hX24 : wordAt r 24++R 24=P24++[C] := by
    have hh : (P24++[C])++[10]=(wordAt r 24++R 24)++[10] := by
      simpa only [hq23,Nat.add_zero,List.append_assoc,List.singleton_append] using he23
    exact (List.append_cancel_right hh).symm
  have h24' : Accept (rightFrameAtCut r 24) (P24++[C]) (wordAt r 25++R 25) := by
    rw [←hX24]
    exact h24
  have hCb : C≤18 := h24'.1 C (by simp)
  let c24 := exitCarry P24 (lowInAt r 24)
  have hc24 : c24≤1 := prefix_bound r 24 P24 [C] (wordAt r 25++R 25) h24'
  have hw24 := window24 r (P24++[C]) (wordAt r 25++R 25) h24'
  obtain ⟨P25,hP25⟩ := even_window_split P24 [] C (lowInAt r 24) 1 0 (highAAt r 24)
  have he24 : P25++[(C+c24)/10+(C+1)%10]=(wordAt r 25++R 25)++[5] := by
    have hh := hP25.symm.trans (by simpa only [Nat.zero_add] using hw24)
    change P25++evenTail [C] c24 1 0=(wordAt r 25++R 25)++[5] at hh
    rw [image20 C c24] at hh
    exact hh
  have hlast : (C+c24)/10+(C+1)%10=5 :=
    last_cell_eq P25 (wordAt r 25++R 25) ((C+c24)/10+(C+1)%10) 5 he24
  have hCoptions := twentieth_options C c24 hCb hc24 hlast
  have hBtwice : 2*B+c23=4 ∨ 2*B+c23=13 := by
    simpa only [hC] using hCoptions
  have hBoptions := nineteenth_options B c23 hc23 hBtwice
  have hBvalues : B=2 ∨ B=6 :=
    hBoptions.elim (fun hh => Or.inl hh.1) (fun hh => Or.inr hh.1)
  have hBformula : (T+c22)/10+(T+1)%10=2 ∨ (T+c22)/10+(T+1)%10=6 :=
    hBvalues
  have hToptions := cropped_inverse T c22 hTb hc22 hBformula
  have hTwice : 2*a+c21=1 ∨ 2*a+c21=5 ∨ 2*a+c21=10 ∨ 2*a+c21=14 := by
    simpa only [hT] using hToptions
  exact first_inverse a c21 hc21 hTwice

#print axioms phase21_terminal_options
end NeutralNineCap.EightBulkPhaseTwentyOneTerminal
