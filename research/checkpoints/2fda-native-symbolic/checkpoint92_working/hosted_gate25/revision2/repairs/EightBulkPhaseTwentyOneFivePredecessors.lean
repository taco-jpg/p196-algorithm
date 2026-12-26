import P196.NeutralNineCap.EightBulkWidth
import P196.N228RootSuffixObstruction.Bridge

/-! The genuine coefficient before phase21 [5] is restricted by the
actual even crop22 and the later original phase26 boundary2. -/
namespace NeutralNineCap.EightBulkPhaseTwentyOneFivePredecessors
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction N76LiteralBridge
open NeutralNineCap.EightBulkCuts NeutralNineCap.EightBulkWidth

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

def PredecessorOptions (a c : Nat) : Prop :=
  (a=2 ∧ c=0) ∨ (a=4 ∧ c=1) ∨ (a=6 ∧ c=1)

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

private def evenTwoFrame (l j : Nat) : PeriodicCapGluing.CapFrame :=
  ⟨l,1,0,[0],[j],[],true,true,[1],[j],[],true,true,[],[2]⟩

private theorem window25 (r : Nat) (X Z : List Nat)
    (h : Accept (rightFrameAtCut r 25) X Z) :
    window X (lowInAt r 25) 0 [5+exitCarry X (lowInAt r 25)] [] [5]=Z++[10] := by
  change Accept (oddFiveFrame (lowInAt r 25)) X Z at h
  exact odd_five_window (lowInAt r 25) X Z (lowInAt_le r 25) h

private theorem window26 (r : Nat) (X Z : List Nat)
    (h : Accept (rightFrameAtCut r 26) X Z) :
    window X (lowInAt r 26) 1 [exitCarry X (lowInAt r 26)]
      [highAAt r 26] []=Z++[2] := by
  change Accept (evenTwoFrame (lowInAt r 26) (highAAt r 26)) X Z at h
  have hb := exit_bound X (lowInAt r 26) (lowInAt_le r 26) h.1
  rcases bit_options (exitCarry X (lowInAt r 26)) hb with he|he
  all_goals simpa [frameWindow,evenTwoFrame,he] using h.2.2.1

private theorem prefix_nonempty (r t : Nat) (Rs P : List Nat)
    (h : wordAt r t++Rs=P++[5]) : P≠[] := by
  intro hp
  have hl := congrArg List.length h
  simp only [hp,List.length_append,List.length_cons,List.length_nil,
    wordAt_length,Nat.zero_add,Nat.add_zero,Nat.reduceAdd] at hl
  omega

private theorem image21_two (a c : Nat) (hq : (a+c)/10=0) :
    oddTail [a,5] c 5=[2*a+c,10,10] := by
  have hs : a+c<10 := by omega
  have ha : a<10 := by omega
  have hm : (a+c)%10=a+c := Nat.mod_eq_of_lt hs
  have ham : a%10=a := Nat.mod_eq_of_lt ha
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hq,hm,ham,
    Nat.two_mul,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

private theorem image22_two (i c : Nat) (hi : i≤18) (hc : c≤1) :
    evenTail [i,10] c 1 0=[(i+c)/10+(i+1)%10,2] := by
  have hq : (i+c)/10≤1 := by omega
  have hd : (10+(i+c)/10)/10=1 := by omega
  have hm : (10+(i+c)/10)%10=(i+c)/10 := by omega
  simp [evenTail,digits,exitCarry,hd,hm]

private theorem crop_length_impossible (n : Nat) (h : 2=1+(8+n)) : False := by omega

private theorem image23_two (j c : Nat) (hj : j≤18) (hc : c≤1) :
    oddTail [j,2] c 5=[(j+c)%10+j%10,4+(j+c)/10,10] := by
  have hq : (j+c)/10≤1 := by omega
  have hd : (2+(j+c)/10)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm : (2+(j+c)/10)%10=2+(j+c)/10 := Nat.mod_eq_of_lt (by omega)
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hd,hm,
    Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

private theorem quotient_bound (a c : Nat) (ha : a≤18) (hc : c≤1) :
    (a+c)/10≤1 := by omega

private theorem image24_two (b q c : Nat) (hb : b≤18) (hq : q≤1) (hc : c≤1) :
    evenTail [b,4+q] c 1 0=[4+q+(b+c)/10+b%10,5+q] := by
  have hk : (b+c)/10≤1 := by omega
  have hd : (4+q+(b+c)/10)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm : (4+q+(b+c)/10)%10=4+q+(b+c)/10 := Nat.mod_eq_of_lt (by omega)
  have hrdiv : (4+q+1)/10=0 := Nat.div_eq_of_lt (by omega)
  have hrmod : (4+q+1)%10=5+q := by omega
  simp [evenTail,digits,exitCarry,hd,hm,hrdiv,hrmod,
    Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

private theorem fifth_border (q : Nat) (h : 5+q=5) : q=0 := by omega

private theorem fourth_lower (b c : Nat) : 4≤4+(b+c)/10+b%10 := by omega

private theorem twenty_six_inverse (t c : Nat) (ht : t≤18) (hc : c≤1)
    (h : (t+c)/10+(t+1)%10=2) : t=1 ∨ t=10 := by
  by_cases hs : t≤8
  · have hd : (t+c)/10=0 := Nat.div_eq_of_lt (by omega)
    have hm : (t+1)%10=t+1 := Nat.mod_eq_of_lt (by omega)
    rw [hd,hm] at h
    exact Or.inl (by omega)
  · by_cases hn : t=9
    · subst t
      rcases bit_options c hc with rfl|rfl <;>
        simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at h <;> omega
    · have hd : (t+c)/10=1 := by omega
      have hm : (t+1)%10=t-9 := by omega
      rw [hd,hm] at h
      exact Or.inr (by omega)

private theorem fifth_select (k c : Nat) (hk : 4≤k) (hc : c≤1)
    (h : 2*k+c=1 ∨ 2*k+c=10) : k=5 ∧ c=0 := by
  rcases h with h1|h10 <;> omega

private theorem fourth_inverse (b c : Nat) (hb : b≤18) (hc : c≤1)
    (h : 4+(b+c)/10+b%10=5) : b=1 ∨ b=10 := by
  by_cases hs : b≤8
  · have hd : (b+c)/10=0 := Nat.div_eq_of_lt (by omega)
    have hm : b%10=b := Nat.mod_eq_of_lt (by omega)
    rw [hd,hm] at h
    exact Or.inl (by omega)
  · by_cases hn : b=9
    · subst b
      rcases bit_options c hc with rfl|rfl <;>
        simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at h <;> omega
    · have hd : (b+c)/10=1 := by omega
      have hm : b%10=b-10 := by omega
      rw [hd,hm] at h
      exact Or.inr (by omega)

private theorem third_select (j c : Nat) (hc : c≤1)
    (h : 2*j+c=1 ∨ 2*j+c=10) : j=0 ∨ j=5 := by
  rcases h with h1|h10
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

private theorem second_inverse (i c : Nat) (hi : i≤18) (hc : c≤1)
    (h : (i+c)/10+(i+1)%10=0 ∨ (i+c)/10+(i+1)%10=5) :
    i=4 ∨ i=9 ∨ i=13 := by
  by_cases hs : i≤8
  · have hd : (i+c)/10=0 := Nat.div_eq_of_lt (by omega)
    have hm : (i+1)%10=i+1 := Nat.mod_eq_of_lt (by omega)
    rw [hd,hm] at h
    exact Or.inl (by omega)
  · by_cases hn : i=9
    · exact Or.inr (Or.inl hn)
    · have hd : (i+c)/10=1 := by omega
      have hm : (i+1)%10=i-9 := by omega
      rw [hd,hm] at h
      exact Or.inr (Or.inr (by omega))

private theorem first_select (a c : Nat) (hc : c≤1)
    (h : 2*a+c=4 ∨ 2*a+c=9 ∨ 2*a+c=13) : PredecessorOptions a c := by
  rcases h with h4|h9|h13
  · exact Or.inl (by omega)
  · exact Or.inr (Or.inl (by omega))
  · exact Or.inr (Or.inr (by omega))

theorem phase21_five_predecessors
    (r : Nat) (R : Nat → List Nat) (P : List Nat)
    (hroot : wordAt r 21++R 21=P++[5])
    (hzero : exitCarry P (lowInAt r 21)=0)
    (hsteps : ∀ t, 21≤t → t<27 →
      Accept (rightFrameAtCut r t) (wordAt r t++R t) (wordAt r (t+1)++R (t+1))) :
    ∃ Q P25 P26 : List Nat, ∃ a : Nat,
      P=Q++[a] ∧ PredecessorOptions a (exitCarry Q (lowInAt r 21)) ∧
      wordAt r 25++R 25=P25++[5] ∧ exitCarry P25 (lowInAt r 25)=0 ∧
      wordAt r 26++R 26=P26++[10] := by
  have h21 := hsteps 21 (by decide) (by decide)
  have h22 := hsteps 22 (by decide) (by decide)
  have h23 := hsteps 23 (by decide) (by decide)
  have h24 := hsteps 24 (by decide) (by decide)
  have h25 := hsteps 25 (by decide) (by decide)
  have h26 := hsteps 26 (by decide) (by decide)
  have hn : P≠[] := prefix_nonempty r 21 (R 21) P hroot
  let Q := P.dropLast
  let a := P.getLastD 0
  have hP : P=Q++[a] := (last_decomposition P hn).symm
  have hX21 : wordAt r 21++R 21=Q++[a,5] := by
    rw [hP] at hroot
    simpa only [List.append_assoc,List.singleton_append] using hroot
  have h21' : Accept (rightFrameAtCut r 21) (Q++[a,5]) (wordAt r 22++R 22) := by
    rw [←hX21]
    exact h21
  let c21 := exitCarry Q (lowInAt r 21)
  have hc21 : c21≤1 := prefix_bound r 21 Q [a,5] (wordAt r 22++R 22) h21'
  have hqa : (a+c21)/10=0 := by
    rw [hP,exit_append] at hzero
    exact hzero
  let I := 2*a+c21
  have hw21 := window21 r (Q++[a,5]) (wordAt r 22++R 22) h21'
  obtain ⟨P22,hP22⟩ := odd_window_split Q [a,5] (lowInAt r 21) 5
  have hX22 : wordAt r 22++R 22=P22++[I,10] := by
    have hh := hP22.symm.trans hw21
    change P22++oddTail [a,5] c21 5=(wordAt r 22++R 22)++[10] at hh
    rw [image21_two a c21 hqa] at hh
    have he : (P22++[I,10])++[10]=(wordAt r 22++R 22)++[10] := by
      simpa only [I,List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right he).symm
  have h22' : Accept (rightFrameAtCut r 22) (P22++[I,10]) (wordAt r 23++R 23) := by
    rw [←hX22]
    exact h22
  have hI : I≤18 := h22'.1 I (by simp)
  let c22 := exitCarry P22 (lowInAt r 22)
  have hc22 : c22≤1 := prefix_bound r 22 P22 [I,10] (wordAt r 23++R 23) h22'
  let J := (I+c22)/10+(I+1)%10
  have hw22 := window22 r (P22++[I,10]) (wordAt r 23++R 23) h22'
  obtain ⟨W,hW⟩ := even_window_split P22 [10] I (lowInAt r 22) 1 0 (highAAt r 22)
  have he22 : W++[J,2]=[vPrevAt r 22]++(wordAt r 23++R 23) := by
    have hh := hW.symm.trans (by simpa only [Nat.zero_add] using hw22)
    change W++evenTail [I,10] c22 1 0=[vPrevAt r 22]++(wordAt r 23++R 23) at hh
    rw [image22_two I c22 hI hc22] at hh
    exact hh
  obtain ⟨P23,hX23⟩ : ∃ P23, wordAt r 23++R 23=P23++[J,2] := by
    cases hw : W with
    | nil =>
      rw [hw] at he22
      have hl := congrArg List.length he22
      have hbad : 2=1+(8+(R 23).length) := by
        simpa only [List.length_append,List.length_cons,List.length_nil,
          wordAt_length,Nat.zero_add,Nat.add_zero,Nat.reduceAdd] using hl
      exact False.elim (crop_length_impossible (R 23).length hbad)
    | cons v P23 =>
      rw [hw] at he22
      have hh := congrArg List.tail he22
      refine ⟨P23,?_⟩
      simpa only [List.cons_append,List.nil_append,List.tail_cons] using hh.symm
  have h23' : Accept (rightFrameAtCut r 23) (P23++[J,2]) (wordAt r 24++R 24) := by
    rw [←hX23]
    exact h23
  have hJ : J≤18 := h23'.1 J (by simp)
  let c23 := exitCarry P23 (lowInAt r 23)
  have hc23 : c23≤1 := prefix_bound r 23 P23 [J,2] (wordAt r 24++R 24) h23'
  let B := (J+c23)%10+J%10
  let q := (J+c23)/10
  have hq : q≤1 := quotient_bound J c23 hJ hc23
  have hw23 := window23 r (P23++[J,2]) (wordAt r 24++R 24) h23'
  obtain ⟨P24,hP24⟩ := odd_window_split P23 [J,2] (lowInAt r 23) 5
  have hX24 : wordAt r 24++R 24=P24++[B,4+q] := by
    have hh := hP24.symm.trans hw23
    change P24++oddTail [J,2] c23 5=(wordAt r 24++R 24)++[10] at hh
    rw [image23_two J c23 hJ hc23] at hh
    have he : (P24++[B,4+q])++[10]=(wordAt r 24++R 24)++[10] := by
      simpa only [B,q,List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right he).symm
  have h24' : Accept (rightFrameAtCut r 24) (P24++[B,4+q]) (wordAt r 25++R 25) := by
    rw [←hX24]
    exact h24
  have hB : B≤18 := h24'.1 B (by simp)
  let c24 := exitCarry P24 (lowInAt r 24)
  have hc24 : c24≤1 := prefix_bound r 24 P24 [B,4+q] (wordAt r 25++R 25) h24'
  have hw24 := window24 r (P24++[B,4+q]) (wordAt r 25++R 25) h24'
  obtain ⟨P25,hP25⟩ := even_window_split P24 [4+q] B (lowInAt r 24) 1 0 (highAAt r 24)
  have he24 : P25++[4+q+(B+c24)/10+B%10,5+q]=(wordAt r 25++R 25)++[5] := by
    have hh := hP25.symm.trans (by simpa only [Nat.zero_add] using hw24)
    change P25++evenTail [B,4+q] c24 1 0=(wordAt r 25++R 25)++[5] at hh
    rw [image24_two B q c24 hB hq hc24] at hh
    exact hh
  have hborder24 : 5+q=5 :=
    last_cell_eq (P25++[4+q+(B+c24)/10+B%10]) (wordAt r 25++R 25) (5+q) 5 (by
      simpa only [List.append_assoc,List.singleton_append] using he24)
  have hq0 : q=0 := fifth_border q hborder24
  have hBtwice : B=2*J+c23 := zero_reset_sum J c23 hq0
  let K := 4+(B+c24)/10+B%10
  have hKlow : 4≤K := fourth_lower B c24
  have hX25 : wordAt r 25++R 25=P25++[K] := by
    have hh : (P25++[K])++[5]=(wordAt r 25++R 25)++[5] := by
      simpa only [hq0,Nat.add_zero,K,List.append_assoc,List.singleton_append] using he24
    exact (List.append_cancel_right hh).symm
  have h25' : Accept (rightFrameAtCut r 25) (P25++[K]) (wordAt r 26++R 26) := by
    rw [←hX25]
    exact h25
  let c25 := exitCarry P25 (lowInAt r 25)
  have hc25 : c25≤1 := prefix_bound r 25 P25 [K] (wordAt r 26++R 26) h25'
  let T := (K+c25)%10+K%10
  have hw25 := window25 r (P25++[K]) (wordAt r 26++R 26) h25'
  obtain ⟨P26,hP26⟩ := odd_window_split P25 [K] (lowInAt r 25) 5
  have he25 : P26++[T,10+(K+c25)/10]=(wordAt r 26++R 26)++[10] := by
    have hh := hP26.symm.trans hw25
    change P26++oddTail [K] c25 5=(wordAt r 26++R 26)++[10] at hh
    rw [image19 K c25] at hh
    exact hh
  have hborder25 : 10+(K+c25)/10=10 :=
    last_cell_eq (P26++[T]) (wordAt r 26++R 26) (10+(K+c25)/10) 10 (by
      simpa only [List.append_assoc,List.singleton_append] using he25)
  have hq25 : (K+c25)/10=0 := tenth_border ((K+c25)/10) hborder25
  have hTtwice : T=2*K+c25 := zero_reset_sum K c25 hq25
  have hX26 : wordAt r 26++R 26=P26++[T] := by
    have hh : (P26++[T])++[10]=(wordAt r 26++R 26)++[10] := by
      simpa only [hq25,Nat.add_zero,List.append_assoc,List.singleton_append] using he25
    exact (List.append_cancel_right hh).symm
  have h26' : Accept (rightFrameAtCut r 26) (P26++[T]) (wordAt r 27++R 27) := by
    rw [←hX26]
    exact h26
  have hT : T≤18 := h26'.1 T (by simp)
  let c26 := exitCarry P26 (lowInAt r 26)
  have hc26 : c26≤1 := prefix_bound r 26 P26 [T] (wordAt r 27++R 27) h26'
  have hw26 := window26 r (P26++[T]) (wordAt r 27++R 27) h26'
  obtain ⟨P27,hP27⟩ := even_window_split P26 [] T (lowInAt r 26) 1 0 (highAAt r 26)
  have he26 : P27++[(T+c26)/10+(T+1)%10]=(wordAt r 27++R 27)++[2] := by
    have hh := hP27.symm.trans (by simpa only [Nat.zero_add] using hw26)
    change P27++evenTail [T] c26 1 0=(wordAt r 27++R 27)++[2] at hh
    rw [image20 T c26] at hh
    exact hh
  have hlast26 : (T+c26)/10+(T+1)%10=2 :=
    last_cell_eq P27 (wordAt r 27++R 27) ((T+c26)/10+(T+1)%10) 2 he26
  have hTchoices := twenty_six_inverse T c26 hT hc26 hlast26
  have hKtwice : 2*K+c25=1 ∨ 2*K+c25=10 := by
    simpa only [hTtwice] using hTchoices
  have hKselect := fifth_select K c25 hKlow hc25 hKtwice
  have hBchoices : B=1 ∨ B=10 := fourth_inverse B c24 hB hc24 hKselect.1
  have hJtwice : 2*J+c23=1 ∨ 2*J+c23=10 := by
    simpa only [hBtwice] using hBchoices
  have hJchoices := third_select J c23 hc23 hJtwice
  have hIchoices := second_inverse I c22 hI hc22 hJchoices
  have hachoices := first_select a c21 hc21 hIchoices
  have hTvalue : T=10 := by
    simpa only [hKselect.1,hKselect.2,Nat.mul_zero,Nat.add_zero,Nat.reduceMul] using hTtwice
  refine ⟨Q,P25,P26,a,hP,hachoices,?_,hKselect.2,?_⟩
  · simpa only [hKselect.1] using hX25
  · simpa only [hTvalue] using hX26

#print axioms phase21_five_predecessors
end NeutralNineCap.EightBulkPhaseTwentyOneFivePredecessors
