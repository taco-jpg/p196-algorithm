import P196.NeutralNineCap.EightBulkPhaseNineNinePredecessors
import P196.NeutralNineCap.EightBulkPhaseNineSmallNineProfile
import P196.NeutralNineCap.EightBulkWidth

/-! The actual phase8 row with leading coefficient0,1,or9 selects1.
The genuine preceding coefficient is retained through the even window;
its bound excludes the phase9 coefficient9 alternative. -/
namespace NeutralNineCap.EightBulkPhaseEightLowTenSelection
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction N76LiteralBridge
open NeutralNineCap.EightBulkCuts NeutralNineCap.EightBulkWidth

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

private theorem bit_options (c : Nat) (hc : c≤1) : c=0 ∨ c=1 := by omega

private theorem prefix_bound (r t : Nat) (P S X : List Nat)
    (h : Accept (rightFrameAtCut r t) (P++S) X) :
    exitCarry P (lowInAt r t)≤1 :=
  exit_bound P (lowInAt r t) (lowInAt_le r t)
    (fun a ha => h.1 a (List.mem_append_left S ha))

private theorem crop_leading_bound (a : Nat) (h : a=0 ∨ a=1 ∨ a=9) : a≤9 := by
  rcases h with h0|h1|h9 <;> omega

private theorem ninth_bound (a c : Nat) (ha : a=0 ∨ a=1 ∨ a=9) (hc : c≤1) :
    8+(a+c)/10+(a+1)%10≤10 := by
  rcases ha with rfl|rfl|rfl <;>
    rcases bit_options c hc with rfl|rfl <;> decide

private theorem last_cell_eq (P Q : List Nat) (a b : Nat)
    (h : P++[a]=Q++[b]) : a=b := by
  have hh := congrArg (fun L : List Nat => L.getLastD 0) h
  simpa only [List.getLastD_concat] using hh

private theorem short_length_impossible (n : Nat) (h : 8+n=6) : False := by omega

private theorem prefix_nonempty (r : Nat) (R P : List Nat) (a : Nat)
    (h : wordAt r 8++R=P++[a,18,0,9,10,10]) : P≠[] := by
  intro hp
  have he : wordAt r 8++R=[a,18,0,9,10,10] := by
    simpa only [hp,List.nil_append] using h
  have hl := congrArg List.length he
  have hh : 8+R.length=6 := by
    simpa only [List.length_append,wordAt_length,List.length_cons,
      List.length_nil,Nat.reduceAdd] using hl
  exact short_length_impossible R.length hh

private theorem extended_image8 (f a c : Nat)
    (hf : f≤18) (ha : a≤9) (hc : c≤1) :
    evenTail [f,a,18,0,9,10,10] c 0 4=
      [(a+(f+c)/10)%10+(f+(a+1)/10)%10,
       8+(a+(f+c)/10)/10+(a+1)%10,9,10,0,2,5] := by
  have hqf : (f+c)/10≤1 := by omega
  have hqa : (a+(f+c)/10)/10≤1 := by omega
  have hd : (18+(a+(f+c)/10)/10)/10=1 := by omega
  have hm : (18+(a+(f+c)/10)/10)%10=8+(a+(f+c)/10)/10 := by omega
  simp [evenTail,digits,exitCarry,hd,hm]

private theorem predecessor_upper (f a c : Nat)
    (ha : a=0 ∨ a=1 ∨ a=9) (hc : c≤1)
    (he : 8+(a+c)/10+(a+1)%10=9) :
    (a+c)%10+(f+(a+1)/10)%10≤10 := by
  have hm : (f+(a+1)/10)%10≤9 := by
    have hh := Nat.mod_lt (f+(a+1)/10) (by decide : 0<10)
    omega
  rcases ha with rfl|rfl|rfl <;>
    rcases bit_options c hc with rfl|rfl <;>
    simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,
      Nat.add_zero,Nat.zero_add] at he hm ⊢ <;> omega

private theorem leading_select (a c : Nat)
    (ha : a=0 ∨ a=1 ∨ a=9) (hc : c≤1)
    (he : 8+(a+c)/10+(a+1)%10=10) : a=1 := by
  rcases ha with rfl|rfl|rfl <;>
    rcases bit_options c hc with rfl|rfl <;>
    simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,
      Nat.add_zero,Nat.zero_add] at he ⊢ <;> omega

private theorem predecessor_lower (d c : Nat)
    (h : (d=14 ∧ c=0) ∨ (d=18 ∧ c=1)) : 14≤d := by
  rcases h with h0|h1 <;> omega

private theorem unequal_bounds (d e : Nat) (hd : d≤10) (he : 14≤e)
    (h : d=e) : False := by omega

theorem phase8_low_ten_selection
    (r : Nat) (R : Nat → List Nat) (P8 : List Nat) (a : Nat)
    (ha : a=0 ∨ a=1 ∨ a=9)
    (hroot : wordAt r 8++R 8=P8++[a,18,0,9,10,10])
    (hsteps : ∀ t, 8≤t → t<21 →
      Accept (rightFrameAtCut r t) (wordAt r t++R t) (wordAt r (t+1)++R (t+1))) :
    a=1 ∧ ∃ P9, wordAt r 9++R 9=P9++[10,9,10,0,2] ∧
      EightBulkPhaseNineSmallNineProfile.SmallProfile r R P9 10 := by
  have h8 := hsteps 8 (by decide) (by decide)
  have hPne : P8≠[] := prefix_nonempty r (R 8) P8 a hroot
  rcases List.eq_nil_or_concat P8 with hp0|⟨Q8,f,hP⟩
  · exact False.elim (hPne hp0)
  · rw [List.concat_eq_append] at hP
    have hX8 : wordAt r 8++R 8=Q8++[f,a,18,0,9,10,10] := by
      simpa only [hP,List.append_assoc,List.singleton_append] using hroot
    have h8' : Accept (rightFrameAtCut r 8) (Q8++[f,a,18,0,9,10,10])
        (wordAt r 9++R 9) := by
      rw [←hX8]
      exact h8
    have hf : f≤18 := h8'.1 f (by simp)
    have hab : a≤9 := crop_leading_bound a ha
    let c0 := exitCarry Q8 (lowInAt r 8)
    have hc0 : c0≤1 := prefix_bound r 8 Q8 [f,a,18,0,9,10,10]
      (wordAt r 9++R 9) h8'
    let c8 := exitCarry P8 (lowInAt r 8)
    have hc8 : c8≤1 := exit_bound P8 (lowInAt r 8) (lowInAt_le r 8)
      (fun x hx => h8.1 x (by
        rw [hroot]
        exact List.mem_append_left [a,18,0,9,10,10] hx))
    have hc8form : (f+c0)/10=c8 := by
      simp only [c8,hP,exit_append,exitCarry,c0]
    let D := (a+c8)%10+(f+(a+1)/10)%10
    let E := 8+(a+c8)/10+(a+1)%10
    have hEbound : E≤10 := ninth_bound a c8 ha hc8
    have hw8 := existingCorridorAdvanceWindow8 r (Q8++[f,a,18,0,9,10,10])
      (wordAt r 9++R 9) h8'
    obtain ⟨Q9,hQ9⟩ := even_window_split Q8 [a,18,0,9,10,10] f
      (lowInAt r 8) 0 4 (highAAt r 8)
    have hX9 : wordAt r 9++R 9=Q9++[D,E,9,10,0,2] := by
      have hh := hQ9.symm.trans hw8
      change Q9++evenTail [f,a,18,0,9,10,10] c0 0 4=(wordAt r 9++R 9)++[5] at hh
      rw [extended_image8 f a c0 hf hab hc0,hc8form] at hh
      have he : (Q9++[D,E,9,10,0,2])++[5]=(wordAt r 9++R 9)++[5] := by
        simpa only [D,E,List.append_assoc,List.cons_append,List.nil_append] using hh
      exact (List.append_cancel_right he).symm
    let P9 := Q9++[D]
    have hshort9 : wordAt r 9++R 9=P9++[E,9,10,0,2] := by
      simpa only [P9,List.append_assoc,List.singleton_append] using hX9
    have hsmall := EightBulkPhaseNineSmallNineProfile.phase9_small_nine_profile
      r R P9 E hEbound hshort9
      (fun t htlo hthi => hsteps t (Nat.le_trans (by decide : 8≤9) htlo) hthi)
    have hsmallKeep := hsmall
    obtain ⟨j,P11,P13,P15,hj,hEeq,hc9,hX11,hc11,hX13,hc13,_hX15,_hc15⟩ := hsmall
    rcases bit_options j hj with hzero|hone
    · have hE9 : E=9 := by simpa only [hzero,Nat.add_zero] using hEeq
      have hD : D≤10 := predecessor_upper f a c8 ha hc8 hE9
      have hroot9 : wordAt r 9++R 9=P9++[9,9,10,0,2] := by
        simpa only [hE9] using hshort9
      have hone9 : exitCarry P9 (lowInAt r 9)=1 := by
        simpa only [hzero,Nat.sub_zero] using hc9
      have hrow11 : wordAt r 11++R 11=P11++[0,1,2,5] := by
        simpa only [hzero] using hX11
      have hone11 : exitCarry P11 (lowInAt r 11)=1 := by
        simpa only [hzero,Nat.sub_zero] using hc11
      have hrow13 : wordAt r 13++R 13=P13++[3,6,5] := by
        simpa only [hzero,Nat.add_zero] using hX13
      have hone13 : exitCarry P13 (lowInAt r 13)=1 := by
        simpa only [hzero,Nat.sub_zero] using hc13
      obtain ⟨Q,d,hP9,hoptions⟩ :=
        EightBulkPhaseNineNinePredecessors.phase9_nine_two_ones_predecessors
          r R P9 P11 P13 hroot9 hone9 hrow11 hone11 hrow13 hone13
          (fun t htlo hthi => hsteps t (Nat.le_trans (by decide : 8≤9) htlo)
            (Nat.lt_trans hthi (by decide : 14<21)))
      have hd : 14≤d := predecessor_lower d (exitCarry Q (lowInAt r 9)) hoptions
      change Q9++[D]=Q++[d] at hP9
      have hDd : D=d := last_cell_eq Q9 Q D d hP9
      exact False.elim (unequal_bounds D d hD hd hDd)
    · have hE10 : E=10 := by simpa only [hone,Nat.reduceAdd] using hEeq
      have ha1 : a=1 := leading_select a c8 ha hc8 hE10
      refine ⟨ha1,P9,?_,?_⟩
      · simpa only [hE10] using hshort9
      · simpa only [hE10] using hsmallKeep

#print axioms phase8_low_ten_selection
end NeutralNineCap.EightBulkPhaseEightLowTenSelection
