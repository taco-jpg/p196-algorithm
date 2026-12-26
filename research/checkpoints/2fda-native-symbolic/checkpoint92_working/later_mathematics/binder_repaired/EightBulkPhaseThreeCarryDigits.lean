import P196.NeutralNineCap.EightBulkPhaseThreeSmallCarryRecurrence

/-! The small genuine phase3 predecessor is encoded by two actual later
prefix carries: its quotient by2 at phase5 and its remainder at phase7. -/
namespace NeutralNineCap.EightBulkPhaseThreeCarryDigits
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction
open NeutralNineCap.EightBulkCuts
open NeutralNineCap.EightBulkPhaseThreeSmallCarryRecurrence

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

def CarryDigitsProfile (r : Nat) (R : Nat → List Nat) (P3 : List Nat) (j : Nat) : Prop :=
  ∃ Q3 Q5 Q6 Q7 Q8 : List Nat, ∃ a : Nat,
    P3=Q3++[a] ∧ a≤3 ∧ exitCarry Q3 (lowInAt r 3)=j ∧
    wordAt r 5++R 5=Q5++[10+2*a+j,18,10,3,6,5,2] ∧
    exitCarry Q5 (lowInAt r 5)=a/2 ∧
    wordAt r 6++R 6=Q6++[4*a+2*j+1+a/2,18,1,7,12,10,4] ∧
    wordAt r 7++R 7=Q7++[10+4*(a%2)+2*j,10,8,10,4,5] ∧
    exitCarry Q7 (lowInAt r 7)=a%2 ∧
    wordAt r 8++R 8=Q8++[1+9*(a%2)+4*j,1,18,0,9,10,10]

private theorem prefix_bound (r t : Nat) (P S X : List Nat)
    (h : Accept (rightFrameAtCut r t) (P++S) X) :
    exitCarry P (lowInAt r t)≤1 :=
  exit_bound P (lowInAt r t) (lowInAt_le r t)
    (fun a ha => h.1 a (List.mem_append_left S ha))

private theorem last_cell_eq (P Q : List Nat) (a b : Nat)
    (h : P++[a]=Q++[b]) : a=b := by
  have hh := congrArg (fun L : List Nat => L.getLastD 0) h
  simpa only [List.getLastD_concat] using hh

private theorem fifth_value (f c : Nat) (hf1 : 1≤f) (hf8 : f≤8) (hc : c≤1) :
    (9+f+c)%10+(9+f+1)%10=2*f-1+c := by
  have hm : (9+f+c)%10=f+c-1 := by omega
  have hr : (9+f+1)%10=f := by omega
  rw [hm,hr]
  omega

private theorem extended_image8 (v c : Nat) (hv : v≤18) (hc : c≤1) :
    evenTail [v,1,18,0,9,10,10] c 0 4=
      [1+(v+c)/10+v%10,10,9,10,0,2,5] := by
  have hq : (v+c)/10≤1 := by omega
  have hd : (1+(v+c)/10)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm : (1+(v+c)/10)%10=1+(v+c)/10 := Nat.mod_eq_of_lt (by omega)
  simp [evenTail,digits,exitCarry,hd,hm]

private theorem ninth_inverse (v c j : Nat) (hv : v≤18) (hc : c≤1) (hj : j≤1)
    (h : 1+(v+c)/10+v%10=2+4*j) :
    (j=0 ∧ (v=1 ∨ v=10)) ∨ (j=1 ∧ (v=5 ∨ v=14)) := by
  by_cases hs : v<10
  · have hm : v%10=v := Nat.mod_eq_of_lt hs
    rw [hm] at h
    have hb : v≤5 := by omega
    have hd : (v+c)/10=0 := Nat.div_eq_of_lt (by omega)
    rw [hd] at h
    omega
  · have hd : (v+c)/10=1 := by omega
    have hm : v%10=v-10 := by omega
    rw [hd,hm] at h
    omega

private theorem small_options (a : Nat) (ha : a≤3) : a=0 ∨ a=1 ∨ a=2 ∨ a=3 := by omega

private theorem bit_options (c : Nat) (hc : c≤1) : c=0 ∨ c=1 := by omega

private theorem fifth_digit (a j c d : Nat) (ha : a≤3) (hj : j≤1)
    (hc : c≤1) (hd : d≤1)
    (h : (j=0 ∧
      (8+(2*(2*a+j+1)-1+c+d)/10+(2*(2*a+j+1)-1+c+1)%10=10 ∨
       8+(2*(2*a+j+1)-1+c+d)/10+(2*(2*a+j+1)-1+c+1)%10=14)) ∨
      (j=1 ∧
      (8+(2*(2*a+j+1)-1+c+d)/10+(2*(2*a+j+1)-1+c+1)%10=12 ∨
       8+(2*(2*a+j+1)-1+c+d)/10+(2*(2*a+j+1)-1+c+1)%10=16))) :
    c=a/2 ∧
      8+(2*(2*a+j+1)-1+c+d)/10+(2*(2*a+j+1)-1+c+1)%10=
        10+4*(a%2)+2*j := by
  rcases small_options a ha with rfl|rfl|rfl|rfl <;>
    rcases bit_options j hj with rfl|rfl <;>
    rcases bit_options c hc with rfl|rfl <;>
    rcases bit_options d hd with rfl|rfl <;> simp_all

private theorem seventh_digit (a j c : Nat) (ha : a≤3) (hj : j≤1) (hc : c≤1)
    (h : (j=0 ∧
      ((10+4*(a%2)+2*j+c)%10+(10+4*(a%2)+2*j+1)%10=1 ∨
       (10+4*(a%2)+2*j+c)%10+(10+4*(a%2)+2*j+1)%10=10)) ∨
      (j=1 ∧
      ((10+4*(a%2)+2*j+c)%10+(10+4*(a%2)+2*j+1)%10=5 ∨
       (10+4*(a%2)+2*j+c)%10+(10+4*(a%2)+2*j+1)%10=14))) : c=a%2 := by
  rcases small_options a ha with rfl|rfl|rfl|rfl <;>
    rcases bit_options j hj with rfl|rfl <;>
    rcases bit_options c hc with rfl|rfl <;> simp_all

private theorem eighth_value (a j : Nat) (ha : a≤3) (hj : j≤1) :
    (10+4*(a%2)+2*j+a%2)%10+(10+4*(a%2)+2*j+1)%10=
      1+9*(a%2)+4*j := by
  rcases small_options a ha with rfl|rfl|rfl|rfl <;>
    rcases bit_options j hj with rfl|rfl <;> decide

private theorem f_range (a j f : Nat) (ha : a≤3) (hj : j≤1)
    (hf : f=2*a+j+1) : 1≤f ∧ f≤8 := by omega

private theorem g_expand (a j : Nat) : 9+(2*a+j+1)=10+2*a+j := by omega

private theorem h_expand (a j c : Nat) : 2*(2*a+j+1)-1+c=4*a+2*j+1+c := by omega


/-- The two binary digits of the same genuine phase3 predecessor are
the actual phase5 and phase7 prefix carries. -/
theorem phase3_carry_digits
    (r : Nat) (R : Nat → List Nat) (P3 P9 : List Nat) (j : Nat)
    (hj : j≤1)
    (hrec : RecurrenceProfile r R P3 P9 j)
    (hsteps : ∀ t, 5≤t → t<9 →
      Accept (rightFrameAtCut r t) (wordAt r t++R t) (wordAt r (t+1)++R (t+1))) :
    CarryDigitsProfile r R P3 j := by
  obtain ⟨Q3,Q4,Q5,Q6,Q7,Q8,a,F,G,H,I,V,hP3,ha,hc3,_h4,_hq4,
    h5,_hq5,h6,h7,_hq7,_hcrop7,h8,h9,_hc9,hF,hG,hH,hI,hV,hIoptions⟩ := hrec
  have e5 := hsteps 5 (by decide) (by decide)
  have e6 := hsteps 6 (by decide) (by decide)
  have e7 := hsteps 7 (by decide) (by decide)
  have e8 := hsteps 8 (by decide) (by decide)
  have e5' : Accept (rightFrameAtCut r 5) (Q5++[G,18,10,3,6,5,2])
      (wordAt r 6++R 6) := by rw [←h5]; exact e5
  have e6' : Accept (rightFrameAtCut r 6) (Q6++[H,18,1,7,12,10,4])
      (wordAt r 7++R 7) := by rw [←h6]; exact e6
  have e7' : Accept (rightFrameAtCut r 7) (Q7++[I,10,8,10,4,5])
      (wordAt r 8++R 8) := by rw [←h7]; exact e7
  have e8' : Accept (rightFrameAtCut r 8) (Q8++[V,1,18,0,9,10,10])
      (wordAt r 9++R 9) := by rw [←h8]; exact e8
  let c5 := exitCarry Q5 (lowInAt r 5)
  let c6 := exitCarry Q6 (lowInAt r 6)
  let c7 := exitCarry Q7 (lowInAt r 7)
  let c8 := exitCarry Q8 (lowInAt r 8)
  have hc5 : c5≤1 := prefix_bound r 5 Q5 [G,18,10,3,6,5,2]
    (wordAt r 6++R 6) e5'
  have hc6 : c6≤1 := prefix_bound r 6 Q6 [H,18,1,7,12,10,4]
    (wordAt r 7++R 7) e6'
  have hc7 : c7≤1 := prefix_bound r 7 Q7 [I,10,8,10,4,5]
    (wordAt r 8++R 8) e7'
  have hc8 : c8≤1 := prefix_bound r 8 Q8 [V,1,18,0,9,10,10]
    (wordAt r 9++R 9) e8'
  have hFbounds := f_range a j F ha hj hF
  have hHform : H=2*F-1+c5 := by
    rw [hH,hG]
    exact fifth_value F c5 hFbounds.1 hFbounds.2 hc5
  have hIform :
      I=8+(2*(2*a+j+1)-1+c5+c6)/10+(2*(2*a+j+1)-1+c5+1)%10 := by
    rw [hI,hHform,hF]
  have hdigits := fifth_digit a j c5 c6 ha hj hc5 hc6
    (by simpa only [hIform] using hIoptions)
  have hc5value : c5=a/2 := hdigits.1
  have hIvalue : I=10+4*(a%2)+2*j := hIform.trans hdigits.2
  have hVbound : V≤18 := e8'.1 V (by simp)
  let D := 1+(V+c8)/10+V%10
  have hw8 := existingEightAfterCropWindow8 r (Q8++[V,1,18,0,9,10,10])
    (wordAt r 9++R 9) e8'
  obtain ⟨Q9,hQ9⟩ := even_window_split Q8 [1,18,0,9,10,10] V
    (lowInAt r 8) 0 4 (highAAt r 8)
  have hX9 : wordAt r 9++R 9=Q9++[D,10,9,10,0,2] := by
    have hh := hQ9.symm.trans hw8
    change Q9++evenTail [V,1,18,0,9,10,10] c8 0 4=(wordAt r 9++R 9)++[5] at hh
    rw [extended_image8 V c8 hVbound hc8] at hh
    have he : (Q9++[D,10,9,10,0,2])++[5]=(wordAt r 9++R 9)++[5] := by
      simpa only [D,List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right he).symm
  have hsame9 : Q9++[D]=P9++[2+4*j] := by
    have hh : (Q9++[D])++[10,9,10,0,2]=(P9++[2+4*j])++[10,9,10,0,2] := by
      simpa only [List.append_assoc,List.singleton_append] using hX9.symm.trans h9
    exact List.append_cancel_right hh
  have hD : D=2+4*j := last_cell_eq Q9 P9 D (2+4*j) hsame9
  have hVoptions := ninth_inverse V c8 j hVbound hc8 hj hD
  have hVform :
      V=(10+4*(a%2)+2*j+c7)%10+(10+4*(a%2)+2*j+1)%10 := by
    rw [hV,hIvalue]
  have hc7value : c7=a%2 := seventh_digit a j c7 ha hj hc7
    (by simpa only [hVform] using hVoptions)
  have hVvalue : V=1+9*(a%2)+4*j := by
    rw [hVform,hc7value]
    exact eighth_value a j ha hj
  have hGvalue : G=10+2*a+j := by
    rw [hG,hF]
    exact g_expand a j
  have hHvalue : H=4*a+2*j+1+a/2 := by
    rw [hHform,hF,hc5value]
    exact h_expand a j (a/2)
  refine ⟨Q3,Q5,Q6,Q7,Q8,a,hP3,ha,hc3,?_,hc5value,?_,?_,hc7value,?_⟩
  · simpa only [hGvalue] using h5
  · simpa only [hHvalue] using h6
  · simpa only [hIvalue] using h7
  · simpa only [hVvalue] using h8

#print axioms phase3_carry_digits
end NeutralNineCap.EightBulkPhaseThreeCarryDigits
