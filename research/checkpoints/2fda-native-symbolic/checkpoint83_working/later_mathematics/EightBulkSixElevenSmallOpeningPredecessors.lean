import P196.NeutralNineCap.EightBulkSixElevenSmallCarryRecurrence
import P196.NeutralNineCap.EightBulkClosingPrefix
import P196.UniformCapGluing.Core

/-! The genuine phase3 small predecessor restricts two coefficients before
the original [6,11,10,5,5,5,1,4] suffix. The exceptional (9,4) pair is
removed by identifying its complete actual first-prefix window. -/
namespace NeutralNineCap.EightBulkSixElevenSmallOpeningPredecessors
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction N76RootSuffixCarry.Root114Windows
open NeutralNineCap.EightBulkRotation NeutralNineCap.EightBulkCuts
open NeutralNineCap.EightBulkElevenTenThreeFivesPredecessors

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

def PairOptions (v u c : Nat) : Prop :=
  (u=4 ∧ (v=5 ∨ v=6 ∨ v=14 ∨ v=15)) ∨
  (u=13 ∧ (v=5 ∨ v=6 ∨ v=14 ∨ v=15)) ∨
  (u=9 ∧ v=0) ∨ (u=18 ∧ (v=0 ∨ (v=9 ∧ c=1)))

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

private theorem scalar_bit (c : Nat) (hc : c≤1) : c=0 ∨ c=1 := by omega

private theorem third_outer_select (a c : Nat) (ha : a≤18) (hc : c≤1)
    (h : 7+(a+c)/10+(a+1)%10=9) : a=1 ∨ a=10 := by
  by_cases hs : a≤8
  · have hd : (a+c)/10=0 := Nat.div_eq_of_lt (by omega)
    have hm : (a+1)%10=a+1 := Nat.mod_eq_of_lt (by omega)
    rw [hd,hm] at h
    exact Or.inl (by omega)
  · by_cases hn : a=9
    · subst a
      rcases scalar_bit c hc with rfl|rfl <;> simp at h
    · have hd : (a+c)/10=1 := by omega
      have hm : (a+1)%10=a-9 := by omega
      rw [hd,hm] at h
      exact Or.inr (by omega)

private theorem second_outer_select (b c a : Nat) (hb : b≤18) (hc : c≤1)
    (hq : (b+c)/10=1) (ha : a=(b+c)%10+b%10)
    (hopts : a=1 ∨ a=10) :
    (b=10 ∧ c=1 ∧ a=1) ∨ (b=15 ∧ c=0 ∧ a=10) := by
  by_cases hs : b≤9
  · have hb9 : b=9 := by omega
    have hc1 : c=1 := by omega
    subst b
    subst c
    simp only [Nat.reduceAdd,Nat.reduceMod] at ha
    rcases hopts with h1|h10 <;> omega
  · have hm1 : (b+c)%10=b+c-10 := by omega
    have hm2 : b%10=b-10 := by omega
    rw [hm1,hm2] at ha
    rcases hopts with h1|h10
    · exact Or.inl ⟨by omega,by omega,h1⟩
    · exact Or.inr ⟨by omega,by omega,h10⟩

private theorem root_low_select (u c : Nat) (hu : u≤18) (hc : c≤1)
    (h : 6+(u+c)/10+u%10=10) : u=4 ∨ u=13 := by
  by_cases hs : u<10
  · have hm : u%10=u := Nat.mod_eq_of_lt hs
    rw [hm] at h
    have hu4 : u≤4 := by omega
    have hd : (u+c)/10=0 := Nat.div_eq_of_lt (by omega)
    rw [hd] at h
    exact Or.inl (by omega)
  · have hd : (u+c)/10=1 := by omega
    have hm : u%10=u-10 := by omega
    rw [hd,hm] at h
    exact Or.inr (by omega)

private theorem root_high_select (u c : Nat) (hu : u≤18) (hc : c≤1)
    (h : 6+(u+c)/10+u%10=15) : (u=9 ∧ c=0) ∨ u=18 := by
  by_cases hs : u<10
  · have hm : u%10=u := Nat.mod_eq_of_lt hs
    rw [hm] at h
    by_cases hn : u=9
    · subst u
      rcases scalar_bit c hc with rfl|rfl
      · exact Or.inl ⟨rfl,rfl⟩
      · simp at h
    · have hd : (u+c)/10=0 := Nat.div_eq_of_lt (by omega)
      rw [hd] at h
      omega
  · have hd : (u+c)/10=1 := by omega
    have hm : u%10=u-10 := by omega
    rw [hd,hm] at h
    exact Or.inr (by omega)

private theorem third_low_inner (n c : Nat) (hn : n≤18) (hc : c≤1)
    (h : (1+(n+c)/10)%10+n%10≤3) :
    n=0 ∨ n=1 ∨ n=2 ∨ n=10 ∨ n=11 := by
  have hq : (n+c)/10≤1 := by omega
  have hm : (1+(n+c)/10)%10=1+(n+c)/10 :=
    Nat.mod_eq_of_lt (by omega)
  rw [hm] at h
  omega

private theorem third_high_inner (n c : Nat) (hn : n≤18) (hc : c≤1)
    (h : (10+(n+c)/10)%10+(n+1)%10≤3) :
    n=0 ∨ n=1 ∨ n=2 ∨ n=9 ∨ n=10 ∨ n=11 := by
  have hq : (n+c)/10≤1 := by omega
  have hm : (10+(n+c)/10)%10=(n+c)/10 := by omega
  rw [hm] at h
  omega

private theorem low_first_inner (e c n : Nat) (he : e≤18) (hc : c≤1)
    (hq : (e+c)/10=1)
    (hn : n=(e+c)%10+(e+1)%10)
    (hopts : n=0 ∨ n=1 ∨ n=2 ∨ n=10 ∨ n=11) :
    (e=9 ∧ c=1) ∨ e=10 ∨ (e=14 ∧ c=1) ∨ (e=15 ∧ c=0) := by
  by_cases hs : e≤9
  · exact Or.inl ⟨by omega,by omega⟩
  · have hm1 : (e+c)%10=e+c-10 := by omega
    have hm2 : (e+1)%10=e-9 := by omega
    rw [hm1,hm2] at hn
    rcases hopts with h0|h1|h2|h10|h11 <;> omega

private theorem high_first_inner (e c n : Nat) (hc : c≤1)
    (hq : (e+c)/10=0)
    (hn : n=(e+c)%10+(e+1)%10)
    (hopts : n=0 ∨ n=1 ∨ n=2 ∨ n=9 ∨ n=10 ∨ n=11) :
    e=0 ∨ e=4 ∨ (e=5 ∧ c=0) ∨ (e=9 ∧ c=0) := by
  have he9 : e≤9 := by omega
  by_cases h9 : e=9
  · exact Or.inr (Or.inr (Or.inr ⟨h9,by omega⟩))
  · have hm1 : (e+c)%10=e+c := Nat.mod_eq_of_lt (by omega)
    have hm2 : (e+1)%10=e+1 := Nat.mod_eq_of_lt (by omega)
    rw [hm1,hm2] at hn
    rcases hopts with h0|h1|h2|h9|h10|h11 <;> omega

private theorem four_predecessor (v c d e : Nat) (hv : v≤18)
    (hc : c≤1)
    (he : e=4+(v+c)/10+v%10)
    (hopts : (e=9 ∧ d=1) ∨ e=10 ∨ (e=14 ∧ d=1) ∨ (e=15 ∧ d=0)) :
    (v=5 ∨ v=6 ∨ v=14 ∨ v=15) ∨ (v=9 ∧ c=1 ∧ d=1) := by
  by_cases hs : v≤8
  · have hq : (v+c)/10=0 := Nat.div_eq_of_lt (by omega)
    have hm : v%10=v := Nat.mod_eq_of_lt (by omega)
    rw [hq,hm] at he
    rcases hopts with h9|h10|h14|h15 <;> omega
  · by_cases h9 : v=9
    · subst v
      rcases scalar_bit c hc with rfl|rfl <;>
        simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at he
      · rcases hopts with h9|h10|h14|h15 <;> omega
      · rcases hopts with h9|h10|h14|h15 <;> omega
    · have hq : (v+c)/10=1 := by omega
      have hm : v%10=v-10 := by omega
      rw [hq,hm] at he
      rcases hopts with h9|h10|h14|h15 <;> omega

private theorem thirteen_predecessor (v c d e : Nat) (hv : v≤18)
    (hc : c≤1)
    (he : e=3+(v+c)/10+(v+1)%10)
    (hopts : (e=9 ∧ d=1) ∨ e=10 ∨ (e=14 ∧ d=1) ∨ (e=15 ∧ d=0)) :
    v=5 ∨ v=6 ∨ v=14 ∨ v=15 := by
  by_cases hs : v≤8
  · have hq : (v+c)/10=0 := Nat.div_eq_of_lt (by omega)
    have hm : (v+1)%10=v+1 := Nat.mod_eq_of_lt (by omega)
    rw [hq,hm] at he
    rcases hopts with h9|h10|h14|h15 <;> omega
  · by_cases h9 : v=9
    · subst v
      have hq : (9+c)/10≤1 := by omega
      simp only [Nat.reduceAdd,Nat.reduceMod] at he
      rcases hopts with h9|h10|h14|h15 <;> omega
    · have hq : (v+c)/10=1 := by omega
      have hm : (v+1)%10=v-9 := by omega
      rw [hq,hm] at he
      rcases hopts with h9|h10|h14|h15 <;> omega

private theorem nine_predecessor (v c d e : Nat)
    (hq : (v+c)/10=0) (he : e=9+v%10)
    (hreset : (e+d)/10=0) : v=0 := by
  have hv9 : v≤9 := by omega
  have hm : v%10=v := Nat.mod_eq_of_lt (by omega)
  rw [hm] at he
  omega

private theorem eighteen_predecessor (v c d e : Nat) (hv : v≤18)
    (hc : c≤1)
    (he : e=8+(v+c)/10+(v+1)%10)
    (hopts : e=0 ∨ e=4 ∨ (e=5 ∧ d=0) ∨ (e=9 ∧ d=0)) :
    v=0 ∨ (v=9 ∧ c=1) := by
  by_cases hs : v≤8
  · have hq : (v+c)/10=0 := Nat.div_eq_of_lt (by omega)
    have hm : (v+1)%10=v+1 := Nat.mod_eq_of_lt (by omega)
    rw [hq,hm] at he
    rcases hopts with h0|h4|h5|h9 <;> omega
  · by_cases h9 : v=9
    · subst v
      rcases scalar_bit c hc with rfl|rfl <;>
        simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at he
      · rcases hopts with h0|h4|h5|h9 <;> omega
      · exact Or.inr ⟨rfl,rfl⟩
    · have hq : (v+c)/10=1 := by omega
      have hm : (v+1)%10=v-9 := by omega
      rw [hq,hm] at he
      rcases hopts with h0|h4|h5|h9 <;> omega

private theorem four_low_mod (q : Nat) (hq : q≤1) : (4+q)%10=4+q :=
  Nat.mod_eq_of_lt (by omega)

private theorem thirteen_low_mod (q : Nat) (hq : q≤1) : (13+q)%10=3+q := by omega

private theorem eighteen_low_mod (q : Nat) (hq : q≤1) : (18+q)%10=8+q := by omega

private theorem root_image (v u c : Nat) (hv : v≤18) (hu : u≤18) (hc : c≤1) :
    evenTail [v,u,6,11,10,5,5,5,1,4] c 1 0=
      [(u+(v+c)/10)%10+(v+u/10)%10,
       6+(u+(v+c)/10)/10+u%10,8,3,6,10,10,6,5,5] := by
  have hq : (v+c)/10≤1 := by omega
  have hqq : (u+(v+c)/10)/10≤1 := by omega
  have hd : (6+(u+(v+c)/10)/10)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm : (6+(u+(v+c)/10)/10)%10=6+(u+(v+c)/10)/10 :=
    Nat.mod_eq_of_lt (by omega)
  simp [evenTail,digits,exitCarry,hd,hm]

private theorem second_image (e b c : Nat)
    (hq : (b+(e+c)/10)/10=1) :
    oddTail [e,b,8,3,6,10,10,6,5] c 5=
      [(e+c)%10+(e+b/10)%10,
       (b+(e+c)/10)%10+b%10,17,6,13,1,1,13,10,10] := by
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hq]

private theorem third_image (n a c : Nat) (hn : n≤18) (ha : a≤18) (hc : c≤1) :
    evenTail [n,a,17,6,13,1,1,13,10] c 1 0=
      [(a+(n+c)/10)%10+(n+(a+1)/10)%10,
       7+(a+(n+c)/10)/10+(a+1)%10,14,10,5,2,5,5,2] := by
  have hq : (n+c)/10≤1 := by omega
  have hqq : (a+(n+c)/10)/10≤1 := by omega
  have hd : (17+(a+(n+c)/10)/10)/10=1 := by omega
  have hm : (17+(a+(n+c)/10)/10)%10=7+(a+(n+c)/10)/10 := by omega
  simp [evenTail,digits,exitCarry,hd,hm]

private theorem full_four_nine_window (P : List Nat) (hone : exitCarry P 1=1) :
    window (P++[9,4,6,11,10,5,5,5,1,4]) 1 1
      [exitCarry (P++[9,4,6,11,10,5,5,5,1,4]) 1] [9] [] =
      window P 1 0 [0] [9] []++[14,10,8,3,6,10,10,6,5,5] := by
  have hx : exitCarry (P++[9,4,6,11,10,5,5,5,1,4]) 1=0 := by
    simp [exit_append,hone,exitCarry]
  have hlo : digits (P++[9,4,6,11,10,5,5,5,1,4]) 1=
      digits P 1++[0,5,6,1,1,6,5,5,1,4] := by
    simp [digits_append,hone,digits]
  have hhi : (digits (P++[9,4,6,11,10,5,5,5,1,4]).reverse 1).reverse=
      (digits P.reverse 0).reverse++[9,4,7,2,0,5,5,5,1,5] := by
    simp [List.reverse_append,digits_append,exitCarry,digits]
  have hz := N76UniformCapGluing.zip_uniform_join
    (digits P 1++[0]) ([9]++(digits P.reverse 0).reverse)
    [5,6,1,1,6,5,5,1,4,0] [9,4,7,2,0,5,5,5,1,5] 0 0
    (by simp [digits_length,Nat.add_comm])
  have hz' : List.zipWith (·+·)
      (digits P 1++[0,5,6,1,1,6,5,5,1,4,0])
      ([9]++((digits P.reverse 0).reverse++[9,4,7,2,0,5,5,5,1,5])) =
      window P 1 0 [0] [9] []++[14,10,8,3,6,10,10,6,5,5] := by
    simpa [window,List.append_assoc] using hz
  simpa only [window,hx,hlo,hhi,List.append_nil,
    List.append_assoc,List.cons_append,List.nil_append] using hz'

private theorem actual_four_nine_impossible
    (X : Nat → List Nat) (C J : Nat → Nat)
    (hW : OpeningWindows X C J) (P Q : List Nat)
    (hC0 : C 0=1) (hJ0 : J 0=9)
    (hroot : X 0=P++[9,4,6,11,10,5,5,5,1,4])
    (hrow : X 1=Q++[14,10,8,3,6,10,10,6,5])
    (hone : exitCarry P 1=1) (hq : exitCarry Q 0=1) : False := by
  have hwindow : window P 1 0 [0] [9] []++[14,10,8,3,6,10,10,6,5,5]=
      X 1++[5] := by
    have hh := hW.window0
    rw [hC0,hJ0,hroot] at hh
    simpa only [Nat.zero_add,full_four_nine_window P hone] using hh
  have hsame : window P 1 0 [0] [9] []=Q := by
    have hh : window P 1 0 [0] [9] []++[14,10,8,3,6,10,10,6,5,5]=
        Q++[14,10,8,3,6,10,10,6,5,5] := by
      simpa only [hrow,List.append_assoc,List.cons_append,List.nil_append] using hwindow
    exact List.append_cancel_right hh
  have hP : bounded P := fun a ha => hW.source_bounded 0 (by decide) a (by
    rw [hroot]
    exact List.mem_append_left _ ha)
  have hQ : bounded Q := fun a ha => hW.source_bounded 1 (by decide) a (by
    rw [hrow]
    exact List.mem_append_left _ ha)
  have hzero := EightBulkClosingPrefix.one_prefix_zero_window_exit_zero
    P 9 hP hone (by decide) (by simpa only [hsame] using hQ)
  rw [hsame,hq] at hzero
  exact (by decide : (1 : Nat) ≠ 0) hzero

private theorem actual_small_third (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R) (P : List Nat)
    (hroot : word 0++R 0=P++[6,11,10,5,5,5,1,4]) :
    ∃ Q : List Nat, ∃ a : Nat,
      word 3++R 3=Q++[a,9,14,10,5,2,5,5] ∧ a≤3 := by
  obtain ⟨P3,_P9,_P15,_j,h3,_hc3,_hj,_h15,_hc15,_hlate,_hcor,hrec⟩ :=
    EightBulkSixElevenSmallCarryRecurrence.returning_full_six_eleven_small_carry_recurrence
      k R hk h P hroot
  obtain ⟨Q3,_Q4,_Q5,_Q6,_Q7,_Q8,a,_f,_g,_m,_i,_v,hP3,ha,_rest⟩ := hrec
  refine ⟨Q3,a,?_,ha⟩
  simpa only [hP3,List.append_assoc,List.cons_append,List.nil_append] using h3

private theorem eight_carry_one (c : Nat)
    (h : (8=4 ∧ c=0) ∨ (8=8 ∧ c=1)) : c=1 := by
  rcases h with h4|h8
  · exact False.elim ((by decide : (8 : Nat) ≠ 4) h4.1)
  · exact h8.2

private theorem quotient_bound (x c : Nat) (hx : x≤18) (hc : c≤1) :
    (x+c)/10≤1 := by omega

theorem returning_full_six_eleven_small_opening_pair
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (v u : Nat)
    (hroot : word 0++R 0=P++[v,u,6,11,10,5,5,5,1,4]) :
    PairOptions v u (exitCarry P 1) := by
  let X : Nat → List Nat := fun t => word t++R t
  let C : Nat → Nat := fun t => if t%2=0 then 1 else 0
  have hW : OpeningWindows X C (fun _ => 9) :=
    existingSevenTailOpeningWindows k R hk h
  have hroot6 : word 0++R 0=(P++[v,u])++[6,11,10,5,5,5,1,4] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using hroot
  obtain ⟨Qs,smallA,hs3,hsmallA⟩ := actual_small_third k R hk h (P++[v,u]) hroot6
  change X 3=Qs++[smallA,9,14,10,5,2,5,5] at hs3
  change X 0=P++[v,u,6,11,10,5,5,5,1,4] at hroot
  have hv : v≤18 := hW.source_bounded 0 (by decide) v (by rw [hroot]; simp)
  have hu : u≤18 := hW.source_bounded 0 (by decide) u (by rw [hroot]; simp)
  let c0 := exitCarry P (C 0)
  have hc0 : c0≤1 := prefix_bound X C _ hW 0 (by decide) P _ hroot
  let q0 := (v+c0)/10
  have hq0 : q0≤1 := quotient_bound v c0 hv hc0
  let E := (u+q0)%10+(v+u/10)%10
  let B := 6+(u+q0)/10+u%10
  obtain ⟨P1,hw0⟩ := even_window_split P [u,6,11,10,5,5,5,1,4] v (C 0) 1 0 9
  have h1 : X 1=P1++[E,B,8,3,6,10,10,6,5] := by
    have he := hw0.symm.trans (by simpa only [hroot,Nat.zero_add] using hW.window0)
    change P1++evenTail [v,u,6,11,10,5,5,5,1,4] c0 1 0=X 1++[5] at he
    rw [root_image v u c0 hv hu hc0] at he
    have hh : (P1++[E,B,8,3,6,10,10,6,5])++[5]=X 1++[5] := by
      simpa only [E,B,q0,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hE18 : E≤18 := hW.source_bounded 1 (by decide) E (by rw [h1]; simp)
  have hB18 : B≤18 := hW.source_bounded 1 (by decide) B (by rw [h1]; simp)
  have h1short : word 1++R 1=(P1++[E,B])++[8,3,6,10,10,6,5] := by
    simpa only [X,List.append_assoc,List.cons_append,List.nil_append] using h1
  have hprofile := returning_full_phase_one_three_six_predecessor
    k R hk h (P1++[E,B]) 8 h1short
  have hprefix1 : exitCarry (P1++[E,B]) 0=1 :=
    eight_carry_one _ hprofile.1
  let c1 := exitCarry P1 (C 1)
  have hc1 : c1≤1 := prefix_bound X C _ hW 1 (by decide) P1 _ h1
  let cE := (E+c1)/10
  have hcE : cE≤1 := quotient_bound E c1 hE18 hc1
  have hBreset : (B+cE)/10=1 := by
    rw [exit_append] at hprefix1
    change (B+(E+exitCarry P1 0)/10)/10=1 at hprefix1
    exact hprefix1
  let N := (E+c1)%10+(E+B/10)%10
  let A := (B+cE)%10+B%10
  obtain ⟨P2,hw1⟩ := odd_window_split P1 [E,B,8,3,6,10,10,6,5] (C 1) 5
  have h2 : X 2=P2++[N,A,17,6,13,1,1,13,10] := by
    have he := hw1.symm.trans (by simpa only [h1] using hW.window1)
    change P2++oddTail [E,B,8,3,6,10,10,6,5] c1 5=X 2++[10] at he
    rw [second_image E B c1 hBreset] at he
    have hh : (P2++[N,A,17,6,13,1,1,13,10])++[10]=X 2++[10] := by
      simpa only [N,A,cE,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hN18 : N≤18 := hW.source_bounded 2 (by decide) N (by rw [h2]; simp)
  have hA18 : A≤18 := hW.source_bounded 2 (by decide) A (by rw [h2]; simp)
  let c2 := exitCarry P2 (C 2)
  have hc2 : c2≤1 := prefix_bound X C _ hW 2 (by decide) P2 _ h2
  let cN := (N+c2)/10
  have hcN : cN≤1 := quotient_bound N c2 hN18 hc2
  let a := (A+cN)%10+(N+(A+1)/10)%10
  let D := 7+(A+cN)/10+(A+1)%10
  obtain ⟨P3,hw2⟩ := even_window_split P2 [A,17,6,13,1,1,13,10] N (C 2) 1 0 9
  have h3 : X 3=P3++[a,D,14,10,5,2,5,5] := by
    have he := hw2.symm.trans (by simpa only [h2,Nat.zero_add] using hW.window2)
    change P3++evenTail [N,A,17,6,13,1,1,13,10] c2 1 0=X 3++[2] at he
    rw [third_image N A c2 hN18 hA18 hc2] at he
    have hh : (P3++[a,D,14,10,5,2,5,5])++[2]=X 3++[2] := by
      simpa only [a,D,cN,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hD9 : D=9 := by
    have hh : ((P3++[a])++[D])++[14,10,5,2,5,5]=
        ((Qs++[smallA])++[9])++[14,10,5,2,5,5] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using h3.symm.trans hs3
    exact last_cell_eq (P3++[a]) (Qs++[smallA]) D 9 (List.append_cancel_right hh)
  have hasmall : a≤3 := by
    have hh : (P3++[a])++[9,14,10,5,2,5,5]=
        (Qs++[smallA])++[9,14,10,5,2,5,5] := by
      simpa only [hD9,List.append_assoc,List.cons_append,List.nil_append] using h3.symm.trans hs3
    have he := last_cell_eq P3 Qs a smallA (List.append_cancel_right hh)
    rw [he]
    exact hsmallA
  have hAoptions := third_outer_select A cN hA18 hcN hD9
  have hBoptions := second_outer_select B cE A hB18 hcE hBreset rfl hAoptions
  change PairOptions v u c0
  rcases hBoptions with ⟨hB,hEreset,hA⟩|⟨hB,hEreset,hA⟩
  · have hNsmall : (1+(N+c2)/10)%10+N%10≤3 := by
      simpa only [a,cN,hA,Nat.reduceAdd,Nat.reduceDiv,Nat.add_zero] using hasmall
    have hNoptions := third_low_inner N c2 hN18 hc2 hNsmall
    have hNformula : N=(E+c1)%10+(E+1)%10 := by
      simp only [N,hB,Nat.reduceDiv]
    have hEoptions := low_first_inner E c1 N hE18 hc1 hEreset hNformula hNoptions
    have huoptions := root_low_select u q0 hu hq0 hB
    rcases huoptions with hu4|hu13
    · have hEformula : E=4+q0+v%10 := by
        simp only [E,hu4,Nat.reduceDiv,Nat.add_zero,four_low_mod q0 hq0]
      have hvoptions := four_predecessor v c0 c1 E hv hc0 hEformula hEoptions
      rcases hvoptions with hvnormal|⟨hv9,hc01,hc11⟩
      · exact Or.inl ⟨hu4,hvnormal⟩
      · have hE14 : E=14 := by
          simp only [E,q0,hv9,hu4,hc01,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
        exact False.elim (actual_four_nine_impossible X C (fun _ => 9) hW P P1
          rfl rfl (by simpa only [hv9,hu4] using hroot)
          (by simpa only [hE14,hB] using h1) hc01 hc11)
    · have hEformula : E=3+q0+(v+1)%10 := by
        simp only [E,hu13,Nat.reduceDiv,thirteen_low_mod q0 hq0]
      have hvoptions := thirteen_predecessor v c0 c1 E hv hc0 hEformula hEoptions
      exact Or.inr (Or.inl ⟨hu13,hvoptions⟩)
  · have hNsmall : (10+(N+c2)/10)%10+(N+1)%10≤3 := by
      simpa only [a,cN,hA,Nat.reduceAdd,Nat.reduceDiv] using hasmall
    have hNoptions := third_high_inner N c2 hN18 hc2 hNsmall
    have hNformula : N=(E+c1)%10+(E+1)%10 := by
      simp only [N,hB,Nat.reduceDiv]
    have hEoptions := high_first_inner E c1 N hc1 hEreset hNformula hNoptions
    have huoptions := root_high_select u q0 hu hq0 hB
    rcases huoptions with ⟨hu9,hqzero⟩|hu18
    · have hEformula : E=9+v%10 := by
        simp only [E,hu9,hqzero,Nat.reduceDiv,Nat.add_zero,Nat.reduceMod]
      have hv0 := nine_predecessor v c0 c1 E hqzero hEformula hEreset
      exact Or.inr (Or.inr (Or.inl ⟨hu9,hv0⟩))
    · have hEformula : E=8+q0+(v+1)%10 := by
        simp only [E,hu18,Nat.reduceDiv,eighteen_low_mod q0 hq0]
      have hvoptions := eighteen_predecessor v c0 c1 E hv hc0 hEformula hEoptions
      exact Or.inr (Or.inr (Or.inr ⟨hu18,hvoptions⟩))

theorem returning_cap_six_eleven_small_opening_pair
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (v u : Nat)
    (hroot : R 0=P++[v,u,6,11,10,5,5,5,1,4]) :
    PairOptions v u (exitCarry (word 0++P) 1) := by
  have hfull : word 0++R 0=(word 0++P)++[v,u,6,11,10,5,5,5,1,4] := by
    rw [hroot,List.append_assoc]
  exact returning_full_six_eleven_small_opening_pair k R hk h (word 0++P) v u hfull

#print axioms returning_full_six_eleven_small_opening_pair
#print axioms returning_cap_six_eleven_small_opening_pair
end NeutralNineCap.EightBulkSixElevenSmallOpeningPredecessors
