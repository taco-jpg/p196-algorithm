import P196.NeutralNineCap.EightBulkSeventeenTwelveSixthClosing
import P196.NeutralNineCap.EightBulkNineThirteenTail

/-! The lower endpoint4 of the original sixth-coefficient interval is
incompatible with the actual closing prefix. The high pad at phase302
is retained. A leading source9 permits comparison with the existing
neutral-prefix lemma without changing the returned family. -/
namespace NeutralNineCap.EightBulkSeventeenTwelveFourBoundary
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76RootSuffixObstruction
open NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkSeventeenTwelveSixthClosing
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

private theorem middle_two (T m : Nat) (hT : 2≤T) (_hm : m≤1)
    (hreset : (T+m)/10=0)
    (hout : 4=(T+m)%10+T%10) : T=2 ∧ m=0 := by
  have hs : T+m<10 := by omega
  have ht : T<10 := by omega
  have hmod : (T+m)%10=T+m := Nat.mod_eq_of_lt hs
  have hmodT : T%10=T := Nat.mod_eq_of_lt ht
  rw [hmod,hmodT] at hout
  omega

private theorem source_nine (z x l : Nat)
    (hz : z=3 ∨ z=12) (hx : x≤18) (hl : l≤1)
    (he : 2=(z+(x+l)/10)%10+(x+z/10)%10) :
    z=12 ∧ x=9 ∧ l=0 := by
  have hq : (x+l)/10≤1 := by omega
  rcases hz with rfl|rfl
  · have hm : (3+(x+l)/10)%10=3+(x+l)/10 :=
      Nat.mod_eq_of_lt (by omega)
    rw [hm] at he
    omega
  · have hm : (12+(x+l)/10)%10=2+(x+l)/10 := by omega
    have hq0 : (x+l)/10=0 := by omega
    have hx9 : x=9 := by omega
    have hl0 : l=0 := by omega
    exact ⟨rfl,hx9,hl0⟩

private def headRest (A : List Nat) : List Nat :=
  List.zipWith (· + ·) (digits A 1++[9])
    (digits (9::A).reverse 1).reverse

private theorem head_window (A : List Nat) (J : Nat) :
    window (9::A) 1 1 [9] [J] []=J::headRest A := by
  simp only [window,headRest,digits,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,
    List.cons_append,List.singleton_append,List.append_nil,
    List.zipWith_cons_cons,Nat.zero_add]

private theorem leading_nine_neutral_exit (P : List Nat) (J : Nat)
    (hhead : ∃ A, P=9::A) (hJ : J≤9)
    (hP : bounded P) (hzero : exitCarry P 1=0)
    (hB : bounded (window P 1 1 [9] [J] [])) :
    exitCarry (window P 1 1 [9] [J] []) 0=1 := by
  rcases hhead with ⟨A,rfl⟩
  have hrest : bounded (headRest A) := by
    intro x hx
    apply hB x
    rw [head_window]
    exact List.mem_cons_of_mem J hx
  have hB9 : bounded (window (9::A) 1 1 [9] [9] []) := by
    rw [head_window]
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with h9|hx
    · omega
    · exact hrest x hx
  have hn := EightBulkNineThirteenTail.neutral_prefix_window_exit_one
    (9::A) hP hzero hB9
  have hJ0 : J/10=0 := Nat.div_eq_of_lt (by omega)
  simpa only [head_window,exitCarry,Nat.add_zero,hJ0,Nat.reduceDiv] using hn

private theorem closing_four_window (P : List Nat) (a J : Nat)
    (ha : a=2 ∨ a=11) (hP : exitCarry P 1=0) :
    window (P++[9,12,a,6,9,10]) 1 1
      [exitCarry (P++[9,12,a,6,9,10]) 1] [J] [] =
      window P 1 1 [9] [J] []++[2,5,8,16,0,2] := by
  rcases ha with rfl|rfl
  · have he : exitCarry (P++[9,12,2,6,9,10]) 1=1 := by
      simp [exit_append,hP,exitCarry]
    have hlo : digits (P++[9,12,2,6,9,10]) 1=
        digits P 1++[9,2,3,6,9,0] := by
      simp [digits_append,hP,digits]
    have hhi : (digits (P++[9,12,2,6,9,10]).reverse 1).reverse=
        (digits P.reverse 1).reverse++[0,2,2,7,0,1] := by
      simp [List.reverse_append,digits_append,exitCarry,digits]
    have hz := zip_uniform_join
      (digits P 1++[9]) ([J]++(digits P.reverse 1).reverse)
      [2,3,6,9,0,1] [0,2,2,7,0,1] 0 0
      (by simp [digits_length,Nat.add_comm])
    have hz' : List.zipWith (·+·) (digits P 1++[9,2,3,6,9,0,1])
        ([J]++((digits P.reverse 1).reverse++[0,2,2,7,0,1])) =
        window P 1 1 [9] [J] []++[2,5,8,16,0,2] := by
      simpa [window,List.append_assoc] using hz
    simpa only [window,he,hlo,hhi,List.append_nil,List.append_assoc,
      List.cons_append,List.nil_append] using hz'
  · have he : exitCarry (P++[9,12,11,6,9,10]) 1=1 := by
      simp [exit_append,hP,exitCarry]
    have hlo : digits (P++[9,12,11,6,9,10]) 1=
        digits P 1++[9,2,2,7,9,0] := by
      simp [digits_append,hP,digits]
    have hhi : (digits (P++[9,12,11,6,9,10]).reverse 1).reverse=
        (digits P.reverse 1).reverse++[0,3,1,7,0,1] := by
      simp [List.reverse_append,digits_append,exitCarry,digits]
    have hz := zip_uniform_join
      (digits P 1++[9]) ([J]++(digits P.reverse 1).reverse)
      [2,2,7,9,0,1] [0,3,1,7,0,1] 0 0
      (by simp [digits_length,Nat.add_comm])
    have hz' : List.zipWith (·+·) (digits P 1++[9,2,2,7,9,0,1])
        ([J]++((digits P.reverse 1).reverse++[0,3,1,7,0,1])) =
        window P 1 1 [9] [J] []++[2,5,8,16,0,2] := by
      simpa [window,List.append_assoc] using hz
    simpa only [window,he,hlo,hhi,List.append_nil,List.append_assoc,
      List.cons_append,List.nil_append] using hz'

/-- Exclude the lower endpoint4 using the original closing pair. -/
theorem returning_full_not_four_seventeen_twelve
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P0 : List Nat)
    (hroot : word 0++R 0=P0++[4,10,17,12,1,4]) : False := by
  obtain ⟨_,hp⟩ := returning_full_seventeen_twelve_sixth_closing k R hk h P0 4 hroot
  obtain ⟨P,V,a,z,x,T,hX,hY,ha,hz,hT,hTf,hreset,hv⟩ := hp
  obtain ⟨hXb,hYb,_,he,_⟩ := thirdTenClosingWindows k R hk h
  change window (word (304*k-2)++R (304*k-2)) 1 1
    [exitCarry (word (304*k-2)++R (304*k-2)) 1] [highA 302] []=
    (word (304*k-1)++R (304*k-1))++[2] at he
  have hPb : bounded P := by
    intro t ht
    apply hXb t
    change t∈word (304*k-2)++R (304*k-2)
    rw [hX]
    exact List.mem_append_left _ ht
  have hVb : bounded V := by
    intro t ht
    apply hYb t
    change t∈word (304*k-1)++R (304*k-1)
    rw [hY]
    exact List.mem_append_left _ ht
  have hx : x≤18 := hXb x (by rw [hX]; simp)
  have hl : exitCarry P 1≤1 := exit_bound P 1 (by decide) hPb
  have hm : exitCarry V 0≤1 := exit_bound V 0 (by decide) hVb
  have hreset' : (T+exitCarry V 0)/10=0 := by
    simpa only [exit_append,exitCarry] using hreset
  obtain ⟨hT2,hm0⟩ := middle_two T (exitCarry V 0) hT hm hreset' hv
  have htwo : 2=(z+(x+exitCarry P 1)/10)%10+(x+z/10)%10 :=
    hT2.symm.trans hTf
  obtain ⟨hz12,hx9,hP0⟩ := source_nine z x (exitCarry P 1) hz hx hl htwo
  have hX' : word (304*k-2)++R (304*k-2)=P++[9,12,a,6,9,10] := by
    simpa only [hx9,hz12] using hX
  have hY' : word (304*k-1)++R (304*k-1)=V++[2,5,8,16,0] := by
    simpa only [hT2] using hY
  rw [hX',closing_four_window P a (highA 302) ha hP0,hY'] at he
  have hcat : window P 1 1 [9] [highA 302] []++[2,5,8,16,0,2]=
      V++[2,5,8,16,0,2] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
  have hprefix : window P 1 1 [9] [highA 302] []=V :=
    List.append_cancel_right hcat
  have hw : word (304*k-2)=[9,0,16,5,8,3,11,14] := by
    have hr : (304*k-2)%304=302 := by omega
    simp only [word,shift,phase,hr] <;> rfl
  have hPlen : 2≤P.length := by
    have hh := congrArg List.length hX'
    simp only [hw,List.length_append,List.length_cons,List.length_nil] at hh
    omega
  have hPn : P≠[] := by
    intro hn
    simp only [hn,List.length_nil] at hPlen
    omega
  have hhead : ∃ A, P=9::A := by
    cases P with
    | nil => exact False.elim (hPn rfl)
    | cons u us =>
      have hh : 9::([0,16,5,8,3,11,14]++R (304*k-2))=
          u::(us++[9,12,a,6,9,10]) := by
        simpa only [hw,List.cons_append] using hX'
      have hu : 9=u := (List.cons.inj hh).1
      exact ⟨us,by rw [←hu]⟩
  have hB : bounded (window P 1 1 [9] [highA 302] []) := by
    rw [hprefix]
    exact hVb
  have hf := leading_nine_neutral_exit P (highA 302) hhead (by decide) hPb hP0 hB
  rw [hprefix] at hf
  omega

theorem returning_cap_not_four_seventeen_twelve
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P0 : List Nat) (hroot : R 0=P0++[4,10,17,12,1,4]) : False := by
  apply returning_full_not_four_seventeen_twelve k R hk h (word 0++P0)
  simp only [hroot,List.append_assoc]

#print axioms returning_full_not_four_seventeen_twelve
#print axioms returning_cap_not_four_seventeen_twelve
end NeutralNineCap.EightBulkSeventeenTwelveFourBoundary
