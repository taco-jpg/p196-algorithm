import Lean.PrivateName
import P196.NeutralNineCap.EightBulkFiveFiveTwoCrop
import P196.NeutralNineCap.EightBulkSixSixCorridor

/-! A correlated predecessor restriction for the original13,5,5,5,1,4 root.
The actual opening prefix and accepted phase5 six-six corridor force a
specific sequence of longer rows. The actual final prefix removes14 from
the opening choices. All prefixes belong to the original returned family. -/
namespace NeutralNineCap.EightBulkThirteenThreeFivesPredecessors
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction N76RootSuffixCarry.Root114Windows
open NeutralNineCap.EightBulkRotation NeutralNineCap.EightBulkCuts
open NeutralNineCap.EightBulkFiveFivePredecessors
open NeutralNineCap.EightBulkFiveFiveClosing
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

def RootOptions (w c A : Nat) : Prop :=
  (w=0 ∧ A=4) ∨ (w=5 ∧ A=9) ∨ (w=9 ∧ c=1 ∧ A=4)

def OpeningProfile (R : Nat → List Nat) (A : Nat) : Prop :=
  ∃ P1 P2 P3 P4 P5 P6 : List Nat,
    word 1++R 1=P1++[A,9,10,10,6,5] ∧ exitCarry P1 0=0 ∧
    word 2++R 2=P2++[9,9,1,1,13,10] ∧ exitCarry P2 1=0 ∧
    word 3++R 3=P3++[18,10,2,5,5] ∧ exitCarry P3 0=0 ∧
    word 4++R 4=P4++[17,1,5,10,10] ∧
    word 5++R 5=P5++[9,6,6,2] ∧ exitCarry P5 0=1 ∧
    word 6++R 6=P6++[9,13,12,4] ∧ exitCarry P6 1=0

private theorem div_one (a : Nat) (ha : 10≤a) (hb : a≤19) :
    a/10=1 := by omega
private theorem mod_large (a : Nat) (ha : 10≤a) (hb : a≤19) :
    a%10=a-10 := by omega
private theorem bit_options (c : Nat) (hc : c≤1) : c=0 ∨ c=1 := by omega
private theorem quotient_bound (a c : Nat) (ha : a≤18) (hc : c≤1) :
    (a+c)/10≤1 := by omega
private theorem first_lower (q m : Nat) : 3≤3+q+m := by omega
private theorem nine_exit_reset (q : Nat) (h : (9+q)/10=0) : q=0 := by omega
private theorem reset_lt (a c : Nat) (h : (a+c)/10=0) : a+c<10 := by omega
private theorem reset_bound (a c : Nat) (h : (a+c)/10=0) : a≤9 := by omega
private theorem nine_reset (c : Nat) (h : (9+c)/10=0) : c=0 := by omega
private theorem carry_lower (a c : Nat) (hc : c≤1)
    (h : (a+c)/10=1) : 9≤a := by omega

private theorem image0 (w c : Nat) (hw : w≤18) (hc : c≤1) :
    evenTail [w,13,5,5,5,1,4] c 1 0=
      [3+(w+c)/10+(w+1)%10,9,10,10,6,5,5] := by
  have hq := quotient_bound w c hw hc
  have hd : (13+(w+c)/10)/10=1 := div_one _ (by omega) (by omega)
  have hm : (13+(w+c)/10)%10=3+(w+c)/10 := by omega
  simp [evenTail,digits,exitCarry,hd,hm]

private theorem image1 (A c : Nat) (hz : (A+c)/10=0) :
    oddTail [A,9,10,10,6,5] c 5=
      [(A+c)%10+(A+1)%10,9,1,1,13,10,10] := by
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hz]

private theorem image2 (B c : Nat) (hB : B≤18) (hc : c≤1) :
    evenTail [B,9,1,1,13,10] c 1 0=
      [(9+(B+c)/10)%10+B%10,10+(B+c)/10,2,5,5,2] := by
  have hq := quotient_bound B c hB hc
  have hd : (9+(B+c)/10)/10=(B+c)/10 := by
    rcases bit_options ((B+c)/10) hq with h0|h1
    · rw [h0]
    · rw [h1]
  have hd1 : (1+(B+c)/10)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm1 : (1+(B+c)/10)%10=1+(B+c)/10 := Nat.mod_eq_of_lt (by omega)
  simp [evenTail,digits,exitCarry,hd,hd1,hm1] <;> omega

private theorem image3 (C c : Nat) (hq : (C+c)/10=1) :
    oddTail [C,10,2,5,5] c 2=
      [(C+c)%10+(C+1)%10,1,5,10,10,4] := by
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hq]

private theorem image4 (K c : Nat) (hK : K≤18) (hc : c≤1) :
    evenTail [K,1,5,10,10] c 0 4=
      [1+(K+c)/10+K%10,6,6,2,5] := by
  have hq := quotient_bound K c hK hc
  have hd : (1+(K+c)/10)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm : (1+(K+c)/10)%10=1+(K+c)/10 := Nat.mod_eq_of_lt (by omega)
  simp [evenTail,digits,exitCarry,hd,hm]

private theorem last_cell_eq (P Q : List Nat) (a b : Nat)
    (h : P++[a]=Q++[b]) : a=b := by
  have hh := congrArg (fun L : List Nat => L.getLastD 0) h
  simpa only [List.getLastD_concat] using hh


private def OpeningOptions (w c A : Nat) : Prop :=
  (w=0 ∧ A=4) ∨ (w=5 ∧ A=9) ∨
    (w=9 ∧ c=1 ∧ A=4) ∨ (w=14 ∧ A=9)

private theorem second_lower (A c : Nat) (hA : 3≤A)
    (hz : (A+c)/10=0) :
    7≤(A+c)%10+(A+1)%10 := by
  have hlt := reset_lt A c hz
  have hm : (A+c)%10=A+c := Nat.mod_eq_of_lt hlt
  by_cases h9 : A=9
  · have hc0 : c=0 := by omega
    simp only [h9,hc0,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod]
    decide
  · have hA8 : A≤8 := by omega
    have hm1 : (A+1)%10=A+1 := Nat.mod_eq_of_lt (by omega)
    rw [hm,hm1]
    omega

private theorem second_nine (A c : Nat) (hc : c≤1)
    (hz : (A+c)/10=0) (hB : (A+c)%10+(A+1)%10=9) :
    (A=4 ∨ A=9) ∧ c=0 := by
  have hlt := reset_lt A c hz
  have hm : (A+c)%10=A+c := Nat.mod_eq_of_lt hlt
  by_cases h9 : A=9
  · exact ⟨Or.inr h9,by omega⟩
  · have hA8 : A≤8 := by omega
    have hm1 : (A+1)%10=A+1 := Nat.mod_eq_of_lt (by omega)
    rw [hm,hm1] at hB
    exact ⟨Or.inl (by omega),by omega⟩

private theorem fourth_formula (B c : Nat)
    (hB7 : 7≤B) (hB9 : B≤9) (hc : c≤1) :
    (9+B+c)%10+(9+B+1)%10=2*B+c-1 := by
  have hm : (9+B+c)%10=9+B+c-10 := mod_large _ (by omega) (by omega)
  have hm1 : (9+B+1)%10=9+B+1-10 := mod_large _ (by omega) (by omega)
  rw [hm,hm1]
  omega

private theorem fourth_bounds (B c : Nat)
    (hB7 : 7≤B) (hB9 : B≤9) (hc : c≤1) :
    13≤(9+B+c)%10+(9+B+1)%10 ∧
      (9+B+c)%10+(9+B+1)%10≤18 := by
  rw [fourth_formula B c hB7 hB9 hc]
  constructor <;> omega

private theorem fifth_value (K c : Nat)
    (hK13 : 13≤K) (hK18 : K≤18) (hc : c≤1) :
    1+(K+c)/10+K%10=K-8 := by
  have hd : (K+c)/10=1 := div_one _ (by omega) (by omega)
  have hm : K%10=K-10 := mod_large K (by omega) (by omega)
  rw [hd,hm]
  omega

private theorem selected_second (B c : Nat)
    (hB7 : 7≤B) (hB9 : B≤9) (hc : c≤1)
    (hK : (9+B+c)%10+(9+B+1)%10=17) :
    B=9 ∧ c=0 := by
  rw [fourth_formula B c hB7 hB9 hc] at hK
  constructor <;> omega

private theorem root_opening_options (w c : Nat)
    (hw : w≤18) (hc : c≤1)
    (hA : 3+(w+c)/10+(w+1)%10=4 ∨
      3+(w+c)/10+(w+1)%10=9) :
    OpeningOptions w c (3+(w+c)/10+(w+1)%10) := by
  by_cases hsmall : w≤8
  · have hd : (w+c)/10=0 := Nat.div_eq_of_lt (by omega)
    have hm : (w+1)%10=w+1 := Nat.mod_eq_of_lt (by omega)
    rw [hd,hm] at hA ⊢
    simp only [Nat.add_zero]
    unfold OpeningOptions
    rcases hA with h4|h9
    · exact Or.inl ⟨by omega,by omega⟩
    · exact Or.inr (Or.inl ⟨by omega,by omega⟩)
  · by_cases h9 : w=9
    · have hq : (w+c)/10=c := by
        rcases bit_options c hc with hc0|hc1
        · rw [h9,hc0]
        · rw [h9,hc1]
      have hm : (w+1)%10=0 := by rw [h9]
      rw [hq,hm] at hA ⊢
      simp only [Nat.add_zero]
      unfold OpeningOptions
      exact Or.inr (Or.inr (Or.inl ⟨h9,by rcases hA with h4|hA9 <;> omega,
        by rcases hA with h4|hA9 <;> omega⟩))
    · have hw10 : 10≤w := by omega
      have hd : (w+c)/10=1 := div_one _ (by omega) (by omega)
      have hm : (w+1)%10=w-9 := by
        have hh := mod_large (w+1) (by omega) (by omega)
        omega
      rw [hd,hm] at hA ⊢
      unfold OpeningOptions
      exact Or.inr (Or.inr (Or.inr ⟨by rcases hA with h4|hA9 <;> omega,
        by rcases hA with h4|hA9 <;> omega⟩))

private theorem five_values (a q n : Nat) (h : ClosingOptions 5 a q n) :
    a=12 ∧ n=0 := by
  rcases h with h0|h1|h2|h3|h4|h5|h6|h7|h8 <;> omega

private theorem twelve_mod (q : Nat) (hq : q≤1) : (12+q)%10=2+q := by
  omega

private theorem odd_thirteen_selection (D e : Nat)
    (he : e≤1) (h : 2*D+e=13) : D=6 ∧ e=1 := by
  constructor <;> omega

private theorem closing_last_options (t p : Nat)
    (ht : t≤18) (hp : p≤1)
    (h : 2+(t+p)/10+(t+1)%10=6) : t=3 ∨ t=12 := by
  by_cases hsmall : t≤8
  · have hd : (t+p)/10=0 := Nat.div_eq_of_lt (by omega)
    have hm : (t+1)%10=t+1 := Nat.mod_eq_of_lt (by omega)
    rw [hd,hm] at h
    exact Or.inl (by omega)
  · by_cases h9 : t=9
    · have hm : (t+1)%10=0 := by rw [h9]
      have hd : (t+p)/10≤1 := quotient_bound t p ht hp
      rw [hm] at h
      omega
    · have ht10 : 10≤t := by omega
      have hd : (t+p)/10=1 := div_one _ (by omega) (by omega)
      have hm : (t+1)%10=t-9 := by
        have hh := mod_large (t+1) (by omega) (by omega)
        omega
      rw [hd,hm] at h
      exact Or.inr (by omega)

private theorem closing_low_pad_bound (t p : Nat)
    (ht : t=3 ∨ t=12) (hp : p≤1) : (t+p)%10≤4 := by
  rcases ht with ht3|ht12
  · have hlt : t+p<10 := by omega
    rw [Nat.mod_eq_of_lt hlt]
    omega
  · have hm := mod_large (t+p) (by omega) (by omega)
    rw [hm]
    omega

private theorem aligned_zero_last (K : List Nat) (E : Nat) :
    aligned (K++[E]) 0 0=aligned K 0 (E/10)++
      [(E+exitCarry K 0)%10+E%10] := by
  rw [aligned_append]
  simp [NeutralRunInverse.aligned,digits,exitCarry]

private theorem middle_predecessor_bound (E e : Nat)
    (hE : E≤13) (he : e≤1) (hc : (E+e)/10=1) :
    (E+e)%10+E%10≤7 ∨ (E+e)%10+E%10=9 := by
  have hlo : 9≤E := by omega
  by_cases h9 : E=9
  · have he1 : e=1 := by omega
    apply Or.inr
    rw [h9,he1]
  · have hE10 : 10≤E := by omega
    have hm : (E+e)%10=E+e-10 := mod_large _ (by omega) (by omega)
    have hmE : E%10=E-10 := mod_large E hE10 (by omega)
    rw [hm,hmE]
    exact Or.inl (by omega)

private theorem close_root_options (w c A : Nat)
    (ho : OpeningOptions w c A) (hc : w≤7 ∨ w=9) : RootOptions w c A := by
  rcases ho with h0|h5|h9|h14
  · exact Or.inl h0
  · exact Or.inr (Or.inl h5)
  · exact Or.inr (Or.inr h9)
  · rcases hc with hle|he <;> omega

private theorem split_length_two (p u v : Nat)
    (hvu : v=u+1) (hvp : v=1+(p+2)) : 2≤u := by omega

private theorem low_plus_mod_bound (low n : Nat) (hlow : low≤4) :
    low+n%10≤13 := by
  have hm := Nat.mod_lt n (by decide : 0<10)
  omega

private theorem ten_sum_reset (q : Nat) (h : 10+q=10) : q=0 := by omega

private theorem fifth_upper (K D : Nat) (hK : K≤18) (hD : D=K-8) :
    D≤10 := by omega

private theorem fourth_selected (K D : Nat)
    (hD : D=K-8) (hD9 : D=9) : K=17 := by omega

private theorem closing_outer_bound
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (w : Nat)
    (hroot : word 0++R 0=P++[w,13,5,5,5,1,4]) :
    w≤7 ∨ w=9 := by
  have hshort : word 0++R 0=(P++[w,13])++[5,5,5,1,4] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using hroot
  obtain ⟨U,V,a,hX,_,hY,_,hV,hprefix,hopts⟩ :=
    returning_full_five_five_extended_closing k R hk h (P++[w,13]) 5 hshort
  obtain ⟨ha12,hn0⟩ := five_values a (exitCarry U 1) (exitCarry V 0) hopts
  subst a
  obtain ⟨hXb,hYb,_,_,_⟩ := existingClosingActualWindows k R hk h
  have hUb : bounded U := fun z hz => hXb z (by
    rw [hX]
    exact List.mem_append_left _ hz)
  have hVb : bounded V := fun z hz => hYb z (by
    rw [hY]
    exact List.mem_append_left _ hz)
  let q := exitCarry U 1
  have hq : q≤1 := exit_bound U 1 (by decide) hUb
  change V=window U 1 1 [(12+q)%10] [highA 302] [] at hV
  rw [twelve_mod q hq] at hV
  have hprefix' : aligned V 0 0=[9]++(P++[w,13]) := by
    simpa only [Nat.reduceMod,Nat.reduceAdd,Nat.reduceDiv] using hprefix
  have hVlen : V.length=U.length+1 := by
    rw [hV]
    simp [window,digits_length,Nat.add_comm]
  have hVPlen : V.length=1+(P.length+2) := by
    have hh := congrArg List.length hprefix'
    simpa [NeutralRunInverse.aligned,digits_length,Nat.add_comm,Nat.add_left_comm,
      Nat.add_assoc] using hh
  have hU2 : 2≤U.length := split_length_two P.length U.length V.length hVlen hVPlen
  rcases List.eq_nil_or_concat U with hu0|⟨S,t,hU⟩
  · rw [hu0] at hU2
    exact False.elim ((by decide : ¬(2≤0)) hU2)
  · rw [List.concat_eq_append] at hU
    have ht18 : t≤18 := hUb t (by rw [hU]; simp)
    have hSb : bounded S := fun z hz => hUb z (by
      rw [hU]
      exact List.mem_append_left _ hz)
    let p := exitCarry S 1
    have hp : p≤1 := exit_bound S 1 (by decide) hSb
    let T := window S 1 ((t+1)/10) [(t+p)%10] [highA 302] []
    let D := 2+q+(t+1)%10
    have hVT : V=T++[D] := by
      calc
        V=window U 1 1 [2+q] [highA 302] [] := hV
        _=window (S++[t]) 1 1 [2+q] [highA 302] [] := by rw [hU]
        _=T++[D] := existingThreeFivesPaddedWindow S t 1 (2+q) (highA 302)
    have hTb : bounded T := fun z hz => hVb z (by
      rw [hVT]
      exact List.mem_append_left _ hz)
    have he : exitCarry T 0≤1 := exit_bound T 0 (by decide) hTb
    have hreset : (D+exitCarry T 0)/10=0 := by
      have hh := hn0
      rw [hVT,exit_append] at hh
      change (D+exitCarry T 0)/10=0 at hh
      exact hh
    have hrootimage : aligned T 0 0++[2*D+exitCarry T 0]=
        (([9]++P)++[w])++[13] := by
      have hh : aligned T 0 0++[2*D+exitCarry T 0]=[9]++(P++[w,13]) := by
        calc
          aligned T 0 0++[2*D+exitCarry T 0] =
              aligned (T++[D]) 0 0 :=
            (existingThreeFivesAlignedReset T D hreset).symm
          _=aligned V 0 0 := by rw [hVT]
          _=[9]++(P++[w,13]) := hprefix'
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hh
    have hD13 : 2*D+exitCarry T 0=13 :=
      last_cell_eq _ _ _ _ hrootimage
    obtain ⟨hD6,he1⟩ := odd_thirteen_selection D (exitCarry T 0) he hD13
    have hTprefix : aligned T 0 0=([9]++P)++[w] := by
      have hh : aligned T 0 0++[13]=((([9]++P)++[w])++[13]) := by
        simpa only [hD13] using hrootimage
      exact List.append_cancel_right hh
    have hqt : q=(t+p)/10 := by
      change exitCarry U 1=(t+exitCarry S 1)/10
      simp only [hU,exit_append,exitCarry]
    have htchoice : t=3 ∨ t=12 := by
      have hh : 2+q+(t+1)%10=6 := hD6
      rw [hqt] at hh
      exact closing_last_options t p ht18 hp hh
    have hlow : (t+p)%10≤4 := closing_low_pad_bound t p htchoice hp
    rcases List.eq_nil_or_concat S with hs0|⟨Z,x,hS⟩
    · have hh : 2≤([]++[t]).length := by simpa only [hU,hs0] using hU2
      exact False.elim ((by decide : ¬(2≤1)) hh)
    · rw [List.concat_eq_append] at hS
      let hrev := (t+1)/10
      let low := (t+p)%10
      let K := window Z 1 ((x+hrev)/10) [(x+exitCarry Z 1)%10] [highA 302] []
      let E := low+(x+hrev)%10
      have hTK : T=K++[E] := by
        calc
          T=window S 1 hrev [low] [highA 302] [] := rfl
          _=window (Z++[x]) 1 hrev [low] [highA 302] [] := by rw [hS]
          _=K++[E] := existingThreeFivesPaddedWindow Z x hrev low (highA 302)
      have hKb : bounded K := fun z hz => hTb z (by
        rw [hTK]
        exact List.mem_append_left _ hz)
      have hke : exitCarry K 0≤1 := exit_bound K 0 (by decide) hKb
      have hE13 : E≤13 := low_plus_mod_bound low (x+hrev) hlow
      have hcarry : (E+exitCarry K 0)/10=1 := by
        have hh := he1
        rw [hTK,exit_append] at hh
        change (E+exitCarry K 0)/10=1 at hh
        exact hh
      have hlast : (E+exitCarry K 0)%10+E%10=w := by
        have hh : aligned K 0 (E/10)++[(E+exitCarry K 0)%10+E%10] =
            ([9]++P)++[w] := by
          calc
            aligned K 0 (E/10)++[(E+exitCarry K 0)%10+E%10] =
                aligned (K++[E]) 0 0 := (aligned_zero_last K E).symm
            _=aligned T 0 0 := by rw [hTK]
            _=([9]++P)++[w] := hTprefix
        exact last_cell_eq _ _ _ _ hh
      have hbound := middle_predecessor_bound E (exitCarry K 0) hE13 hke hcarry
      simpa only [hlast] using hbound

private theorem opening_selected
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (w : Nat)
    (hroot : word 0++R 0=P++[w,13,5,5,5,1,4]) :
    ∃ A : Nat, OpeningOptions w (exitCarry P 1) A ∧ OpeningProfile R A := by
  have hbase : word 0++R 0=(P++[w])++[13,5,5,5,1,4] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using hroot
  have hroute := EightBulkFiveFiveTwoCrop.returning_three_fives_crop_routes
    k R hk h (P++[w]) 13 hbase
  rcases hroute with h10|⟨_,Q3,Q5,_,hQ3,hQ3carry,hQ5,hQ5carry,_,_⟩
  · exact False.elim ((by decide : ¬(13=10)) h10)
  · have hshort : word 0++R 0=(P++[w,13])++[5,5,5,1,4] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hroot
    obtain ⟨Q1,hQ1,hQ1carry⟩ :=
      existingFiveFiveTwoCropOpeningZero k R hk h (P++[w,13]) hshort
    let X : Nat → List Nat := fun t => word t++R t
    let C : Nat → Nat := fun t => if t%2=0 then 1 else 0
    have hW : OpeningWindows X C (fun _ => 9) :=
      existingSevenTailOpeningWindows k R hk h
    change X 0=P++[w,13,5,5,5,1,4] at hroot
    change X 1=Q1++[10,10,6,5] at hQ1
    change X 3=Q3++[10,2,5,5] at hQ3
    change X 5=Q5++[6,6,2] at hQ5
    have hw18 : w≤18 := hW.source_bounded 0 (by decide) w (by rw [hroot]; simp)
    let c0 := exitCarry P (C 0)
    have hc0 : c0≤1 :=
      existingGeneralFiveFivePrefixBound X C _ hW 0 (by decide) P _ hroot
    let A := 3+(w+c0)/10+(w+1)%10
    have hA3 : 3≤A := first_lower ((w+c0)/10) ((w+1)%10)
    obtain ⟨P1,hw0⟩ := even_window_split P [13,5,5,5,1,4] w (C 0) 1 0 9
    have h1 : X 1=P1++[A,9,10,10,6,5] := by
      have he := hw0.symm.trans (by simpa only [hroot,Nat.zero_add] using hW.window0)
      change P1++evenTail [w,13,5,5,5,1,4] c0 1 0=X 1++[5] at he
      rw [image0 w c0 hw18 hc0] at he
      have hh : (P1++[A,9,10,10,6,5])++[5]=X 1++[5] := by
        simpa only [A,List.append_assoc,List.cons_append,List.nil_append] using he
      exact (List.append_cancel_right hh).symm
    have hQ1P : Q1=P1++[A,9] := by
      have hh : Q1++[10,10,6,5]=(P1++[A,9])++[10,10,6,5] := by
        simpa only [List.append_assoc,List.cons_append,List.nil_append] using hQ1.symm.trans h1
      exact List.append_cancel_right hh
    let c1 := exitCarry P1 (C 1)
    have hc1 : c1≤1 :=
      existingGeneralFiveFivePrefixBound X C _ hW 1 (by decide) P1 _ h1
    have hreset1 : (A+c1)/10=0 := by
      have hh := hQ1carry
      rw [hQ1P,exit_append] at hh
      change (9+(A+c1)/10)/10=0 at hh
      exact nine_exit_reset ((A+c1)/10) hh
    let B := (A+c1)%10+(A+1)%10
    have hB7 : 7≤B := second_lower A c1 hA3 hreset1
    obtain ⟨P2,hw1⟩ := odd_window_split P1 [A,9,10,10,6,5] (C 1) 5
    have h2 : X 2=P2++[B,9,1,1,13,10] := by
      have he := hw1.symm.trans (by simpa only [h1] using hW.window1)
      change P2++oddTail [A,9,10,10,6,5] c1 5=X 2++[10] at he
      rw [image1 A c1 hreset1] at he
      have hh : (P2++[B,9,1,1,13,10])++[10]=X 2++[10] := by
        simpa only [B,List.append_assoc,List.cons_append,List.nil_append] using he
      exact (List.append_cancel_right hh).symm
    have hB18 : B≤18 := hW.source_bounded 2 (by decide) B (by rw [h2]; simp)
    let c2 := exitCarry P2 (C 2)
    have hc2 : c2≤1 :=
      existingGeneralFiveFivePrefixBound X C _ hW 2 (by decide) P2 _ h2
    let q2 := (B+c2)/10
    let F := (9+q2)%10+B%10
    obtain ⟨P3,hw2⟩ := even_window_split P2 [9,1,1,13,10] B (C 2) 1 0 9
    have h3 : X 3=P3++[F,10+q2,2,5,5] := by
      have he := hw2.symm.trans (by simpa only [h2,Nat.zero_add] using hW.window2)
      change P3++evenTail [B,9,1,1,13,10] c2 1 0=X 3++[2] at he
      rw [image2 B c2 hB18 hc2] at he
      have hh : (P3++[F,10+q2,2,5,5])++[2]=X 3++[2] := by
        simpa only [F,q2,List.append_assoc,List.cons_append,List.nil_append] using he
      exact (List.append_cancel_right hh).symm
    have hpair3 : P3++[F,10+q2]=Q3++[10] := by
      have hh : (P3++[F,10+q2])++[2,5,5]=(Q3++[10])++[2,5,5] := by
        simpa only [List.append_assoc,List.cons_append,List.nil_append] using h3.symm.trans hQ3
      exact List.append_cancel_right hh
    have hq20 : q2=0 := by
      have hh : (P3++[F])++[10+q2]=Q3++[10] := by
        simpa only [List.append_assoc,List.singleton_append] using hpair3
      exact ten_sum_reset q2 (last_cell_eq _ _ _ _ hh)
    have hB9 : B≤9 := reset_bound B c2 hq20
    have hmB : B%10=B := Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hB9 (by decide : 9<10))
    let N := 9+B
    have hF : F=N := by
      change (9+q2)%10+B%10=9+B
      rw [hq20,hmB]
    have h3' : X 3=P3++[N,10,2,5,5] := by
      simpa only [hF,hq20,Nat.add_zero] using h3
    have hQ3P : Q3=P3++[N] := by
      have hh : Q3++[10,2,5,5]=(P3++[N])++[10,2,5,5] := by
        simpa only [List.append_assoc,List.singleton_append] using hQ3.symm.trans h3'
      exact List.append_cancel_right hh
    let c3 := exitCarry P3 (C 3)
    have hc3 : c3≤1 :=
      existingGeneralFiveFivePrefixBound X C _ hW 3 (by decide) P3 _ h3'
    have hcarry3 : (N+c3)/10=1 := by
      have hh := hQ3carry
      rw [hQ3P,exit_append] at hh
      change (N+c3)/10=1 at hh
      exact hh
    let K := (N+c3)%10+(N+1)%10
    have hKbounds : 13≤K ∧ K≤18 := fourth_bounds B c3 hB7 hB9 hc3
    obtain ⟨P4,hw3⟩ := odd_window_split P3 [N,10,2,5,5] (C 3) 2
    have h4 : X 4=P4++[K,1,5,10,10] := by
      have he := hw3.symm.trans (by simpa only [h3'] using hW.window3)
      change P4++oddTail [N,10,2,5,5] c3 2=X 4++[4] at he
      rw [image3 N c3 hcarry3] at he
      have hh : (P4++[K,1,5,10,10])++[4]=X 4++[4] := by
        simpa only [K,List.append_assoc,List.cons_append,List.nil_append] using he
      exact (List.append_cancel_right hh).symm
    let c4 := exitCarry P4 (C 4)
    have hc4 : c4≤1 :=
      existingGeneralFiveFivePrefixBound X C _ hW 4 (by decide) P4 _ h4
    let D := 1+(K+c4)/10+K%10
    have hDvalue : D=K-8 := fifth_value K c4 hKbounds.1 hKbounds.2 hc4
    have hD10 : D≤10 := fifth_upper K D hKbounds.2 hDvalue
    obtain ⟨P5,hw4⟩ := even_window_split P4 [1,5,10,10] K (C 4) 0 4 9
    have h5 : X 5=P5++[D,6,6,2] := by
      have he := hw4.symm.trans (by simpa only [h4,Nat.zero_add] using hW.window4)
      change P5++evenTail [K,1,5,10,10] c4 0 4=X 5++[5] at he
      rw [image4 K c4 hKbounds.2 hc4] at he
      have hh : (P5++[D,6,6,2])++[5]=X 5++[5] := by
        simpa only [D,List.append_assoc,List.cons_append,List.nil_append] using he
      exact (List.append_cancel_right hh).symm
    have hQ5P : Q5=P5++[D] := by
      have hh : Q5++[6,6,2]=(P5++[D])++[6,6,2] := by
        simpa only [List.append_assoc,List.singleton_append] using hQ5.symm.trans h5
      exact List.append_cancel_right hh
    let c5 := exitCarry P5 (C 5)
    have hc5 : c5≤1 :=
      existingGeneralFiveFivePrefixBound X C _ hW 5 (by decide) P5 _ h5
    have hcarry5 : (D+c5)/10=1 := by
      have hh := hQ5carry
      rw [hQ5P,exit_append] at hh
      change (D+c5)/10=1 at hh
      exact hh
    have hDlo : 9≤D := carry_lower D c5 hc5 hcarry5
    have hs5 : wordAt 0 5++R 5=P5++[D,6,6,2] := by
      change X 5=P5++[D,6,6,2]
      exact h5
    have hsteps : ∀ t, 5≤t → t<15 →
        Accept (rightFrameAtCut 0 t) (wordAt 0 t++R t)
          (wordAt 0 (t+1)++R (t+1)) := by
      intro t _ht5 ht
      have ht19 : t<19 := Nat.lt_trans ht (by decide : 15<19)
      simpa only [wordAt_time,right_frame_time,cutShift,Nat.mul_zero,
        Nat.zero_mod,Nat.add_zero] using existingCorridorMiddleEdge k R hk h t ht19
    obtain ⟨hD9,hc51,P6,h6,hc60⟩ :=
      EightBulkSixSixCorridor.phase5_small_six_six_corridor 0 R P5 D
        ⟨Nat.le_trans (by decide : 7≤9) hDlo,hD10⟩ hs5 hsteps
    change exitCarry P5 0=1 at hc51
    change exitCarry P6 1=0 at hc60
    have h6' : X 6=P6++[9,13,12,4] := by
      change wordAt 0 6++R 6=P6++[9,13,12,4]
      exact h6
    have hK17 : K=17 := fourth_selected K D hDvalue hD9
    obtain ⟨hB9eq,hc30⟩ := selected_second B c3 hB7 hB9 hc3 hK17
    obtain ⟨hAopts,hc10⟩ := second_nine A c1 hc1 hreset1 hB9eq
    have hc20 : c2=0 := nine_reset c2 (by simpa only [q2,hB9eq] using hq20)
    refine ⟨A,root_opening_options w c0 hw18 hc0 hAopts,?_⟩
    refine ⟨P1,P2,P3,P4,P5,P6,h1,hc10,?_,hc20,?_,hc30,?_,?_,hc51,h6',hc60⟩
    · simpa only [hB9eq] using h2
    · simpa only [N,hB9eq,Nat.reduceAdd] using h3'
    · simpa only [hK17] using h4
    · simpa only [hD9] using h5

private theorem root_prefix_length (R0 P : List Nat)
    (hroot : word 0++R0=P++[13,5,5,5,1,4]) : 2≤P.length := by
  have hbulk : (word 0).length=8 := by rfl
  have hl := congrArg List.length hroot
  simp only [List.length_append,hbulk,List.length_cons,List.length_nil] at hl
  omega

/-- The original13 branch has only three correlated predecessor choices.
The complete original opening rows and prefix exits are retained. -/
theorem returning_full_thirteen_three_fives_predecessor
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (w : Nat)
    (hroot : word 0++R 0=P++[w,13,5,5,5,1,4]) :
    ∃ A : Nat, RootOptions w (exitCarry P 1) A ∧ OpeningProfile R A := by
  obtain ⟨A,hA,hprofile⟩ := opening_selected k R hk h P w hroot
  have hclose := closing_outer_bound k R hk h P w hroot
  exact ⟨A,close_root_options w (exitCarry P 1) A hA hclose,hprofile⟩

theorem returning_cap_thirteen_three_fives_predecessor
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (w : Nat)
    (hroot : R 0=P++[w,13,5,5,5,1,4]) :
    ∃ A : Nat, RootOptions w (exitCarry (word 0++P) 1) A ∧ OpeningProfile R A := by
  apply returning_full_thirteen_three_fives_predecessor k R hk h (word 0++P) w
  simp only [hroot,List.append_assoc]

/-- The unchanged eight-cell bulk supplies a genuine preceding cell,
even when the free cap ends at13,5,5,5,1,4. -/
theorem returning_full_thirteen_three_fives_predecessor_exists
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (hroot : word 0++R 0=P++[13,5,5,5,1,4]) :
    ∃ Q : List Nat, ∃ w A : Nat,
      word 0++R 0=Q++[w,13,5,5,5,1,4] ∧
      RootOptions w (exitCarry Q 1) A ∧ OpeningProfile R A := by
  have hlen := root_prefix_length (R 0) P hroot
  rcases List.eq_nil_or_concat P with hz|⟨Q,w,hP⟩
  · rw [hz] at hlen
    exact False.elim ((by decide : ¬(2≤0)) hlen)
  · rw [List.concat_eq_append] at hP
    have hs : word 0++R 0=Q++[w,13,5,5,5,1,4] := by
      simpa only [hP,List.append_assoc,List.singleton_append] using hroot
    obtain ⟨A,hA,hprofile⟩ :=
      returning_full_thirteen_three_fives_predecessor k R hk h Q w hs
    exact ⟨Q,w,A,hs,hA,hprofile⟩

#print axioms returning_full_thirteen_three_fives_predecessor
#print axioms returning_cap_thirteen_three_fives_predecessor
#print axioms returning_full_thirteen_three_fives_predecessor_exists
end NeutralNineCap.EightBulkThirteenThreeFivesPredecessors
