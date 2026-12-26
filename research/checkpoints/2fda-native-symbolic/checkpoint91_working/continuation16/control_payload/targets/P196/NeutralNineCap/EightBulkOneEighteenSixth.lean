import P196.NeutralNineCap.EightBulkEighteenResidualProfile
import P196.NeutralNineCap.EightBulkFirstCropFive
import P196.NeutralNineCap.EightBulkCorridorRefinement

/-! The original one-eighteen branch has two correlated sixth-coefficient
classes. Every displayed carry is the exit of its actual full-row prefix.
The first crop narrows the predecessor of the residual phase5 pair.
No smaller returned family or independent carry choice is used. -/
namespace NeutralNineCap.EightBulkOneEighteenSixth
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction N76RootSuffixCarry.Root114Windows
open NeutralNineCap.EightBulkRotation NeutralNineCap.EightBulkCuts

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

def LowOptions (v : Nat) : Prop :=
  v=0 ∨ v=1 ∨ v=5 ∨ v=10 ∨ v=14

def HighOptions (v : Nat) : Prop :=
  v=2 ∨ v=3 ∨ v=7 ∨ v=8 ∨ v=11 ∨ v=12 ∨ v=16 ∨ v=17

def Route (X : Nat → List Nat) (C : Nat → Nat) (v : Nat) : Prop :=
  ∃ P1 P3 P5 H d D c,
    X 1=P1++[H,10,12,4,5] ∧ exitCarry (P1++[H]) (C 1)=0 ∧
    X 3=P3++[d,6,15,0] ∧ exitCarry (P3++[d]) (C 3)=c ∧
    X 5=P5++[D,5+c,2] ∧
    ((c=0 ∧ (D=5 ∨ D=6 ∨ D=7) ∧ exitCarry P5 (C 5)=0 ∧
       (d=0 ∨ d=1 ∨ d=5 ∨ d=6) ∧ (H=1 ∨ H=2 ∨ H=6) ∧ LowOptions v) ∨
     (c=1 ∧ (D=4 ∨ D=6) ∧ exitCarry P5 (C 5)=1 ∧
       (d=9 ∨ d=10) ∧ exitCarry P3 (C 3)=1 ∧
       (H=3 ∨ H=4 ∨ H=8 ∨ H=9) ∧ HighOptions v))

private theorem prefix_bound
    (X : Nat → List Nat) (C J : Nat → Nat) (h : OpeningWindows X C J)
    (t : Nat) (ht : t<7) (P S : List Nat) (hs : X t=P++S) :
    exitCarry P (C t)≤1 :=
  exit_bound P (C t) (h.low_binary t ht) (by
    intro z hz
    apply h.source_bounded t ht z
    rw [hs]
    exact List.mem_append_left S hz)

private theorem binary_options (c : Nat) (hc : c≤1) : c=0 ∨ c=1 := by
  omega

private theorem binary_quotient (a c : Nat) (ha : a≤18) (hc : c≤1) :
    (a+c)/10≤1 := by omega

private theorem zero_sum_lt (a c : Nat) (h : (a+c)/10=0) :
    a+c<10 := by omega

private theorem third_bound (z c : Nat) (hz : z≤18) (hc : c≤1) :
    1+(z+c)/10+z%10≤11 := by
  have hq := binary_quotient z c hz hc
  have hm : z%10<10 := Nat.mod_lt _ (by decide)
  omega

private theorem fifth_positive (E c q : Nat) :
    3≤3+q+(E+c)/10+(E+1)%10 := by omega

private theorem doubled_bounds (D c : Nat)
    (hD : 3≤D) (hc : c≤1) (hz : (D+c)/10=0) :
    6≤2*D+c ∧ 2*D+c≤18 := by
  have hh := zero_sum_lt D c hz
  omega

private theorem five_crop_T (T e : Nat)
    (hTlo : 6≤T) (hThi : T≤18) (he : e≤1)
    (h : (T+e)/10+(T+1)%10=2 ∨
         (T+e)/10+(T+1)%10=4 ∨
         (T+e)/10+(T+1)%10=6) : T=10 ∨ T=12 ∨ T=14 := by
  by_cases hlo : T≤8
  · have hd : (T+e)/10=0 := Nat.div_eq_of_lt (by omega)
    have hm : (T+1)%10=T+1 := Nat.mod_eq_of_lt (by omega)
    omega
  · by_cases h9 : T=9
    · have hd : (T+e)/10=e := by omega
      have hm : (T+1)%10=0 := by omega
      omega
    · have hd : (T+e)/10=1 := by omega
      have hm : (T+1)%10=T-9 := by omega
      omega

private theorem seven_crop_T (T e : Nat)
    (hTlo : 6≤T) (hThi : T≤18) (he : e≤1)
    (h : 2+(T+e)/10+(T+1)%10=2 ∨
         2+(T+e)/10+(T+1)%10=7) : T=9 ∨ T=13 := by
  by_cases hlo : T≤8
  · have hd : (T+e)/10=0 := Nat.div_eq_of_lt (by omega)
    have hm : (T+1)%10=T+1 := Nat.mod_eq_of_lt (by omega)
    omega
  · by_cases h9 : T=9
    · exact Or.inl h9
    · have hd : (T+e)/10=1 := by omega
      have hm : (T+1)%10=T-9 := by omega
      omega

private theorem five_precursor (D c : Nat) (hc : c≤1)
    (h : 2*D+c=10 ∨ 2*D+c=12 ∨ 2*D+c=14) :
    (D=5 ∨ D=6 ∨ D=7) ∧ c=0 := by omega

private theorem seven_precursor (D c : Nat) (hc : c≤1)
    (h : 2*D+c=9 ∨ 2*D+c=13) :
    (D=4 ∨ D=6) ∧ c=1 := by omega

private theorem image0 (v c : Nat) (hv : v≤18) (hc : c≤1) :
    evenTail [v,1,18,12,1,4] c 1 0=
      [1+(v+c)/10+v%10,10,12,4,5,5] := by
  have hp := binary_quotient v c hv hc
  have hd : (1+(v+c)/10)/10=0 := by omega
  have hm : (1+(v+c)/10)%10=1+(v+c)/10 := by omega
  simp [evenTail,digits,exitCarry,hd,hm,
    Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] <;> omega

private theorem image1 (H c : Nat) (hH : H≤18) (hc : c≤1) :
    oddTail [H,10,12,4,5] c 5=
      [(H+c)%10+(H+1)%10,1+(H+c)/10,5,9,10,10] := by
  have hp := binary_quotient H c hH hc
  have hd : (10+(H+c)/10)/10=1 := by omega
  have hm : (10+(H+c)/10)%10=(H+c)/10 := by omega
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hd,hm,
    Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] <;> omega

private theorem image2 (Z q c : Nat)
    (hZ : Z≤18) (hq : q≤1) (hc : c≤1) :
    evenTail [Z,1+q,5,9,10] c 1 0=
      [1+q+(Z+c)/10+Z%10,6+q,15,0,2] := by
  have hp := binary_quotient Z c hZ hc
  have hd : (1+q+(Z+c)/10)/10=0 := by omega
  have hm : (1+q+(Z+c)/10)%10=1+q+(Z+c)/10 := by omega
  have hd' : (1+q)/10=0 := by omega
  have hm' : (1+q)%10=1+q := by omega
  simp [evenTail,digits,exitCarry,hd,hm,hd',hm',
    Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] <;> omega

private theorem image3 (d c : Nat) (hd : d≤18) (hc : c≤1) :
    oddTail [d,6,15,0] c 2=
      [(d+c)%10+d%10,13+(d+c)/10,10,1,4] := by
  have hp := binary_quotient d c hd hc
  have hq : (6+(d+c)/10)/10=0 := by omega
  have hm : (6+(d+c)/10)%10=6+(d+c)/10 := by omega
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hq,hm,
    Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] <;> omega

private theorem image4 (E q c : Nat)
    (hE : E≤18) (hq : q≤1) (hc : c≤1) :
    evenTail [E,13+q,10,1] c 0 4=
      [3+q+(E+c)/10+(E+1)%10,5+q,2,5] := by
  have hp := binary_quotient E c hE hc
  have hd : (13+q+(E+c)/10)/10=1 := by omega
  have hm : (13+q+(E+c)/10)%10=3+q+(E+c)/10 := by omega
  have hd' : (13+q+1)/10=1 := by omega
  have hm' : (13+q+1)%10=4+q := by omega
  simp [evenTail,digits,exitCarry,hd,hm,hd',hm',
    Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] <;> omega

private theorem image5 (D q c : Nat)
    (hq : q≤1) (hz : (D+c)/10=0) :
    oddTail [D,5+q,2] c 5=[2*D+c,10+2*q,4,10] := by
  have hlt := zero_sum_lt D c hz
  have hm : (D+c)%10=D+c := Nat.mod_eq_of_lt hlt
  have hmD : D%10=D := Nat.mod_eq_of_lt (by omega)
  have hd : (5+q)/10=0 := by omega
  have hmq : (5+q)%10=5+q := by omega
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hz,hm,hmD,hd,hmq] <;>
    omega

private theorem image6 (T q e : Nat)
    (hT : T≤18) (hq : q≤1) (he : e≤1) :
    evenTail [T,10+2*q,4] e 1 0=
      [2*q+(T+e)/10+(T+1)%10,5+2*q,5] := by
  have hp := binary_quotient T e hT he
  have hd : (10+2*q+(T+e)/10)/10=1 := by omega
  have hm : (10+2*q+(T+e)/10)%10=2*q+(T+e)/10 := by omega
  have hd' : (10+2*q)/10=1 := by omega
  have hm' : (10+2*q)%10=2*q := by omega
  simp [evenTail,digits,exitCarry,hd,hm,hd',hm',
    Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] <;> omega

/-- The true first crop fixes the actual phase5 predecessor and its own
prefix carry, after the carry through that predecessor has been reset. -/
private theorem phase5_large_five_or_six
    (r : Nat) (R : Nat → List Nat) (P5 : List Nat) (D q : Nat)
    (hD : 3≤D) (hq : q≤1)
    (hs5 : wordAt r 5++R 5=P5++[D,5+q,2])
    (hcarry : exitCarry (P5++[D]) (lowInAt r 5)=0)
    (hsteps : ∀ t, 5≤t → t<13 →
      Accept (rightFrameAtCut r t) (wordAt r t++R t)
        (wordAt r (t+1)++R (t+1))) :
    (q=0 ∧ (D=5 ∨ D=6 ∨ D=7) ∧ exitCarry P5 (lowInAt r 5)=0) ∨
    (q=1 ∧ (D=4 ∨ D=6) ∧ exitCarry P5 (lowInAt r 5)=1) := by
  let c5 := exitCarry P5 (lowInAt r 5)
  have hc5 : c5≤1 :=
    exit_bound P5 (lowInAt r 5) (lowInAt_le r 5) (by
      intro z hz
      apply (hsteps 5 (by decide) (by decide)).1 z
      rw [hs5]
      exact List.mem_append_left _ hz)
  have hz : (D+c5)/10=0 := by
    simpa only [exit_append,exitCarry] using hcarry
  let T := 2*D+c5
  have hTb : 6≤T ∧ T≤18 := doubled_bounds D c5 hD hc5 hz
  obtain ⟨P6,hw5⟩ := odd_window_split P5 [D,5+q,2] (lowInAt r 5) 5
  have hs6 : wordAt r 6++R 6=P6++[T,10+2*q,4] := by
    have he := hw5.symm.trans (by
      simpa only [hs5] using
        existingCorridorRefinementWindow5 r _ _ (hsteps 5 (by decide) (by decide)))
    change P6++oddTail [D,5+q,2] c5 5=(wordAt r 6++R 6)++[10] at he
    rw [image5 D q c5 hq hz] at he
    have hh : (P6++[T,10+2*q,4])++[10]=(wordAt r 6++R 6)++[10] := by
      simpa only [T,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  let c6 := exitCarry P6 (lowInAt r 6)
  have hc6 : c6≤1 :=
    exit_bound P6 (lowInAt r 6) (lowInAt_le r 6) (by
      intro z hz
      apply (hsteps 6 (by decide) (by decide)).1 z
      rw [hs6]
      exact List.mem_append_left _ hz)
  let a := 2*q+(T+c6)/10+(T+1)%10
  obtain ⟨P7,hw6⟩ := even_window_split P6 [10+2*q,4] T
    (lowInAt r 6) 1 0 (highAAt r 6)
  have hs7 : wordAt r 7++R 7=P7++[a,5+2*q] := by
    have he := hw6.symm.trans (by
      simpa only [hs6,Nat.zero_add] using
        existingCorridorRefinementWindow6 r _ _ (hsteps 6 (by decide) (by decide)))
    change P7++evenTail [T,10+2*q,4] c6 1 0=(wordAt r 7++R 7)++[5] at he
    rw [image6 T q c6 hTb.2 hq hc6] at he
    have hh : (P7++[a,5+2*q])++[5]=(wordAt r 7++R 7)++[5] := by
      simpa only [a,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  rcases binary_options q hq with hq0|hq1
  · have hroot7 : wordAt r 7++R 7=(P7++[a])++[5] := by
      simpa only [hq0,Nat.mul_zero,Nat.add_zero,
        List.append_assoc,List.singleton_append] using hs7
    obtain ⟨Q7,b,_,_,_,_,_,hb7,hopts,_⟩ :=
      EightBulkFirstCropFive.first_crop_five_extension r
        (R 7) (R 8) (R 9) (R 10) (R 11) (R 12) (R 13) (P7++[a])
        hroot7 (hsteps 7 (by decide) (by decide))
        (hsteps 8 (by decide) (by decide)) (hsteps 9 (by decide) (by decide))
        (hsteps 10 (by decide) (by decide)) (hsteps 11 (by decide) (by decide))
        (hsteps 12 (by decide) (by decide))
    have hab : a=b := by
      have he : (P7++[a])++[5]=(Q7++[b])++[5] := by
        simpa only [List.append_assoc,List.singleton_append] using
          hroot7.symm.trans hb7
      have hh := congrArg (fun S : List Nat => S.getLastD 0)
        (List.append_cancel_right he)
      simpa only [List.getLastD_concat] using hh
    have haopts : a=2 ∨ a=4 ∨ a=6 := by
      rcases hopts with h2|h4|h6
      · exact Or.inl (hab.trans h2.1)
      · exact Or.inr (Or.inl (hab.trans h4.1))
      · exact Or.inr (Or.inr (hab.trans h6.1))
    have hT := five_crop_T T c6 hTb.1 hTb.2 hc6 (by
      simpa only [a,hq0,Nat.mul_zero,Nat.zero_add] using haopts)
    obtain ⟨hDopts,hc50⟩ := five_precursor D c5 hc5 (by simpa only [T] using hT)
    exact Or.inl ⟨hq0,hDopts,hc50⟩
  · have hroot7 : wordAt r 7++R 7=(P7++[a])++[7] := by
      simpa only [hq1,Nat.reduceMul,Nat.reduceAdd,
        List.append_assoc,List.singleton_append] using hs7
    obtain ⟨Q7,b,_,_,_,hb7,hopts,_⟩ :=
      EightBulkCorridorAdvance.first_crop_seven_extension r
        (R 7) (R 8) (R 9) (R 10) (R 11) (R 12) (R 13) (P7++[a])
        hroot7 (hsteps 7 (by decide) (by decide))
        (hsteps 8 (by decide) (by decide)) (hsteps 9 (by decide) (by decide))
        (hsteps 10 (by decide) (by decide)) (hsteps 11 (by decide) (by decide))
        (hsteps 12 (by decide) (by decide))
    have hab : a=b := by
      have he : (P7++[a])++[7]=(Q7++[b])++[7] := by
        simpa only [List.append_assoc,List.singleton_append] using
          hroot7.symm.trans hb7
      have hh := congrArg (fun S : List Nat => S.getLastD 0)
        (List.append_cancel_right he)
      simpa only [List.getLastD_concat] using hh
    have haopts : a=2 ∨ a=7 := by
      rcases hopts with h2|h7
      · exact Or.inl (hab.trans h2.1)
      · exact Or.inr (hab.trans h7.1)
    have hT := seven_crop_T T c6 hTb.1 hTb.2 hc6 (by
      simpa only [a,hq1,Nat.reduceMul] using haopts)
    obtain ⟨hDopts,hc51⟩ := seven_precursor D c5 hc5 (by simpa only [T] using hT)
    exact Or.inr ⟨hq1,hDopts,hc51⟩

private theorem low_fourth (E e : Nat) (hE : E≤18) (he : e≤1)
    (h : 3+(E+e)/10+(E+1)%10=5 ∨
         3+(E+e)/10+(E+1)%10=6 ∨
         3+(E+e)/10+(E+1)%10=7) :
    E=1 ∨ E=2 ∨ E=3 ∨ E=10 ∨ E=11 ∨ E=12 := by
  by_cases hlo : E≤8
  · have hd : (E+e)/10=0 := Nat.div_eq_of_lt (by omega)
    have hm : (E+1)%10=E+1 := Nat.mod_eq_of_lt (by omega)
    omega
  · by_cases h9 : E=9
    · have hd : (E+e)/10=e := by omega
      have hm : (E+1)%10=0 := by omega
      omega
    · have hd : (E+e)/10=1 := by omega
      have hm : (E+1)%10=E-9 := by omega
      omega

private theorem low_third (d c : Nat) (hc : c≤1) (hz : (d+c)/10=0)
    (h : (d+c)%10+d%10=1 ∨ (d+c)%10+d%10=2 ∨
         (d+c)%10+d%10=3 ∨ (d+c)%10+d%10=10 ∨
         (d+c)%10+d%10=11 ∨ (d+c)%10+d%10=12) :
    d=0 ∨ d=1 ∨ d=5 ∨ d=6 := by
  have hlt := zero_sum_lt d c hz
  have hm : (d+c)%10=d+c := Nat.mod_eq_of_lt hlt
  have hm' : d%10=d := Nat.mod_eq_of_lt (by omega)
  omega

private theorem high_third (d c e : Nat)
    (hd : d≤11) (hc : c≤1) (he : e≤1) (hz : (d+c)/10=1)
    (h : 4+((d+c)%10+d%10+e)/10+((d+c)%10+d%10+1)%10=4 ∨
         4+((d+c)%10+d%10+e)/10+((d+c)%10+d%10+1)%10=6) :
    (d=9 ∨ d=10) ∧ c=1 := by
  have hdopts : d=9 ∨ d=10 ∨ d=11 := by omega
  rcases hdopts with h9|h10|h11
  · exact ⟨Or.inl h9,by omega⟩
  · have hE : (d+c)%10+d%10=c := by omega
    have hd0 : (c+e)/10=0 := Nat.div_eq_of_lt (by omega)
    have hm : (c+1)%10=c+1 := Nat.mod_eq_of_lt (by omega)
    have hc1 : c=1 := by
      simp only [hE,hd0,hm,Nat.add_zero] at h
      omega
    exact ⟨Or.inr h10,hc1⟩
  · have hE : (d+c)%10+d%10=2+c := by omega
    have hd0 : (2+c+e)/10=0 := Nat.div_eq_of_lt (by omega)
    have hm : (2+c+1)%10=2+c+1 := Nat.mod_eq_of_lt (by omega)
    simp only [hE,hd0,hm,Nat.add_zero] at h
    omega

private theorem low_second (Z c : Nat) (hZ : Z≤18) (hc : c≤1)
    (h : 1+(Z+c)/10+Z%10=0 ∨ 1+(Z+c)/10+Z%10=1 ∨
         1+(Z+c)/10+Z%10=5 ∨ 1+(Z+c)/10+Z%10=6) :
    Z=0 ∨ Z=4 ∨ Z=5 ∨ Z=13 ∨ Z=14 := by
  by_cases hlo : Z≤8
  · have hd : (Z+c)/10=0 := Nat.div_eq_of_lt (by omega)
    have hm : Z%10=Z := Nat.mod_eq_of_lt (by omega)
    omega
  · by_cases h9 : Z=9
    · have hd : (Z+c)/10=c := by omega
      have hm : Z%10=9 := by omega
      omega
    · have hd : (Z+c)/10=1 := by omega
      have hm : Z%10=Z-10 := by omega
      omega

private theorem high_second (Z c : Nat) (hZ : Z≤18) (hc : c≤1)
    (h : 1+(Z+c)/10+Z%10=9 ∨ 1+(Z+c)/10+Z%10=10) :
    Z=8 ∨ Z=9 ∨ Z=17 ∨ Z=18 := by
  by_cases hlo : Z≤8
  · have hd : (Z+c)/10=0 := Nat.div_eq_of_lt (by omega)
    have hm : Z%10=Z := Nat.mod_eq_of_lt (by omega)
    omega
  · by_cases h9 : Z=9
    · exact Or.inr (Or.inl h9)
    · have hd : (Z+c)/10=1 := by omega
      have hm : Z%10=Z-10 := by omega
      omega

private theorem low_first (H c : Nat)
    (hc : c≤1) (hz : (H+c)/10=0)
    (h : (H+c)%10+(H+1)%10=0 ∨ (H+c)%10+(H+1)%10=4 ∨
         (H+c)%10+(H+1)%10=5 ∨ (H+c)%10+(H+1)%10=13 ∨
         (H+c)%10+(H+1)%10=14) : H=1 ∨ H=2 ∨ H=6 := by
  have hlt := zero_sum_lt H c hz
  have hm : (H+c)%10=H+c := Nat.mod_eq_of_lt hlt
  by_cases h9 : H=9
  · have hm' : (H+1)%10=0 := by omega
    omega
  · have hm' : (H+1)%10=H+1 := Nat.mod_eq_of_lt (by omega)
    omega

private theorem high_first (H c : Nat)
    (hc : c≤1) (hz : (H+c)/10=0)
    (h : (H+c)%10+(H+1)%10=8 ∨ (H+c)%10+(H+1)%10=9 ∨
         (H+c)%10+(H+1)%10=17 ∨ (H+c)%10+(H+1)%10=18) :
    H=3 ∨ H=4 ∨ H=8 ∨ H=9 := by
  have hlt := zero_sum_lt H c hz
  have hm : (H+c)%10=H+c := Nat.mod_eq_of_lt hlt
  by_cases h9 : H=9
  · exact Or.inr (Or.inr (Or.inr h9))
  · have hm' : (H+1)%10=H+1 := Nat.mod_eq_of_lt (by omega)
    omega

private theorem low_root (v c : Nat) (hv : v≤18) (hc : c≤1)
    (h : 1+(v+c)/10+v%10=1 ∨ 1+(v+c)/10+v%10=2 ∨
         1+(v+c)/10+v%10=6) : LowOptions v := by
  unfold LowOptions
  by_cases hlo : v≤8
  · have hd : (v+c)/10=0 := Nat.div_eq_of_lt (by omega)
    have hm : v%10=v := Nat.mod_eq_of_lt (by omega)
    omega
  · by_cases h9 : v=9
    · have hd : (v+c)/10=c := by omega
      have hm : v%10=9 := by omega
      omega
    · have hd : (v+c)/10=1 := by omega
      have hm : v%10=v-10 := by omega
      omega

private theorem high_root (v c : Nat) (hv : v≤18) (hc : c≤1)
    (h : 1+(v+c)/10+v%10=3 ∨ 1+(v+c)/10+v%10=4 ∨
         1+(v+c)/10+v%10=8 ∨ 1+(v+c)/10+v%10=9) : HighOptions v := by
  unfold HighOptions
  by_cases hlo : v≤8
  · have hd : (v+c)/10=0 := Nat.div_eq_of_lt (by omega)
    have hm : v%10=v := Nat.mod_eq_of_lt (by omega)
    omega
  · by_cases h9 : v=9
    · have hd : (v+c)/10=c := by omega
      have hm : v%10=9 := by omega
      omega
    · have hd : (v+c)/10=1 := by omega
      have hm : v%10=v-10 := by omega
      omega

/-- A sixth coefficient before the original one-eighteen tail lies in
one of two classes correlated with the same actual phase3 and phase5 carries. -/
theorem returning_full_one_eighteen_sixth_route
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (v : Nat)
    (hroot : word 0++R 0=P++[v,1,18,12,1,4]) :
    Route (fun t => word t++R t) (fun t => if t%2=0 then 1 else 0) v := by
  let X : Nat → List Nat := fun t => word t++R t
  let C : Nat → Nat := fun t => if t%2=0 then 1 else 0
  have hW : OpeningWindows X C (fun _ => 9) :=
    existingClosingOpeningWindows k R hk h
  have h0 : X 0=P++[v,1,18,12,1,4] := hroot
  have hshort : word 0++R 0=(P++[v])++[1,18,12,1,4] := by
    simpa only [List.append_assoc,List.singleton_append] using hroot
  have hres := EightBulkEighteenResidualProfile.returning_full_one_or_five_profile
    k R hk h (P++[v]) 1 (Or.inl rfl) hshort
  change EightBulkEighteenResidualProfile.ResidualRows X C at hres
  obtain ⟨Q3,_,Q5,_,_,c,hc,hres3,hrescarry3,_,hres5,hrescarry5,_,_⟩ := hres
  have hv : v≤18 := hW.source_bounded 0 (by decide) v (by rw [h0]; simp)
  let c0 := exitCarry P (C 0)
  have hc0 : c0≤1 := prefix_bound X C _ hW 0 (by decide) P _ h0
  let H := 1+(v+c0)/10+v%10
  obtain ⟨P1,hw0⟩ := even_window_split P [1,18,12,1,4] v (C 0) 1 0 9
  have h1 : X 1=P1++[H,10,12,4,5] := by
    have he := hw0.symm.trans (by simpa only [h0,Nat.zero_add] using hW.window0)
    change P1++evenTail [v,1,18,12,1,4] c0 1 0=X 1++[5] at he
    rw [image0 v c0 hv hc0] at he
    have hh : (P1++[H,10,12,4,5])++[5]=X 1++[5] := by
      simpa only [H,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hH : H≤18 := hW.source_bounded 1 (by decide) H (by rw [h1]; simp)
  let c1 := exitCarry P1 (C 1)
  have hc1 : c1≤1 := prefix_bound X C _ hW 1 (by decide) P1 _ h1
  let q1 := (H+c1)/10
  have hq1 : q1≤1 := binary_quotient H c1 hH hc1
  let Z := (H+c1)%10+(H+1)%10
  obtain ⟨P2,hw1⟩ := odd_window_split P1 [H,10,12,4,5] (C 1) 5
  have h2 : X 2=P2++[Z,1+q1,5,9,10] := by
    have he := hw1.symm.trans (by simpa only [h1] using hW.window1)
    change P2++oddTail [H,10,12,4,5] c1 5=X 2++[10] at he
    rw [image1 H c1 hH hc1] at he
    have hh : (P2++[Z,1+q1,5,9,10])++[10]=X 2++[10] := by
      simpa only [Z,q1,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hZ : Z≤18 := hW.source_bounded 2 (by decide) Z (by rw [h2]; simp)
  let c2 := exitCarry P2 (C 2)
  have hc2 : c2≤1 := prefix_bound X C _ hW 2 (by decide) P2 _ h2
  let d := 1+q1+(Z+c2)/10+Z%10
  obtain ⟨P3,hw2⟩ := even_window_split P2 [1+q1,5,9,10] Z (C 2) 1 0 9
  have h3raw : X 3=P3++[d,6+q1,15,0] := by
    have he := hw2.symm.trans (by simpa only [h2,Nat.zero_add] using hW.window2)
    change P3++evenTail [Z,1+q1,5,9,10] c2 1 0=X 3++[2] at he
    rw [image2 Z q1 c2 hZ hq1 hc2] at he
    have hh : (P3++[d,6+q1,15,0])++[2]=X 3++[2] := by
      simpa only [d,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hq10 : q1=0 := by
    have he : ((P3++[d])++[6+q1])++[15,0]=(Q3++[6])++[15,0] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using
        h3raw.symm.trans hres3
    have hh := congrArg (fun S : List Nat => S.getLastD 0)
      (List.append_cancel_right he)
    have hlast : 6+q1=6 := by simpa only [List.getLastD_concat] using hh
    exact Nat.add_left_cancel (hlast.trans (Nat.add_zero 6).symm)
  have h1carry : exitCarry (P1++[H]) (C 1)=0 := by
    rw [exit_append]
    change (H+c1)/10=0
    exact hq10
  have h3 : X 3=P3++[d,6,15,0] := by
    simpa only [hq10,Nat.add_zero] using h3raw
  have hQ3 : Q3=P3++[d] := by
    have he : Q3++[6,15,0]=(P3++[d])++[6,15,0] := by
      simpa only [List.append_assoc,List.singleton_append] using hres3.symm.trans h3
    exact List.append_cancel_right he
  let c3 := exitCarry P3 (C 3)
  have hc3 : c3≤1 := prefix_bound X C _ hW 3 (by decide) P3 _ h3
  have hcarry3 : (d+c3)/10=c := by
    rw [hQ3,exit_append] at hrescarry3
    exact hrescarry3
  have hroute3 : exitCarry (P3++[d]) (C 3)=c := by
    simpa only [exit_append,exitCarry] using hcarry3
  have hd : d≤18 := hW.source_bounded 3 (by decide) d (by rw [h3]; simp)
  have hd11 : d≤11 := by
    simpa only [d,hq10,Nat.add_zero] using third_bound Z c2 hZ hc2
  let E := (d+c3)%10+d%10
  obtain ⟨P4,hw3⟩ := odd_window_split P3 [d,6,15,0] (C 3) 2
  have h4 : X 4=P4++[E,13+c,10,1] := by
    have he := hw3.symm.trans (by simpa only [h3] using hW.window3)
    change P4++oddTail [d,6,15,0] c3 2=X 4++[4] at he
    rw [image3 d c3 hd hc3,hcarry3] at he
    have hh : (P4++[E,13+c,10,1])++[4]=X 4++[4] := by
      simpa only [E,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hE : E≤18 := hW.source_bounded 4 (by decide) E (by rw [h4]; simp)
  let c4 := exitCarry P4 (C 4)
  have hc4 : c4≤1 := prefix_bound X C _ hW 4 (by decide) P4 _ h4
  let D := 3+c+(E+c4)/10+(E+1)%10
  have hDlo : 3≤D := fifth_positive E c4 c
  obtain ⟨P5,hw4⟩ := even_window_split P4 [13+c,10,1] E (C 4) 0 4 9
  have h5 : X 5=P5++[D,5+c,2] := by
    have he := hw4.symm.trans (by simpa only [h4] using hW.window4)
    change P5++evenTail [E,13+c,10,1] c4 0 4=X 5++[5] at he
    rw [image4 E c c4 hE hc hc4] at he
    have hh : (P5++[D,5+c,2])++[5]=X 5++[5] := by
      simpa only [D,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hQ5 : Q5=P5++[D] := by
    have he : Q5++[5+c,2]=(P5++[D])++[5+c,2] := by
      simpa only [List.append_assoc,List.singleton_append] using hres5.symm.trans h5
    exact List.append_cancel_right he
  have hcarry5 : exitCarry (P5++[D]) (C 5)=0 := by
    simpa only [hQ5] using hrescarry5
  have hs5 : wordAt 0 5++R 5=P5++[D,5+c,2] := by
    simpa only [X,wordAt_time,cutShift,Nat.mul_zero,Nat.zero_mod,Nat.add_zero] using h5
  have hc5cut : exitCarry (P5++[D]) (lowInAt 0 5)=0 := by
    change exitCarry (P5++[D]) 0=0
    exact hcarry5
  have hsteps : ∀ t, 5≤t → t<13 →
      Accept (rightFrameAtCut 0 t) (wordAt 0 t++R t)
        (wordAt 0 (t+1)++R (t+1)) := by
    intro t _ ht
    simpa only [wordAt_time,right_frame_time,cutShift,Nat.mul_zero,
      Nat.zero_mod,Nat.add_zero] using
      existingCorridorMiddleEdge k R hk h t
        (Nat.lt_trans ht (by decide : 13<19))
  rcases phase5_large_five_or_six 0 R P5 D c hDlo hc hs5 hc5cut hsteps with hlo|hhi
  · have hElow := low_fourth E c4 hE hc4 (by
      simpa only [D,hlo.1,Nat.add_zero] using hlo.2.1)
    have hdz : (d+c3)/10=0 := hcarry3.trans hlo.1
    have hdopts := low_third d c3 hc3 hdz (by simpa only [E] using hElow)
    have hZopts := low_second Z c2 hZ hc2 (by
      simpa only [d,hq10,Nat.add_zero] using hdopts)
    have hHopts := low_first H c1 hc1 hq10 (by simpa only [Z] using hZopts)
    have hvopts := low_root v c0 hv hc0 (by simpa only [H] using hHopts)
    refine ⟨P1,P3,P5,H,d,D,c,h1,h1carry,h3,hroute3,h5,Or.inl ?_⟩
    exact ⟨hlo.1,hlo.2.1,hlo.2.2,hdopts,hHopts,hvopts⟩
  · have hdz : (d+c3)/10=1 := hcarry3.trans hhi.1
    have hdopts := high_third d c3 c4 hd11 hc3 hc4 hdz (by
      simpa only [D,E,hhi.1,Nat.reduceAdd] using hhi.2.1)
    have hZopts := high_second Z c2 hZ hc2 (by
      simpa only [d,hq10,Nat.add_zero] using hdopts.1)
    have hHopts := high_first H c1 hc1 hq10 (by simpa only [Z] using hZopts)
    have hvopts := high_root v c0 hv hc0 (by simpa only [H] using hHopts)
    refine ⟨P1,P3,P5,H,d,D,c,h1,h1carry,h3,hroute3,h5,Or.inr ?_⟩
    exact ⟨hhi.1,hhi.2.1,hhi.2.2,hdopts.1,hdopts.2,hHopts,hvopts⟩

theorem returning_cap_one_eighteen_sixth_route
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (v : Nat)
    (hroot : R 0=P++[v,1,18,12,1,4]) :
    Route (fun t => word t++R t) (fun t => if t%2=0 then 1 else 0) v := by
  apply returning_full_one_eighteen_sixth_route k R hk h (word 0++P) v
  simp only [hroot,List.append_assoc]

private theorem prefix_before_five_nonempty (P R0 : List Nat)
    (hroot : word 0++R0=P++[1,18,12,1,4]) : P≠[] := by
  intro hnil
  have hlen := congrArg List.length hroot
  have hbulk : (word 0).length=8 := by rfl
  simp only [hnil,List.length_append,hbulk,List.length_cons,List.length_nil] at hlen
  omega

/-- The retained complete bulk supplies the sixth coefficient even when
the original full prefix was not presented with a final singleton. -/
theorem returning_full_one_eighteen_predecessor_route
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P0 : List Nat) (hroot : word 0++R 0=P0++[1,18,12,1,4]) :
    ∃ P v, P0=P++[v] ∧
      Route (fun t => word t++R t) (fun t => if t%2=0 then 1 else 0) v := by
  have hne := prefix_before_five_nonempty P0 (R 0) hroot
  rcases List.eq_nil_or_concat P0 with hnil|⟨P,v,hPv⟩
  · exact False.elim (hne hnil)
  · rw [List.concat_eq_append] at hPv
    have hlong : word 0++R 0=P++[v,1,18,12,1,4] := by
      simpa only [hPv,List.append_assoc,List.singleton_append] using hroot
    exact ⟨P,v,hPv,returning_full_one_eighteen_sixth_route k R hk h P v hlong⟩

#print axioms returning_full_one_eighteen_sixth_route
#print axioms returning_cap_one_eighteen_sixth_route
#print axioms returning_full_one_eighteen_predecessor_route
end NeutralNineCap.EightBulkOneEighteenSixth
