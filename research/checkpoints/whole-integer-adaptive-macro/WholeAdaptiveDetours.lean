import WholeAdaptiveK

namespace Fusion196.WholeAdaptiveDetours
open Lychrel196 X07GuardBridge PaperX07Rigidity
open Fusion196.WholeAdaptiveK
set_option autoImplicit false
set_option warningAsError true
local notation "R" => paddedReverse

def D (m k : Nat) := VB m k+R m (VB m k)
def L (m k : Nat) := 8*10^m+D m k+R m (D m k)+1
def J (m k : Nat) := L m k+R (m+1) (L m k)
def Xc (m k : Nat) := J m k-10^(m+1)
def nextC (m k : Nat) := Xc m k+10*R (m+1) (Xc m k)+1
def Ld (m k : Nat) := 8*10^(m+1)+J m k+R (m+1) (J m k)+1
def Jd (m k : Nat) := Ld m k+R (m+2) (Ld m k)
def Xd (m k : Nat) := Jd m k-10^(m+2)
def nextD (m k : Nat) := Xd m k+10*R (m+2) (Xd m k)+1

structure GuardLow (m k : Nat) : Prop where
  klt : k<10^m
  slt : S m k<10^m
  tlt : T m k<10^m
  ugrow : 10^m≤T m k+R m (T m k)
  dlt : D m k<10^m
  ssafe : S m k≠R m (S m k)
  tsafe : T m k≠R m (T m k)
  dsafe : D m k≠R m (D m k)

theorem rev_units (m x : Nat) (hx:x<10^(m+1)) :
    R (m+1) x % 10=x/10^m := by
  have hp:0<10^m:=Nat.pow_pos (by decide)
  have hq:x/10^m<10:=by
    apply (Nat.div_lt_iff_lt_mul hp).mpr
    simpa [Nat.pow_succ,Nat.mul_comm] using hx
  have hr:x%10^m<10^m:=Nat.mod_lt _ hp
  have hd:x%10^m+10^m*(x/10^m)=x:=Nat.mod_add_div _ _
  have h:=reverse_blocks m 1 (x%10^m) (x/10^m) hr (by simpa using hq)
  rw [hd,reverse_one,Nat.mod_eq_of_lt hq] at h
  rw [h]
  simp [Nat.add_mod,Nat.mul_mod,Nat.mod_eq_of_lt hq]

theorem rev_lower (m x : Nat) : x%10 *10^m≤R (m+1) x := by
  rw [reverse_succ]; omega

/-- If the first 1 L 8 state does not grow, its next such state necessarily
grows, since its leading digit is 8/9 and its units digit is 7/8/9. -/
theorem forced_exit (m l : Nat) (hl:8*10^m≤l)
    (hlt:l<10^(m+1)) (hj:l+R (m+1) l<10^(m+1)) :
    let j:=l+R (m+1) l
    let lp:=8*10^(m+1)+j+R (m+1) j+1
    lp<10^(m+2) ∧ 10^(m+2)≤lp+R (m+2) lp := by
  dsimp
  let Q:=10^m
  let j:=l+R (m+1) l
  let lp:=8*10^(m+1)+j+R (m+1) j+1
  have hp:0<Q:=Nat.pow_pos (by decide)
  have ha:8≤l/Q:=by
    apply (Nat.le_div_iff_mul_le hp).2
    exact hl
  have ha':l/Q<10:=by
    apply (Nat.div_lt_iff_lt_mul hp).2
    simpa [Q,Nat.pow_succ,Nat.mul_comm] using hlt
  have hb:l%10≤1:=by
    have hR:=rev_lower m l
    have hlt':l+R (m+1) l<10*Q:=by simpa [Q,Nat.pow_succ,Nat.mul_comm] using hj
    by_cases hh:l%10≤1
    · exact hh
    · exfalso
      have h2:=Nat.mul_le_mul_right Q (show 2≤l%10 by omega)
      change l%10*Q≤R (m+1) l at hR
      change 8*Q≤l at hl
      omega
  have hab:l/Q+l%10≤9:=by
    by_cases hh:l/Q+l%10≤9
    · exact hh
    · exfalso
      have h9:l/Q=9:=by omega
      have h1:l%10=1:=by omega
      have hs:=Nat.div_mul_le_self l Q
      rw [h9] at hs
      have hr:=rev_lower m l
      rw [h1] at hr
      change 1*Q≤R (m+1) l at hr
      have hlt':l+R (m+1) l<10*Q:=by simpa [Q,Nat.pow_succ,Nat.mul_comm] using hj
      omega
  have hju:j%10=l%10+l/Q:=by
    unfold j
    rw [Nat.add_mod,rev_units m l hlt]
    change (l%10+l/Q)%10=l%10+l/Q
    exact Nat.mod_eq_of_lt (by omega)
  have hja:8≤j/Q:=by
    apply (Nat.le_div_iff_mul_le hp).2
    change 8*Q≤l+R (m+1) l
    exact Nat.le_trans hl (Nat.le_add_right _ _)
  have hja':j/Q<10:=by
    apply (Nat.div_lt_iff_lt_mul hp).2
    simpa [j,Q,Nat.pow_succ,Nat.mul_comm] using hj
  have hjlt:j<10^(m+1):=hj
  have hrev:=paddedReverse_lt (m+1) j
  have hlp:lp<10^(m+2):=by
    unfold lp
    rw [show m+2=(m+1)+1 by omega,Nat.pow_succ]
    omega
  have hpu:7≤lp%10:=by
    have hpow:(8*10^(m+1))%10=0:=by simp [Nat.pow_succ,Nat.mul_mod]
    have hru:=rev_units m j hjlt
    change R (m+1) j%10=j/Q at hru
    have hu1:8≤j%10:=by omega
    have hu2:j%10≤9:=by omega
    have hmod:(8*10^(m+1)+j+R (m+1) j)%10=(j%10+R (m+1) j%10)%10:=by
      rw [Nat.add_mod (8*10^(m+1)+j) (R (m+1) j)]
      rw [Nat.add_mod (8*10^(m+1)) j,hpow,Nat.zero_add,Nat.mod_mod]
    change 7≤(8*10^(m+1)+j+R (m+1) j+1)%10
    rw [Nat.add_mod (8*10^(m+1)+j+R (m+1) j) 1,hmod,hru]
    omega
  have hlow:=rev_lower (m+1) lp
  have h7:=Nat.mul_le_mul_right (10^(m+1)) hpu
  change lp%10*10^(m+1)≤R (m+2) lp at hlow
  have hbase:8*10^(m+1)≤lp:=by unfold lp; omega
  refine ⟨hlp,?_⟩
  change 10^(m+2)≤lp+R (m+2) lp
  have hp2:10^(m+2)=10^(m+1)*10:=by rw [show m+2=(m+1)+1 by omega,Nat.pow_succ]
  rw [hp2]
  omega

theorem low_prefix (m k : Nat) (h:GuardLow m k) :
    VB m k<10^m ∧ L m k<10^(m+1) ∧ 8*10^m≤L m k ∧
    orbit (val m k) 5=C (m+1) 1 (L m k) 8 ∧
    (∀j,j<5→¬Palindrome (orbit (val m k) j)) := by
  have hp:0<10^m:=Nat.pow_pos (by decide)
  have hv:VB m k<10^m:=by
    have hr:=paddedReverse_lt m (T m k)
    have ht:=h.tlt
    unfold VB
    omega
  have hl:L m k<10^(m+1):=by
    have hd:=h.dlt
    have hr:=paddedReverse_lt m (D m k)
    unfold L
    rw [Nat.pow_succ]
    omega
  have hlower:8*10^m≤L m k:=by unfold L; omega
  have hV:VB m k+10^m=T m k+R m (T m k):=Nat.sub_add_cancel h.ugrow
  have e1:step (C m 1 k 0)=C m 1 (S m k) 1:=by
    rw [step_C _ _ _ _ (by decide) (by decide) h.klt (by decide)]
    unfold C S; omega
  have e2:step (C m 1 (S m k) 1)=C m 2 (T m k) 2:=by
    rw [step_C _ _ _ _ (by decide) (by decide) h.slt (by decide)]
    unfold C T; omega
  have e3:step (C m 2 (T m k) 2)=C m 5 (VB m k) 4:=by
    rw [step_C _ _ _ _ (by decide) (by decide) h.tlt (by decide)]
    unfold C; omega
  have e4:step (C m 5 (VB m k) 4)=C m 9 (D m k) 9:=by
    rw [step_C _ _ _ _ (by decide) (by decide) hv (by decide)]
    unfold C D; omega
  have e5:step (C m 9 (D m k) 9)=C (m+1) 1 (L m k) 8:=by
    rw [step_C _ _ _ _ (by decide) (by decide) h.dlt (by decide)]
    unfold C L
    rw [Nat.pow_succ]; omega
  refine ⟨hv,hl,hlower,?_,?_⟩
  · change step (step (step (step (step (C m 1 k 0)))))=_
    rw [e1,e2,e3,e4,e5]
  · intro j hj
    have hj':j=0∨j=1∨j=2∨j=3∨j=4:=by omega
    rcases hj' with rfl|rfl|rfl|rfl|rfl
    · exact nonpal_C _ _ _ _ (by decide) (by decide) h.klt (by decide) (by decide)
    · change ¬Palindrome (step (C m 1 k 0))
      rw [e1]
      exact nonpal_inner _ _ _ (by decide) (by decide) h.slt h.ssafe
    · change ¬Palindrome (step (step (C m 1 k 0)))
      rw [e1,e2]
      exact nonpal_inner _ _ _ (by decide) (by decide) h.tlt h.tsafe
    · change ¬Palindrome (step (step (step (C m 1 k 0))))
      rw [e1,e2,e3]
      exact nonpal_C _ _ _ _ (by decide) (by decide) hv (by decide) (by decide)
    · change ¬Palindrome (step (step (step (step (C m 1 k 0)))))
      rw [e1,e2,e3,e4]
      exact nonpal_inner _ _ _ (by decide) (by decide) h.dlt h.dsafe

theorem exit_pair (m l : Nat) (hl:l<10^m) (hg:10^m≤l+R m l) :
    let x:=l+R m l-10^m
    let k:=x+10*R m x+1
    x<10^m ∧ k<10^(m+2) ∧
    step (C m 1 l 8)=C (m+1) 1 x 9 ∧
    step (C (m+1) 1 x 9)=val (m+2) k ∧
    ¬Palindrome (C m 1 l 8) ∧ ¬Palindrome (C (m+1) 1 x 9) := by
  dsimp
  let x:=l+R m l-10^m
  have hp:0<10^m:=Nat.pow_pos (by decide)
  have hx:x<10^m:=by have hr:=paddedReverse_lt m l; unfold x; omega
  have hwide:x<10^(m+1):=by rw [Nat.pow_succ]; omega
  have hk:x+10*R m x+1<10^(m+2):=by
    have hr:=paddedReverse_lt m x
    rw [Nat.pow_add]
    simp only [show (10:Nat)^2=100 by decide]
    omega
  have hbal:x+10^m=l+R m l:=Nat.sub_add_cancel hg
  have e1:step (C m 1 l 8)=C (m+1) 1 x 9:=by
    rw [step_C _ _ _ _ (by decide) (by decide) hl (by decide)]
    unfold C
    rw [Nat.pow_succ]; omega
  have e2:step (C (m+1) 1 x 9)=val (m+2) (x+10*R m x+1):=by
    have hr:R (m+1) x=10*R m x:=by simpa using reverse_high_zeros m 1 x hx
    rw [step_C _ _ _ _ (by decide) (by decide) hwide (by decide),hr]
    unfold val C
    simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul]
    omega
  exact ⟨hx,hk,e1,e2,nonpal_C _ _ _ _ (by decide) (by decide) hl (by decide) (by decide),
    nonpal_C _ _ _ _ (by decide) (by decide) hwide (by decide) (by decide)⟩

theorem loop_pair (m l : Nat) (hl:l<10^m)
    (hj:l+R m l<10^m) (hs:l+R m l≠R m (l+R m l)) :
    let j:=l+R m l
    let lp:=8*10^m+j+R m j+1
    lp<10^(m+1) ∧
    step (C m 1 l 8)=C m 9 j 9 ∧
    step (C m 9 j 9)=C (m+1) 1 lp 8 ∧
    ¬Palindrome (C m 1 l 8) ∧ ¬Palindrome (C m 9 j 9) := by
  dsimp
  let j:=l+R m l
  let lp:=8*10^m+j+R m j+1
  have hr:=paddedReverse_lt m j
  have hlt:lp<10^(m+1):=by unfold lp; rw [Nat.pow_succ]; omega
  have e1:step (C m 1 l 8)=C m 9 j 9:=by
    rw [step_C _ _ _ _ (by decide) (by decide) hl (by decide)]
    unfold C j; omega
  have e2:step (C m 9 j 9)=C (m+1) 1 lp 8:=by
    rw [step_C _ _ _ _ (by decide) (by decide) hj (by decide)]
    change 18+10*(j+R m j+10^m*18)=8+10*(lp+10^(m+1)*1)
    unfold lp
    rw [Nat.pow_succ]; omega
  exact ⟨hlt,e1,e2,nonpal_C _ _ _ _ (by decide) (by decide) hl (by decide) (by decide),
    nonpal_inner _ _ _ (by decide) (by decide) hj hs⟩

theorem branchC (m k : Nat) (h:GuardLow m k) (hg:10^(m+1)≤J m k) :
    nextC m k<10^(m+3) ∧
    orbit (val m k) 7=val (m+3) (nextC m k) ∧
    (∀j,j<7→¬Palindrome (orbit (val m k) j)) := by
  obtain ⟨_,hl,_,hp,hs⟩:=low_prefix m k h
  obtain ⟨_,hn,e1,e2,b0,b1⟩:=exit_pair (m+1) (L m k) hl hg
  change nextC m k<10^((m+1)+2) at hn
  change step (C (m+1) 1 (L m k) 8)=C ((m+1)+1) 1 (Xc m k) 9 at e1
  change step (C ((m+1)+1) 1 (Xc m k) 9)=val ((m+1)+2) (nextC m k) at e2
  refine ⟨hn,?_,?_⟩
  · rw [show (7:Nat)=5+2 by decide,orbit_add_local,hp]
    change step (step (C (m+1) 1 (L m k) 8))=_
    rw [e1,e2]
  · intro j hj
    by_cases hb:j<5
    · exact hs j hb
    · have hc:j=5∨j=6:=by omega
      rcases hc with rfl|rfl
      · rw [hp]; exact b0
      · rw [show (6:Nat)=5+1 by decide,orbit_add_local,hp]
        change ¬Palindrome (step (C (m+1) 1 (L m k) 8))
        rw [e1]; exact b1

theorem branchD (m k : Nat) (h:GuardLow m k) (hj:J m k<10^(m+1))
    (hsj:J m k≠R (m+1) (J m k)) :
    10^(m+2)≤Jd m k ∧ nextD m k<10^(m+4) ∧
    orbit (val m k) 9=val (m+4) (nextD m k) ∧
    (∀j,j<9→¬Palindrome (orbit (val m k) j)) := by
  obtain ⟨_,hl,hlower,hp,hs⟩:=low_prefix m k h
  have hg:=forced_exit m (L m k) hlower hl hj
  change Ld m k<10^(m+2) ∧ 10^(m+2)≤Jd m k at hg
  obtain ⟨hlp,a1,a2,b0,b1⟩:=loop_pair (m+1) (L m k) hl hj hsj
  change step (C (m+1) 1 (L m k) 8)=C (m+1) 9 (J m k) 9 at a1
  change step (C (m+1) 9 (J m k) 9)=C ((m+1)+1) 1 (Ld m k) 8 at a2
  obtain ⟨_,hn,e1,e2,c0,c1⟩:=exit_pair (m+2) (Ld m k) hg.1 hg.2
  change nextD m k<10^((m+2)+2) at hn
  change step (C (m+2) 1 (Ld m k) 8)=C ((m+2)+1) 1 (Xd m k) 9 at e1
  change step (C ((m+2)+1) 1 (Xd m k) 9)=val ((m+2)+2) (nextD m k) at e2
  have h7:orbit (val m k) 7=C (m+2) 1 (Ld m k) 8:=by
    rw [show (7:Nat)=5+2 by decide,orbit_add_local,hp]
    change step (step (C (m+1) 1 (L m k) 8))=_
    rw [a1,a2]
  refine ⟨hg.2,hn,?_,?_⟩
  · rw [show (9:Nat)=7+2 by decide,orbit_add_local,h7]
    change step (step (C (m+2) 1 (Ld m k) 8))=_
    rw [e1,e2]
  · intro j hj'
    by_cases hb:j<5
    · exact hs j hb
    · have hc:j=5∨j=6∨j=7∨j=8:=by omega
      rcases hc with rfl|rfl|rfl|rfl
      · rw [hp]; exact b0
      · rw [show (6:Nat)=5+1 by decide,orbit_add_local,hp]
        change ¬Palindrome (step (C (m+1) 1 (L m k) 8))
        rw [a1]; exact b1
      · rw [h7]; exact c0
      · rw [show (8:Nat)=7+1 by decide,orbit_add_local,h7]
        change ¬Palindrome (step (C (m+2) 1 (Ld m k) 8))
        rw [e1]; exact c1

inductive AllMacro : Nat → Nat → Nat → Nat → Nat → Prop
  | ab {m k m' k' d : Nat} (h:Macro m k m' k' d) : AllMacro m k m' k' d
  | c (m k : Nat) (h:GuardLow m k) (hg:10^(m+1)≤J m k) :
      AllMacro m k (m+3) (nextC m k) 7
  | d (m k : Nat) (h:GuardLow m k) (hj:J m k<10^(m+1)) (hsj:J m k≠R (m+1) (J m k)) :
      AllMacro m k (m+4) (nextD m k) 9

theorem allmacro_sound {m k m' k' d : Nat} (h:AllMacro m k m' k' d) :
    k<10^m ∧ k'<10^m' ∧ 0<d ∧
    orbit (val m k) d=val m' k' ∧
    (∀j,j<d→¬Palindrome (orbit (val m k) j)) := by
  cases h with
  | ab h => exact macro_sound h
  | c h hg =>
    obtain ⟨hn,he,hs⟩:=branchC _ _ h hg
    exact ⟨h.klt,hn,by decide,he,hs⟩
  | d h hj hsj =>
    obtain ⟨_,hn,he,hs⟩:=branchD _ _ h hj hsj
    exact ⟨h.klt,hn,by decide,he,hs⟩

theorem existence_of_four_branch_path (m k d : Nat→Nat)
    (h:∀t, AllMacro (m t) (k t) (m (t+1)) (k (t+1)) (d t)) :
    DecimalLychrelExistence := by
  have he:∀t,orbit (val (m 0) (k 0)) (time d t)=val (m t) (k t):=by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      change orbit (val (m 0) (k 0)) (time d t+d t)=_
      rw [orbit_add_local,ih]
      exact (allmacro_sound (h t)).2.2.2.1
  have hd:∀t,0<d t:=fun t=>(allmacro_sound (h t)).2.2.1
  have cover:∀j,∃t,time d t≤j ∧ j<time d (t+1):=by
    intro j
    induction j with
    | zero =>
      refine ⟨0,by simp [time],?_⟩
      simpa [time] using hd 0
    | succ j ih =>
      obtain ⟨t,ht,hj⟩:=ih
      by_cases hz:j+1<time d (t+1)
      · exact ⟨t,by omega,hz⟩
      · refine ⟨t+1,by omega,?_⟩
        have hEq:j+1=time d (t+1):=by omega
        rw [hEq]
        change time d (t+1)<time d (t+1)+d (t+1)
        have hpos:=hd (t+1)
        omega
  refine ⟨val (m 0) (k 0),?_⟩
  intro j
  obtain ⟨t,ht,hj⟩:=cover j
  have hlt:j-time d t<d t:=by
    change j<time d t+d t at hj
    omega
  have hsplit:j=time d t+(j-time d t):=by omega
  rw [hsplit,orbit_add_local,he]
  exact (allmacro_sound (h t)).2.2.2.2 _ hlt

#print axioms Fusion196.WholeAdaptiveDetours.branchC
#print axioms Fusion196.WholeAdaptiveDetours.branchD
#print axioms Fusion196.WholeAdaptiveDetours.allmacro_sound
#print axioms Fusion196.WholeAdaptiveDetours.existence_of_four_branch_path

#print axioms Fusion196.WholeAdaptiveDetours.forced_exit
#print axioms Fusion196.WholeAdaptiveDetours.low_prefix
#print axioms Fusion196.WholeAdaptiveDetours.exit_pair
#print axioms Fusion196.WholeAdaptiveDetours.loop_pair

end Fusion196.WholeAdaptiveDetours
