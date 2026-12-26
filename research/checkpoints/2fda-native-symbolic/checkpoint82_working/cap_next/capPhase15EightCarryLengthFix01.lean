import Lean.PrivateName
import P196.NeutralNineCap.EightBulkAfterSecondCrop
import P196.N228RootSuffixObstruction.Bridge

/-! The genuine phase15 predecessor8 has exactly three correlated
carry patterns through phase21. The coefficient18 boundary remains. -/
namespace NeutralNineCap.EightBulkPhaseFifteenEightCarryProfile
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction N76LiteralBridge
open NeutralNineCap.EightBulkCuts NeutralNineCap.EightBulkWidth

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

macro "existingEightCarryWindow16" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkAfterSecondCrop
    `NeutralNineCap.EightBulkAfterSecondCrop.window16))
macro "existingEightCarryWindow17" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkAfterSecondCrop
    `NeutralNineCap.EightBulkAfterSecondCrop.window17))
macro "existingEightCarryWindow18" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkAfterSecondCrop
    `NeutralNineCap.EightBulkAfterSecondCrop.window18))

private theorem bit_options (c : Nat) (hc : c≤1) : c=0 ∨ c=1 := by omega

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

def TerminalOptions (a c : Nat) : Prop :=
  (a=2 ∧ c=0) ∨ (a=4 ∧ c=1) ∨ (a=6 ∧ c=1)

def CarryCases (u v w a c : Nat) : Prop :=
  (u=0 ∧ v=0 ∧ w=0 ∧ a=4 ∧ c=1) ∨
  (u=0 ∧ v=1 ∧ w=0 ∧ a=6 ∧ c=1) ∨
  (u=1 ∧ v=1 ∧ w=1 ∧ a=2 ∧ c=0)

private theorem crop_image (P : List Nat) (l : Nat) (hc : exitCarry P l≤1) :
    aligned (P++[8,9,11,4]) l 0=
      aligned P l 0++[17+exitCarry P l,9,2,9] := by
  rw [aligned_append]
  rcases bit_options (exitCarry P l) hc with hbit|hbit <;>
    simp [NeutralRunInverse.aligned,digits,exitCarry,hbit]

private theorem crop_exit (P : List Nat) (l : Nat) (hc : exitCarry P l≤1) :
    exitCarry (P++[8,9,11,4]) l=0 := by
  rw [exit_append]
  rcases bit_options (exitCarry P l) hc with hbit|hbit <;>
    simp [exitCarry,hbit]

private theorem crop_length_impossible (n : Nat) (h : 5=1+(8+n)) : False := by omega

private theorem crop_extended (r : Nat) (P Rs : List Nat)
    (h15 : Accept (rightFrameAtCut r 15) (P++[8,9,11,4]) (wordAt r 16++Rs)) :
    ∃ P16, wordAt r 16++Rs=
        P16++[17+exitCarry P (lowInAt r 15),9,2,9,10] ∧
      aligned P (lowInAt r 15) 0=[vPrevAt r 15]++P16 := by
  have hc := prefix_bound r 15 P [8,9,11,4] (wordAt r 16++Rs) h15
  have hw := crop15_window r (P++[8,9,11,4]) (wordAt r 16++Rs) h15
  rw [crop_exit P (lowInAt r 15) hc,crop_image P (lowInAt r 15) hc] at hw
  simp only [Nat.add_zero,List.append_assoc,List.cons_append,List.nil_append] at hw
  obtain ⟨P16,hX16⟩ : ∃ P16, wordAt r 16++Rs=
      P16++[17+exitCarry P (lowInAt r 15),9,2,9,10] := by
    cases hp : aligned P (lowInAt r 15) 0 with
    | nil =>
      have hl := congrArg List.length hw
      have hbad : 5=1+(8+Rs.length) := by
        simpa only [hp,List.length_append,List.length_cons,List.length_nil,
          wordAt_length,Nat.zero_add,Nat.add_zero,Nat.reduceAdd,Nat.add_comm] using hl
      exact False.elim (crop_length_impossible Rs.length hbad)
    | cons v P16 =>
      have ht := congrArg List.tail hw
      refine ⟨P16,?_⟩
      simpa only [hp,List.cons_append,List.nil_append,List.tail_cons] using ht.symm
  refine ⟨P16,hX16,?_⟩
  have hh : aligned P (lowInAt r 15) 0++
        [17+exitCarry P (lowInAt r 15),9,2,9,10]=
      ([vPrevAt r 15]++P16)++
        [17+exitCarry P (lowInAt r 15),9,2,9,10] := by
    rw [hX16] at hw
    simpa only [List.append_assoc] using hw
  exact List.append_cancel_right hh

private theorem image16 (u c : Nat) (hu : u≤1) (hc : c≤1) :
    evenTail [17+u,9,2,9,10] c 1 0=[7+u,12,12,0,2] := by
  rcases bit_options u hu with rfl|rfl <;>
    rcases bit_options c hc with rfl|rfl <;> rfl

private theorem image17 (u v : Nat) (hu : u≤1) (hv : v≤1) :
    oddTail [7+u,12,12,0] v 2=[15+2*u+v,5,5,1,4] := by
  rcases bit_options u hu with rfl|rfl <;>
    rcases bit_options v hv with rfl|rfl <;> rfl

private theorem image18 (u v c : Nat) (hu : u≤1) (hv : v≤1) (hc : c≤1) :
    evenTail [15+2*u+v,5,5,1] c 0 4=[11+2*u+v,10,6,5] := by
  rcases bit_options u hu with rfl|rfl <;>
    rcases bit_options v hv with rfl|rfl <;>
    rcases bit_options c hc with rfl|rfl <;> rfl

private theorem image19 (u v w : Nat) (hu : u≤1) (hv : v≤1) (hw : w≤1) :
    oddTail [11+2*u+v,10,6] w 5=[3+4*u+2*v+w,1,13,10] := by
  rcases bit_options u hu with rfl|rfl <;>
    rcases bit_options v hv with rfl|rfl <;>
    rcases bit_options w hw with rfl|rfl <;> rfl

private theorem last_bounds (u v w : Nat) (hu : u≤1) (hv : v≤1) (hw : w≤1) :
    3≤3+4*u+2*v+w ∧ 3+4*u+2*v+w≤10 := by omega

private theorem image20 (D c : Nat) (hlo : 3≤D) (hhi : D≤10) (hc : c≤1) :
    evenTail [D,1,13] c 1 0=[1+(D+c)/10+D%10,5,5] := by
  have hx : D=3 ∨ D=4 ∨ D=5 ∨ D=6 ∨ D=7 ∨ D=8 ∨ D=9 ∨ D=10 := by omega
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases bit_options c hc with rfl|rfl <;> rfl

private theorem terminal_select (D c a e : Nat)
    (hlo : 3≤D) (hhi : D≤10) (hc : c≤1)
    (ha : a=1+(D+c)/10+D%10) (hopt : TerminalOptions a e) :
    (D=3 ∧ a=4 ∧ e=1) ∨ (D=5 ∧ a=6 ∧ e=1) ∨ (D=10 ∧ a=2 ∧ e=0) := by
  have hx : D=3 ∨ D=4 ∨ D=5 ∨ D=6 ∨ D=7 ∨ D=8 ∨ D=9 ∨ D=10 := by omega
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases bit_options c hc with rfl|rfl <;>
    rcases hopt with hopt|hopt|hopt <;>
    simp_all only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] <;> omega

private theorem first_case (u v w : Nat)
    (h : 3+4*u+2*v+w=3) : u=0 ∧ v=0 ∧ w=0 := by omega

private theorem second_case (u v w : Nat) (hw : w≤1)
    (h : 3+4*u+2*v+w=5) : u=0 ∧ v=1 ∧ w=0 := by omega

private theorem third_case (u v w : Nat) (hv : v≤1) (hw : w≤1)
    (h : 3+4*u+2*v+w=10) : u=1 ∧ v=1 ∧ w=1 := by omega

def Profile (r : Nat) (R : Nat → List Nat) (P P21 : List Nat) (a : Nat) : Prop :=
  ∃ P16 P17 P18 P19 P20 : List Nat, ∃ u v w : Nat,
    u=exitCarry P (lowInAt r 15) ∧
    v=exitCarry P17 (lowInAt r 17) ∧ w=exitCarry P19 (lowInAt r 19) ∧
    u≤1 ∧ v≤1 ∧ w≤1 ∧
    CarryCases u v w a (exitCarry P21 (lowInAt r 21)) ∧
    aligned P (lowInAt r 15) 0=[vPrevAt r 15]++P16 ∧
    wordAt r 16++R 16=P16++[17+u,9,2,9,10] ∧
    wordAt r 17++R 17=P17++[7+u,12,12,0] ∧
    wordAt r 18++R 18=P18++[15+2*u+v,5,5,1] ∧
    wordAt r 19++R 19=P19++[11+2*u+v,10,6] ∧
    wordAt r 20++R 20=P20++[3+4*u+2*v+w,1,13] ∧
    wordAt r 21++R 21=P21++[a,5]

private theorem last_cell_eq (P Q : List Nat) (a b : Nat)
    (h : P++[a]=Q++[b]) : a=b := by
  have hh := congrArg (fun L : List Nat => L.getLastD 0) h
  simpa only [List.getLastD_concat] using hh

/-- Each carry refers to its actual shorter prefix; the third case
retains H18 and F18, rather than dropping that boundary. -/
theorem phase15_eight_carry_profile
    (r : Nat) (R : Nat → List Nat) (P P21 : List Nat) (a : Nat)
    (hrow15 : wordAt r 15++R 15=P++[8,9,11,4])
    (hrow21 : wordAt r 21++R 21=P21++[a,5])
    (hoptions : TerminalOptions a (exitCarry P21 (lowInAt r 21)))
    (hsteps : ∀ t, 15≤t → t<21 →
      Accept (rightFrameAtCut r t) (wordAt r t++R t) (wordAt r (t+1)++R (t+1))) :
    Profile r R P P21 a := by
  have h15 := hsteps 15 (by decide) (by decide)
  have h15' : Accept (rightFrameAtCut r 15) (P++[8,9,11,4])
      (wordAt r 16++R 16) := by
    rw [←hrow15]
    exact h15
  let u := exitCarry P (lowInAt r 15)
  have hu : u≤1 := prefix_bound r 15 P [8,9,11,4] (wordAt r 16++R 16) h15'
  obtain ⟨P16,h16,hcrop⟩ := crop_extended r P (R 16) h15'
  change wordAt r 16++R 16=P16++[17+u,9,2,9,10] at h16
  have h16' : Accept (rightFrameAtCut r 16) (P16++[17+u,9,2,9,10])
      (wordAt r 17++R 17) := by
    rw [←h16]
    exact hsteps 16 (by decide) (by decide)
  let c16 := exitCarry P16 (lowInAt r 16)
  have hc16 : c16≤1 := prefix_bound r 16 P16 [17+u,9,2,9,10]
    (wordAt r 17++R 17) h16'
  have hw16 := existingEightCarryWindow16 r (P16++[17+u,9,2,9,10])
    (wordAt r 17++R 17) h16'
  obtain ⟨P17,hs16⟩ := even_window_split P16 [9,2,9,10] (17+u)
    (lowInAt r 16) 1 0 (highAAt r 16)
  have h17 : wordAt r 17++R 17=P17++[7+u,12,12,0] := by
    have hh := hs16.symm.trans (by simpa only [Nat.zero_add] using hw16)
    change P17++evenTail [17+u,9,2,9,10] c16 1 0=(wordAt r 17++R 17)++[2] at hh
    rw [image16 u c16 hu hc16] at hh
    have he : (P17++[7+u,12,12,0])++[2]=(wordAt r 17++R 17)++[2] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right he).symm
  have h17' : Accept (rightFrameAtCut r 17) (P17++[7+u,12,12,0])
      (wordAt r 18++R 18) := by
    rw [←h17]
    exact hsteps 17 (by decide) (by decide)
  let v := exitCarry P17 (lowInAt r 17)
  have hv : v≤1 := prefix_bound r 17 P17 [7+u,12,12,0] (wordAt r 18++R 18) h17'
  have hw17 := existingEightCarryWindow17 r (P17++[7+u,12,12,0])
    (wordAt r 18++R 18) h17'
  obtain ⟨P18,hs17⟩ := odd_window_split P17 [7+u,12,12,0] (lowInAt r 17) 2
  have h18 : wordAt r 18++R 18=P18++[15+2*u+v,5,5,1] := by
    have hh := hs17.symm.trans hw17
    change P18++oddTail [7+u,12,12,0] v 2=(wordAt r 18++R 18)++[4] at hh
    rw [image17 u v hu hv] at hh
    have he : (P18++[15+2*u+v,5,5,1])++[4]=(wordAt r 18++R 18)++[4] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right he).symm
  have h18' : Accept (rightFrameAtCut r 18) (P18++[15+2*u+v,5,5,1])
      (wordAt r 19++R 19) := by
    rw [←h18]
    exact hsteps 18 (by decide) (by decide)
  let c18 := exitCarry P18 (lowInAt r 18)
  have hc18 : c18≤1 := prefix_bound r 18 P18 [15+2*u+v,5,5,1]
    (wordAt r 19++R 19) h18'
  have hw18 := existingEightCarryWindow18 r (P18++[15+2*u+v,5,5,1])
    (wordAt r 19++R 19) h18'
  obtain ⟨P19,hs18⟩ := even_window_split P18 [5,5,1] (15+2*u+v)
    (lowInAt r 18) 0 4 (highAAt r 18)
  have h19 : wordAt r 19++R 19=P19++[11+2*u+v,10,6] := by
    have hh := hs18.symm.trans hw18
    change P19++evenTail [15+2*u+v,5,5,1] c18 0 4=(wordAt r 19++R 19)++[5] at hh
    rw [image18 u v c18 hu hv hc18] at hh
    have he : (P19++[11+2*u+v,10,6])++[5]=(wordAt r 19++R 19)++[5] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right he).symm
  have h19' : Accept (rightFrameAtCut r 19) (P19++[11+2*u+v,10,6])
      (wordAt r 20++R 20) := by
    rw [←h19]
    exact hsteps 19 (by decide) (by decide)
  let w := exitCarry P19 (lowInAt r 19)
  have hw : w≤1 := prefix_bound r 19 P19 [11+2*u+v,10,6] (wordAt r 20++R 20) h19'
  let D := 3+4*u+2*v+w
  have hDb : 3≤D ∧ D≤10 := last_bounds u v w hu hv hw
  have hw19 := window19 r (P19++[11+2*u+v,10,6]) (wordAt r 20++R 20) h19'
  obtain ⟨P20,hs19⟩ := odd_window_split P19 [11+2*u+v,10,6] (lowInAt r 19) 5
  have h20 : wordAt r 20++R 20=P20++[D,1,13] := by
    have hh := hs19.symm.trans hw19
    change P20++oddTail [11+2*u+v,10,6] w 5=(wordAt r 20++R 20)++[10] at hh
    rw [image19 u v w hu hv hw] at hh
    have he : (P20++[D,1,13])++[10]=(wordAt r 20++R 20)++[10] := by
      simpa only [D,List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right he).symm
  have h20' : Accept (rightFrameAtCut r 20) (P20++[D,1,13])
      (wordAt r 21++R 21) := by
    rw [←h20]
    exact hsteps 20 (by decide) (by decide)
  let c20 := exitCarry P20 (lowInAt r 20)
  have hc20 : c20≤1 := prefix_bound r 20 P20 [D,1,13] (wordAt r 21++R 21) h20'
  let A := 1+(D+c20)/10+D%10
  have hw20 := window20 r (P20++[D,1,13]) (wordAt r 21++R 21) h20'
  obtain ⟨V21,hs20⟩ := even_window_split P20 [1,13] D
    (lowInAt r 20) 1 0 (highAAt r 20)
  have h21 : wordAt r 21++R 21=V21++[A,5] := by
    have hh := hs20.symm.trans (by simpa only [Nat.zero_add] using hw20)
    change V21++evenTail [D,1,13] c20 1 0=(wordAt r 21++R 21)++[5] at hh
    rw [image20 D c20 hDb.1 hDb.2 hc20] at hh
    have he : (V21++[A,5])++[5]=(wordAt r 21++R 21)++[5] := by
      simpa only [A,List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right he).symm
  have ha : a=A := by
    have hh : (P21++[a])++[5]=(V21++[A])++[5] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hrow21.symm.trans h21
    exact last_cell_eq P21 V21 a A (List.append_cancel_right hh)
  have hselect := terminal_select D c20 a (exitCarry P21 (lowInAt r 21))
    hDb.1 hDb.2 hc20 ha hoptions
  have hcases : CarryCases u v w a (exitCarry P21 (lowInAt r 21)) := by
    rcases hselect with ⟨hD,ha4,he⟩|⟨hD,ha6,he⟩|⟨hD,ha2,he⟩
    · have hh := first_case u v w hD
      exact Or.inl ⟨hh.1,hh.2.1,hh.2.2,ha4,he⟩
    · have hh := second_case u v w hw hD
      exact Or.inr (Or.inl ⟨hh.1,hh.2.1,hh.2.2,ha6,he⟩)
    · have hh := third_case u v w hv hw hD
      exact Or.inr (Or.inr ⟨hh.1,hh.2.1,hh.2.2,ha2,he⟩)
  exact ⟨P16,P17,P18,P19,P20,u,v,w,rfl,rfl,rfl,hu,hv,hw,hcases,hcrop,
    h16,h17,h18,h19,h20,hrow21⟩

#print axioms phase15_eight_carry_profile
end NeutralNineCap.EightBulkPhaseFifteenEightCarryProfile
