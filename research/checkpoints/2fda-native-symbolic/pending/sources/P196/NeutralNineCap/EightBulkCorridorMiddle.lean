import P196.NeutralNineCap.EightBulkCorridorAdvance

/-! Correlated middle-corridor constraints before the second crop.
The actual phase12..14 right frames are the checked phase16..18 frames
at the matching spatial cut. No finite classifier is regenerated.
-/
namespace NeutralNineCap.EightBulkCorridorMiddle
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction N76LiteralBridge
open NeutralNineCap.EightBulkRotation NeutralNineCap.EightBulkCuts NeutralNineCap.EightBulkWidth
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

macro "existingCorridorMiddleWindow10" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `P196.NeutralNineCap.EightBulkCorridorAdvance
    `NeutralNineCap.EightBulkCorridorAdvance.window10))
macro "existingCorridorMiddleWindow11" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `P196.NeutralNineCap.EightBulkCorridorAdvance
    `NeutralNineCap.EightBulkCorridorAdvance.window11))
macro "existingCorridorMiddleWindow12" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `P196.NeutralNineCap.EightBulkCorridorAdvance
    `NeutralNineCap.EightBulkCorridorAdvance.window12))
macro "existingCorridorMiddleEdge" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `P196.NeutralNineCap.EightBulkCorridorAdvance
    `NeutralNineCap.EightBulkCorridorAdvance.actual_edge))

private theorem local_clock (r t : Nat) (ht : 12≤t ∧ t≤15) :
    EightBulkRotation.phase (t+4)%2=EightBulkRotation.phase t%2 ∧
      (shift (t+4)+(r+7))%8=(shift t+r)%8 := by
  have h0 : t%304=t := Nat.mod_eq_of_lt (by omega)
  have h4 : (t+4)%304=t+4 := Nat.mod_eq_of_lt (by omega)
  have hq0 : 10*t/76=1 := by omega
  have hq4 : 10*(t+4)/76=2 := by omega
  simp only [EightBulkRotation.phase,shift,h0,h4,hq0,hq4,Nat.reduceMod]
  constructor <;> omega

private theorem local_ports (r t : Nat) (ht : 12≤t ∧ t≤15) :
    lowInAt r t=lowInAt (r+7) (t+4) ∧
      highAAt r t=highAAt (r+7) (t+4) := by
  have hc := local_clock r t ht
  have hl : lowInAt r t=lowInAt (r+7) (t+4) := by
    simp only [lowInAt,hc.1,hc.2]
  have hi : highInAt r t=highInAt (r+7) (t+4) := by
    simp only [highInAt,hc.1,hc.2]
  have hw : wordAt r t=wordAt (r+7) (t+4) := by
    simp only [wordAt,hc.1,hc.2]
  refine ⟨hl,?_⟩
  simp only [highAAt,hw,hi]

private def evenFrame (l hi base j border : Nat) : PeriodicCapGluing.CapFrame :=
  ⟨l,hi,0,[base],[j],[],true,true,[base+1],[j],[],true,true,[],[border]⟩
private def oddFrame (l base : Nat) : PeriodicCapGluing.CapFrame :=
  ⟨l,0,0,[base],[],[base],true,true,[base+1],[],[base],true,true,[],[2*base]⟩

/-- Only these three physical phases are compared; there is no period4 premise. -/
private theorem local_frame (r t : Nat) (ht : t=12 ∨ t=13 ∨ t=14) :
    rightFrameAtCut r t=rightFrameAtCut (r+7) (t+4) := by
  have hp := local_ports r t (by rcases ht with rfl|rfl|rfl <;> omega)
  rcases ht with rfl|rfl|rfl
  · change evenFrame (lowInAt r 12) 1 0 (highAAt r 12) 2=
      evenFrame (lowInAt (r+7) 16) 1 0 (highAAt (r+7) 16) 2
    simp only [hp.1,hp.2]
  · change oddFrame (lowInAt r 13) 2=oddFrame (lowInAt (r+7) 17) 2
    simp only [hp.1]
  · change evenFrame (lowInAt r 14) 0 4 (highAAt r 14) 5=
      evenFrame (lowInAt (r+7) 18) 0 4 (highAAt (r+7) 18) 5
    simp only [hp.1,hp.2]

private theorem even_one_thirteen (a c : Nat) (ha : a≤18) (hc : c≤1) :
    evenTail [a,1,13] c 1 0=[1+(a+c)/10+a%10,5,5] := by
  have hq : (a+c)/10≤1 := by omega
  have hm : (1+(a+c)/10)%10=1+(a+c)/10 := by omega
  have hd : (1+(a+c)/10)/10=0 := by omega
  simp [evenTail,digits,exitCarry,hm,hd]

private theorem odd_five (b d : Nat) (hb : b≤18) (hd : d≤1) :
    oddTail [b,5] d 5=[(b+d)%10+b%10,10+(b+d)/10,10] := by
  have hq : (b+d)/10≤1 := by omega
  have hm : (5+(b+d)/10)%10=5+(b+d)/10 := by omega
  have he : (5+(b+d)/10)/10=0 := by omega
  have hs : (5+(b+d)/10)+5=10+(b+d)/10 := by omega
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hm,he,hs]

/-- The established third-coefficient alphabet is transported to the actual
phase10 one-thirteen suffix, retaining the phase11 prefix carry and the
phase12 nine-branch reset of those same rows. -/
theorem phase10_one_thirteen (r : Nat) (P : List Nat) (a : Nat)
    (X11 X12 X13 X14 X15 : List Nat)
    (h10 : Accept (rightFrameAtCut r 10) (P++[a,1,13]) X11)
    (h11 : Accept (rightFrameAtCut r 11) X11 X12)
    (h12 : Accept (rightFrameAtCut r 12) X12 X13)
    (h13 : Accept (rightFrameAtCut r 13) X13 X14)
    (h14 : Accept (rightFrameAtCut r 14) X14 X15) :
    a∈[1,3,5,10,12,14] ∧
      ∃ P11 b P12, X11=P11++[b,5] ∧
        ((b=2 ∧ exitCarry P11 (lowInAt r 11)=0) ∨
         (b=4 ∧ exitCarry P11 (lowInAt r 11)=1) ∨
         (b=6 ∧ exitCarry P11 (lowInAt r 11)=1)) ∧
        X12=P12++[2*b+exitCarry P11 (lowInAt r 11),10] ∧
        (b=4 → exitCarry P12 (lowInAt r 12)=0) := by
  have ha : a≤18 := h10.1 a (by simp)
  let c := exitCarry P (lowInAt r 10)
  have hc : c≤1 := exit_bound P (lowInAt r 10) (lowInAt_le r 10)
    (fun x hx => h10.1 x (List.mem_append_left [a,1,13] hx))
  let b := 1+(a+c)/10+a%10
  have hw10 := existingCorridorMiddleWindow10 r (P++[a,1,13]) X11 h10
  obtain ⟨P11,hP11⟩ := even_window_split P [1,13] a (lowInAt r 10) 1 0 (highAAt r 10)
  have hX11 : X11=P11++[b,5] := by
    have he := hP11.symm.trans (by simpa only [Nat.zero_add] using hw10)
    change P11++evenTail [a,1,13] c 1 0=X11++[5] at he
    rw [even_one_thirteen a c ha hc] at he
    have hh : (P11++[b,5])++[5]=X11++[5] := by
      simpa only [b,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hb : b≤18 := h11.1 b (by rw [hX11]; simp)
  let d := exitCarry P11 (lowInAt r 11)
  have hd : d≤1 := exit_bound P11 (lowInAt r 11) (lowInAt_le r 11) (by
    intro x hx
    apply h11.1 x
    rw [hX11]
    exact List.mem_append_left [b,5] hx)
  let q := (b+d)/10
  have hq : q≤1 := by dsimp only [q]; omega
  let u := (b+d)%10+b%10
  have hw11 := existingCorridorMiddleWindow11 r X11 X12 h11
  rw [hX11] at hw11
  obtain ⟨P12,hP12⟩ := odd_window_split P11 [b,5] (lowInAt r 11) 5
  have hX12 : X12=P12++[u,10+q] := by
    have he := hP12.symm.trans hw11
    change P12++oddTail [b,5] d 5=X12++[10] at he
    rw [odd_five b d hb hd] at he
    have hh : (P12++[u,10+q])++[10]=X12++[10] := by
      simpa only [u,q,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hX12cat : X12=(P12++[u])++[10+q] := by
    simpa only [List.append_assoc,List.singleton_append] using hX12
  let e := exitCarry (P12++[u]) (lowInAt r 12)
  have he : e≤1 := exit_bound (P12++[u]) (lowInAt r 12) (lowInAt_le r 12) (by
    intro x hx
    apply h12.1 x
    rw [hX12cat]
    exact List.mem_append_left [10+q] hx)
  have hw12 := existingCorridorMiddleWindow12 r X12 X13 h12
  rw [hX12cat] at hw12
  have hterminal : (10+q+e)/10+(10+q+1)%10=2 := by
    have hl := congrArg (fun L : List Nat => L.getLastD 0) hw12
    simpa only [existingEightOuterRawLast,Nat.zero_add,List.getLastD_concat,
      exit_append,exitCarry,e] using hl
  have hq0 : q=0 := by
    have hv : (10+q+e)/10=1 := by omega
    have hm : (10+q+1)%10=1+q := by omega
    omega
  have hbd : b+d<10 := by dsimp only [q] at hq0; omega
  have hb10 : b<10 := by omega
  have hu : u=2*b+d := by
    dsimp only [u]
    rw [Nat.mod_eq_of_lt hbd,Nat.mod_eq_of_lt hb10]
    omega
  have hX12' : X12=P12++[2*b+d,10] := by
    simpa only [hq0,hu,Nat.add_zero] using hX12
  have h16 : Accept (rightFrameAtCut (r+7) 16) (P12++[2*b+d,10]) X13 := by
    rw [←local_frame r 12 (Or.inl rfl),←hX12']
    exact h12
  have h17 : Accept (rightFrameAtCut (r+7) 17) X13 X14 := by
    rw [←local_frame r 13 (Or.inr (Or.inl rfl))]
    exact h13
  have h18 : Accept (rightFrameAtCut (r+7) 18) X14 X15 := by
    rw [←local_frame r 14 (Or.inr (Or.inr rfl))]
    exact h14
  have hout := EightBulkAfterSecondCrop.phase16_penultimate (r+7) P12 (2*b+d)
    X13 X14 X15 h16 h17 h18
  have hopt : (b=2 ∧ d=0) ∨ (b=4 ∧ d=1) ∨ (b=6 ∧ d=1) := by
    have hvals := hout.1
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hvals
    rcases hvals with hv|hv|hv <;> omega
  have hb246 : b=2 ∨ b=4 ∨ b=6 := by omega
  have haopts : a=1 ∨ a=3 ∨ a=5 ∨ a=10 ∨ a=12 ∨ a=14 := by
    dsimp only [b] at hb246
    by_cases ha9 : a=9
    · have hm : a%10=9 := by omega
      have hq : (a+c)/10≤1 := by omega
      omega
    · by_cases halo : a<9
      · have hm : a%10=a := Nat.mod_eq_of_lt (by omega)
        have hq : (a+c)/10=0 := Nat.div_eq_of_lt (by omega)
        omega
      · have hm : a%10=a-10 := by omega
        have hq : (a+c)/10=1 := by omega
        omega
  refine ⟨?_,P11,b,P12,hX11,hopt,hX12',?_⟩
  · simpa only [List.mem_cons,List.mem_nil_iff,or_false] using haopts
  · intro hb4
    have hd1 : d=1 := by omega
    have hz : 2*b+d=9 := by omega
    rw [(local_ports r 12 (by omega)).1]
    exact hout.2 hz

private theorem odd_ten_six (x e : Nat)
    (_hx : x≤18) (_he : e≤1) (hq : (x+e)/10=1) :
    oddTail [x,10,6] e 5=[(x+e)%10+(x+1)%10,1,13,10] := by
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hq]

/-- The carry into the phase9 ten is the one forced in the previous
actual corridor. Its preceding coefficient has six correlated value/carry
possibilities, not an independently chosen binary inlet. -/
theorem phase9_ten_six_predecessor (r : Nat)
    (R9 R10 R11 R12 R13 R14 R15 Q9 : List Nat)
    (hroot : wordAt r 9++R9=Q9++[10,6])
    (hcarry : exitCarry Q9 (lowInAt r 9)=1)
    (h9 : Accept (rightFrameAtCut r 9) (wordAt r 9++R9) (wordAt r 10++R10))
    (h10 : Accept (rightFrameAtCut r 10) (wordAt r 10++R10) (wordAt r 11++R11))
    (h11 : Accept (rightFrameAtCut r 11) (wordAt r 11++R11) (wordAt r 12++R12))
    (h12 : Accept (rightFrameAtCut r 12) (wordAt r 12++R12) (wordAt r 13++R13))
    (h13 : Accept (rightFrameAtCut r 13) (wordAt r 13++R13) (wordAt r 14++R14))
    (h14 : Accept (rightFrameAtCut r 14) (wordAt r 14++R14) (wordAt r 15++R15)) :
    ∃ P x, wordAt r 9++R9=P++[x,10,6] ∧
      ((x=10 ∧ exitCarry P (lowInAt r 9)=0) ∨
       (x=11 ∧ exitCarry P (lowInAt r 9)=0) ∨
       (x=12 ∧ exitCarry P (lowInAt r 9)=0) ∨
       (x=14 ∧ exitCarry P (lowInAt r 9)=1) ∨
       (x=15 ∧ exitCarry P (lowInAt r 9)=1) ∨
       (x=16 ∧ exitCarry P (lowInAt r 9)=1)) := by
  have hQne : Q9≠[] := by
    intro hz
    have hl := congrArg List.length hroot
    simp only [hz,List.length_append,wordAt_length,List.length_cons,List.length_nil] at hl
    omega
  rcases List.eq_nil_or_concat Q9 with hz|⟨P,x,hP⟩
  · exact False.elim (hQne hz)
  · rw [List.concat_eq_append] at hP
    have hsource : wordAt r 9++R9=P++[x,10,6] := by
      simpa only [hP,List.append_assoc,List.singleton_append] using hroot
    have hx : x≤18 := h9.1 x (by rw [hsource]; simp)
    let e := exitCarry P (lowInAt r 9)
    have he : e≤1 := exit_bound P (lowInAt r 9) (lowInAt_le r 9)
      (fun a ha => h9.1 a (by rw [hsource]; exact List.mem_append_left [x,10,6] ha))
    have hq : (x+e)/10=1 := by
      rw [hP,exit_append] at hcarry
      simpa only [exitCarry,e] using hcarry
    let a := (x+e)%10+(x+1)%10
    have hw9 := existingCorridorAdvanceWindow9 r (wordAt r 9++R9) (wordAt r 10++R10) h9
    rw [hsource] at hw9
    obtain ⟨P10,hP10⟩ := odd_window_split P [x,10,6] (lowInAt r 9) 5
    have hX10 : wordAt r 10++R10=P10++[a,1,13] := by
      have hh := hP10.symm.trans hw9
      change P10++oddTail [x,10,6] e 5=(wordAt r 10++R10)++[10] at hh
      rw [odd_ten_six x e hx he hq] at hh
      have ht : (P10++[a,1,13])++[10]=(wordAt r 10++R10)++[10] := by
        simpa only [a,List.append_assoc,List.cons_append,List.nil_append] using hh
      exact (List.append_cancel_right ht).symm
    have ha := (phase10_one_thirteen r P10 a (wordAt r 11++R11)
      (wordAt r 12++R12) (wordAt r 13++R13) (wordAt r 14++R14)
      (wordAt r 15++R15) (by rw [←hX10]; exact h10) h11 h12 h13 h14).1
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at ha
    refine ⟨P,x,hsource,?_⟩
    change (x=10 ∧ e=0) ∨ (x=11 ∧ e=0) ∨ (x=12 ∧ e=0) ∨
      (x=14 ∧ e=1) ∨ (x=15 ∧ e=1) ∨ (x=16 ∧ e=1)
    have hx10 : 10≤x := by
      apply Classical.byContradiction
      intro hlo
      have hx9 : x=9 := by omega
      have he1 : e=1 := by omega
      have ha0 : a=0 := by
        dsimp only [a]
        rw [hx9,he1] <;> rfl
      omega
    have hm0 : (x+e)%10=x+e-10 := by omega
    have hm1 : (x+1)%10=x-9 := by omega
    dsimp only [a] at ha
    rw [hm0,hm1] at ha
    rcases ha with ha|ha|ha|ha|ha|ha <;> omega

/-- A complete actual return in the root five-tail branch inherits the
same phase9 prefix constraint. No periodicity of a truncated row is assumed. -/
theorem returning_five_tail_phase9_prefix (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (Q : List Nat) (a0 : Nat) (hroot : word 0++R 0=Q++[a0,0,1,1,4]) :
    ∃ P x, word 9++R 9=P++[x,10,6] ∧
      ((x=10 ∧ exitCarry P (lowInAt 0 9)=0) ∨
       (x=11 ∧ exitCarry P (lowInAt 0 9)=0) ∨
       (x=12 ∧ exitCarry P (lowInAt 0 9)=0) ∨
       (x=14 ∧ exitCarry P (lowInAt 0 9)=1) ∨
       (x=15 ∧ exitCarry P (lowInAt 0 9)=1) ∨
       (x=16 ∧ exitCarry P (lowInAt 0 9)=1)) := by
  have ha := EightBulkCorridorAdvance.returning_five_tail_crop_constraints k R hk h Q a0 hroot
  obtain ⟨_,_,_,P9,_,_,_,_,h9,hc9,_⟩ := ha.1
  exact phase9_ten_six_predecessor 0 (R 9) (R 10) (R 11) (R 12)
    (R 13) (R 14) (R 15) P9 h9 hc9
    (existingCorridorMiddleEdge k R hk h 9 (by decide))
    (existingCorridorMiddleEdge k R hk h 10 (by decide))
    (existingCorridorMiddleEdge k R hk h 11 (by decide))
    (existingCorridorMiddleEdge k R hk h 12 (by decide))
    (existingCorridorMiddleEdge k R hk h 13 (by decide))
    (existingCorridorMiddleEdge k R hk h 14 (by decide))

#print axioms phase10_one_thirteen
#print axioms phase9_ten_six_predecessor
#print axioms returning_five_tail_phase9_prefix
end NeutralNineCap.EightBulkCorridorMiddle
