import P196.W20ScalarT240.Terminal56SixSixteenSixteenTwoEightTenthAlgebra
import P196.W20ScalarT240.Terminal56SixSixteenSixteenTwoEightIncomingActual

namespace W20ScalarT240.Terminal56SixSixteenSixteenTwoEightTenth
open ExceptionalPrefix ColumnNormalization Terminal76Boundary ActualPrefixForward
open Terminal56SixSixteenSixteenTwoEightIncoming
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem actual_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (t : Nat) (ht : t<240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) [])=true := by
  simp only [capsB,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact List.all_eq_true.mp hc.2 t (List.mem_range.mpr ht)

private theorem phase_lt (base s : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (hs : s≤69) : base+s<240 := by
  omega

private theorem phase_facts (base s : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (hs : s≤68) :
    base+s<240 ∧ (base+s+1)%240=base+(s+1) ∧ (base+s)%4=s%4 := by
  omega

private theorem shifted_checker (base s : Nat) (q z : List Nat) (inward : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (hs : s<80) :
    partialEdgeB (base+s) q z inward=partialEdgeB s q z inward := by
  rcases hb with rfl | rfl | rfl
  · simp only [Nat.zero_add]
  · simpa only [Nat.add_comm] using partialEdgeB_add80 s q z inward (by omega)
  · simpa only [Nat.add_comm] using partialEdgeB_add160 s q z inward hs

private theorem actual_forward
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (s : Nat) (hs : s≤68) (k : Nat) (hk : 0<k) (hkw : k≤width)
    (r : Nat) (hr : r≤k-advance s) :
    ∃ a : Fin 2,
      a.val=highCarryAt (rows.getD (base+s) []) (scalarCarry (base+s)) k ∧
      (rows.getD (base+(s+1)) []).take r=
        forwardPrefix s ((rows.getD (base+s) []).take k) a.val r := by
  have facts := phase_facts base s hb hs
  have he := actual_edge width rows hc (base+s) facts.1
  have hp := edge_partial_prefix width (base+s) (rows.getD (base+s) [])
    (rows.getD ((base+s+1)%240) []) k he facts.1 hk hkw
  have ha : advance (base+s)=advance s := by
    simp only [advance,facts.2.2]
  rw [facts.2.1,ha] at hp
  rw [shifted_checker base s _ _ _ hb (Nat.lt_of_le_of_lt hs (by decide))] at hp
  let inward := highCarryAt (rows.getD (base+s) []) (scalarCarry (base+s)) k
  have hf := partial_edge_forward s _ _ inward hp
  refine ⟨⟨inward,Nat.lt_succ_of_le hf.1⟩,rfl,?_⟩
  have cropped := congrArg (List.take r) hf.2
  simpa only [forwardPrefix,List.take_take,Nat.min_eq_left hr] using cropped

private theorem take_value (q p : List Nat) (n i : Nat) (hi : i<n)
    (hp : q.take n=p) : q.getD i 0=p.getD i 0 := by
  have value : (q.take n).getD i 0=p.getD i 0 :=
    congrArg (fun s : List Nat => s.getD i 0) hp
  simpa only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte] using value

private theorem take_succ_getD (q : List Nat) (n : Nat) (hn : n<q.length) :
    q.take (n+1)=q.take n ++ [q.getD n 0] := by
  induction q generalizing n with
  | nil => simp at hn
  | cons z zs ih =>
    cases n with
    | zero => rfl
    | succ n =>
      exact congrArg (fun p : List Nat => z::p)
        (ih n (by simpa only [List.length_cons,Nat.succ_lt_succ_iff] using hn))

private theorem getD_bound (q : List Nat) (i : Nat)
    (hq : ∀ x∈q, x≤18) : q.getD i 0≤18 := by
  induction q generalizing i with
  | nil => simp
  | cons x xs ih =>
    cases i with
    | zero => exact hq x (by simp)
    | succ i =>
      exact ih i (by
        intro y hy
        exact hq y (by simp only [List.mem_cons]; exact Or.inr hy))

abbrev X (rows : List (List Nat)) (base s i : Nat) : Nat :=
  (Q rows base s).getD i 0

private theorem value_bound
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (s i : Nat) (hs : s≤69) : X rows base s i≤18 := by
  have ports := edge_ports width (base+s) _ _
    (actual_edge width rows hc _ (phase_lt base s hb hs))
  exact getD_bound _ i ports.2.2.1

private theorem high_bound
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (s i : Nat) (hs : s≤69) : H rows base s i≤1 := by
  have ports := edge_ports width (base+s) _ _
    (actual_edge width rows hc _ (phase_lt base s hb hs))
  exact ports.2.2.2.2.1 i

private theorem extend_observed
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (s n : Nat) (hs : s≤69) (hw : n+1≤width)
    (p : List Nat) (hp : (Q rows base s).take n=p) :
    (Q rows base s).take (n+1)=p ++ [X rows base s n] := by
  have ports := edge_ports width (base+s) _ _
    (actual_edge width rows hc _ (phase_lt base s hb hs))
  have index : n<(Q rows base s).length := by rw [ports.1]; omega
  rw [take_succ_getD _ n index,hp]

private theorem step_observed
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (s : Nat) (hs : s≤68) (k : Nat) (hk : 0<k) (hkw : k≤width)
    (r : Nat) (hr : r≤k-advance s) :
    (Q rows base (s+1)).take r=
      (step s ((Q rows base s).take k) (H rows base s k)).take r := by
  obtain ⟨a,acut,out⟩ := actual_forward width rows hc base hb s hs k hk hkw r hr
  change (Q rows base (s+1)).take r=
    (step s ((Q rows base s).take k) a.val).take r at out
  rw [acut] at out
  exact out

private theorem high_recurrence
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (s i : Nat) (hs : s≤69) (hw : i<width) :
    H rows base s i=(X rows base s i+H rows base s (i+1))/10 := by
  have ports := edge_ports width (base+s) _ _
    (actual_edge width rows hc _ (phase_lt base s hb hs))
  have index : i<(Q rows base s).length := by rw [ports.1]; exact hw
  exact highCarryAt_eq _ _ i index

structure ForwardProfile (rows : List (List Nat)) (base : Nat) : Prop where
  q53 : (Q rows base 53).take 10=[12,10,5,6,7,6,4,10,8,X rows base 53 9]
  q54 : (Q rows base 54).take 10=[5,1,11,12,14,12,9,0,17,X rows base 54 9]
  q55 : (Q rows base 55).take 10=[7,6,3,5,8,8,2,10,8,X rows base 55 9]
  q56 : (Q rows base 56).take 10=[14,12,6,10,16,16,5,0,17,X rows base 56 9]
  q57 : (Q rows base 57).take 9=[8,9,7,8,14,12,5,8,X rows base 57 8]
  q58 : (Q rows base 58).take 9=[16,18,14,17,9,5,11,17,X rows base 58 8]
  q59 : (Q rows base 59).take 9=[15,16,14,13,7,15,7,10,X rows base 59 8]
  image53 : (Q rows base 54).take 10=
    (step 53 ((Q rows base 53).take 10) (H rows base 53 10)).take 10
  image54 : (Q rows base 55).take 10=
    (step 54 ((Q rows base 54).take 10) (H rows base 54 10)).take 10
  image55 : (Q rows base 56).take 10=
    (step 55 ((Q rows base 55).take 10) (H rows base 55 10)).take 10
  image56 : (Q rows base 57).take 9=
    (step 56 ((Q rows base 56).take 10) (H rows base 56 10)).take 9
  image57 : (Q rows base 58).take 9=
    (step 57 ((Q rows base 57).take 9) (H rows base 57 9)).take 9
  image58 : (Q rows base 59).take 9=
    (step 58 ((Q rows base 58).take 9) (H rows base 58 9)).take 9
  next54 : X rows base 54 9=tenth54 (X rows base 53 9) (H rows base 53 10)
  next55 : X rows base 55 9=tenth55 (X rows base 54 9) (H rows base 54 10)
  next56 : X rows base 56 9=tenth56 (X rows base 55 9) (H rows base 55 10)
  next57 : X rows base 57 8=ninth57 (X rows base 56 9) (H rows base 56 10)
  next58 : X rows base 58 8=ninth58 (X rows base 57 8) (H rows base 57 9)
  next59 : X rows base 59 8=ninth59 (X rows base 58 8) (H rows base 58 9)
  first : (X rows base 53 9+H rows base 53 10)/10=0
  third : (X rows base 55 9+H rows base 55 10)/10=0
  cut57_eight : H rows base 57 8=1
  cut59_eight : H rows base 59 8=0
  selected : SourcePort
    (X rows base 53 9) (H rows base 53 10) (H rows base 54 10) (H rows base 55 10)
    (X rows base 54 9) (X rows base 55 9) (X rows base 56 9) (X rows base 57 8)
    (H rows base 57 9) (H rows base 58 9) (H rows base 59 9)
    (X rows base 58 8) (X rows base 59 8)

theorem caps_forward_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (prior : Terminal56SixSixteenSixteenTwoEightIncoming.OriginalProfile width rows base) :
    11≤width ∧ ForwardProfile rows base := by
  have hw10 : 10≤width := prior.width_ten
  have hw9 : 9≤width := by omega
  have hw8 : 8≤width := by omega
  have hw11 : 11≤width := caps_two_zero_width width rows hc base hb
    9 hw10 prior.cut53_nine prior.cut55_nine
  have q53 : (Q rows base 53).take 10=[12,10,5,6,7,6,4,10,8,X rows base 53 9] :=
    extend_observed width rows hc base hb 53 9 (by decide) hw10 _ prior.q53
  have q54 : (Q rows base 54).take 10=[5,1,11,12,14,12,9,0,17,X rows base 54 9] :=
    extend_observed width rows hc base hb 54 9 (by decide) hw10 _ prior.q54
  have q55 : (Q rows base 55).take 10=[7,6,3,5,8,8,2,10,8,X rows base 55 9] :=
    extend_observed width rows hc base hb 55 9 (by decide) hw10 _ prior.q55
  have q56 : (Q rows base 56).take 10=[14,12,6,10,16,16,5,0,17,X rows base 56 9] :=
    extend_observed width rows hc base hb 56 9 (by decide) hw10 _ prior.q56
  have q57 : (Q rows base 57).take 9=[8,9,7,8,14,12,5,8,X rows base 57 8] :=
    extend_observed width rows hc base hb 57 8 (by decide) hw9 _ prior.q57
  have image53 := step_observed width rows hc base hb
    53 (by decide) 10 (by decide) hw10 10 (by decide)
  have image54 := step_observed width rows hc base hb
    54 (by decide) 10 (by decide) hw10 10 (by decide)
  have image55 := step_observed width rows hc base hb
    55 (by decide) 10 (by decide) hw10 10 (by decide)
  have image56 := step_observed width rows hc base hb
    56 (by decide) 10 (by decide) hw10 9 (by decide)
  have literal53 := image53
  have literal54 := image54
  have literal55 := image55
  have literal56 := image56
  rw [q53] at literal53
  rw [q54] at literal54
  rw [q55] at literal55
  rw [q56] at literal56
  have next54 : X rows base 54 9=tenth54 (X rows base 53 9) (H rows base 53 10) :=
    (take_value _ _ 10 9 (by decide) literal53).trans
      (tenth54_image (X rows base 53 9) (H rows base 53 10))
  have next55 : X rows base 55 9=tenth55 (X rows base 54 9) (H rows base 54 10) :=
    (take_value _ _ 10 9 (by decide) literal54).trans
      (tenth55_image (X rows base 54 9) (H rows base 54 10))
  have next56 : X rows base 56 9=tenth56 (X rows base 55 9) (H rows base 55 10) :=
    (take_value _ _ 10 9 (by decide) literal55).trans
      (tenth56_image (X rows base 55 9) (H rows base 55 10))
  have next57 : X rows base 57 8=ninth57 (X rows base 56 9) (H rows base 56 10) :=
    (take_value _ _ 9 8 (by decide) literal56).trans
      (ninth57_image (X rows base 56 9) (H rows base 56 10))
  have rec53 := high_recurrence width rows hc base hb 53 9 (by decide) (by omega)
  have rec55 := high_recurrence width rows hc base hb 55 9 (by decide) (by omega)
  have first : (X rows base 53 9+H rows base 53 10)/10=0 :=
    rec53.symm.trans prior.cut53_nine
  have third : (X rows base 55 9+H rows base 55 10)/10=0 :=
    rec55.symm.trans prior.cut55_nine
  let z : Fin 19 := ⟨X rows base 53 9,Nat.lt_succ_of_le
    (value_bound width rows hc base hb 53 9 (by decide))⟩
  let a : Fin 2 := ⟨H rows base 53 10,Nat.lt_succ_of_le
    (high_bound width rows hc base hb 53 10 (by decide))⟩
  let b : Fin 2 := ⟨H rows base 54 10,Nat.lt_succ_of_le
    (high_bound width rows hc base hb 54 10 (by decide))⟩
  let c : Fin 2 := ⟨H rows base 55 10,Nat.lt_succ_of_le
    (high_bound width rows hc base hb 55 10 (by decide))⟩
  let d : Fin 2 := ⟨H rows base 56 10,Nat.lt_succ_of_le
    (high_bound width rows hc base hb 56 10 (by decide))⟩
  have thirdModel : (tenth55 (tenth54 z.val a.val) b.val+c.val)/10=0 := by
    change (tenth55 (tenth54 (X rows base 53 9) (H rows base 53 10))
      (H rows base 54 10)+H rows base 55 10)/10=0
    rw [←next54,←next55]
    exact third
  have early :
      EarlyPort (X rows base 53 9) (H rows base 53 10) (H rows base 54 10)
        (H rows base 55 10) (X rows base 54 9) (X rows base 55 9)
        (X rows base 56 9) (X rows base 57 8) ∧
      13≤X rows base 57 8 ∧ X rows base 57 8≤17 := by
    have checked := early_ports z a b c d first thirdModel
    simpa only [z,a,b,c,d,←next54,←next55,←next56,←next57] using checked
  have lower57 := early.2.1
  have upper57 := early.2.2
  have rec57 := high_recurrence width rows hc base hb 57 8 (by decide) (by omega)
  have bit57 := high_bound width rows hc base hb 57 9 (by decide)
  have cut57eight : H rows base 57 8=1 := by rw [rec57]; omega
  have later : H rows base 59 8=0 ∧ X rows base 58 7=17 ∧ X rows base 59 7=10 := by
    rcases prior.later with first | second
    · have oldZero := first.1
      omega
    · exact ⟨second.2.1,second.2.2.1,second.2.2.2.1⟩
  rcases later with ⟨cut59eight,value58,value59⟩
  have q58eight : (Q rows base 58).take 8=[16,18,14,17,9,5,11,17] := by
    have extended := extend_observed width rows hc base hb 58 7 (by decide) hw8
      _ prior.boundary.q58
    simpa only [value58] using extended
  have q59eight : (Q rows base 59).take 8=[15,16,14,13,7,15,7,10] := by
    have extended := extend_observed width rows hc base hb 59 7 (by decide) hw8
      _ prior.boundary.q59
    simpa only [value59] using extended
  have q58 : (Q rows base 58).take 9=[16,18,14,17,9,5,11,17,X rows base 58 8] :=
    extend_observed width rows hc base hb 58 8 (by decide) hw9 _ q58eight
  have q59 : (Q rows base 59).take 9=[15,16,14,13,7,15,7,10,X rows base 59 8] :=
    extend_observed width rows hc base hb 59 8 (by decide) hw9 _ q59eight
  have image57 := step_observed width rows hc base hb
    57 (by decide) 9 (by decide) hw9 9 (by decide)
  have image58 := step_observed width rows hc base hb
    58 (by decide) 9 (by decide) hw9 9 (by decide)
  have literal57 := image57
  have literal58 := image58
  rw [q57] at literal57
  rw [q58] at literal58
  have next58 : X rows base 58 8=ninth58 (X rows base 57 8) (H rows base 57 9) :=
    (take_value _ _ 9 8 (by decide) literal57).trans
      (ninth58_image (X rows base 57 8) (H rows base 57 9))
  have next59 : X rows base 59 8=ninth59 (X rows base 58 8) (H rows base 58 9) :=
    (take_value _ _ 9 8 (by decide) literal58).trans
      (ninth59_image (X rows base 58 8) (H rows base 58 9))
  let r : Fin 19 := ⟨X rows base 57 8,Nat.lt_succ_of_le
    (value_bound width rows hc base hb 57 8 (by decide))⟩
  let e : Fin 2 := ⟨H rows base 57 9,Nat.lt_succ_of_le bit57⟩
  let f : Fin 2 := ⟨H rows base 58 9,Nat.lt_succ_of_le
    (high_bound width rows hc base hb 58 9 (by decide))⟩
  let g : Fin 2 := ⟨H rows base 59 9,Nat.lt_succ_of_le
    (high_bound width rows hc base hb 59 9 (by decide))⟩
  have rec59 := high_recurrence width rows hc base hb 59 8 (by decide) (by omega)
  have gate59 : (X rows base 59 8+H rows base 59 9)/10=0 :=
    rec59.symm.trans cut59eight
  have thirdLate : (ninth59 (ninth58 r.val e.val) f.val+g.val)/10=0 := by
    change (ninth59 (ninth58 (X rows base 57 8) (H rows base 57 9))
      (H rows base 58 9)+H rows base 59 9)/10=0
    rw [←next58,←next59]
    exact gate59
  have late : LatePort (X rows base 57 8) (H rows base 57 9)
      (H rows base 58 9) (H rows base 59 9) (X rows base 58 8) (X rows base 59 8) := by
    have checked := late_ports r e f g lower57 upper57 thirdLate
    simpa only [r,e,f,g,←next58,←next59] using checked
  have selected := joined_ports
    (X rows base 53 9) (H rows base 53 10) (H rows base 54 10) (H rows base 55 10)
    (X rows base 54 9) (X rows base 55 9) (X rows base 56 9) (X rows base 57 8)
    (H rows base 57 9) (H rows base 58 9) (H rows base 59 9)
    (X rows base 58 8) (X rows base 59 8)
    (high_bound width rows hc base hb 54 10 (by decide))
    (high_bound width rows hc base hb 55 10 (by decide)) early.1 late
  exact ⟨hw11,{
    q53 := q53
    q54 := q54
    q55 := q55
    q56 := q56
    q57 := q57
    q58 := q58
    q59 := q59
    image53 := image53
    image54 := image54
    image55 := image55
    image56 := image56
    image57 := image57
    image58 := image58
    next54 := next54
    next55 := next55
    next56 := next56
    next57 := next57
    next58 := next58
    next59 := next59
    first := first
    third := third
    cut57_eight := cut57eight
    cut59_eight := cut59eight
    selected := selected }⟩

structure IncomingColumnProfile (rows : List (List Nat)) (base : Nat) : Prop where
  prior : Terminal56SixSixteenSixteenTwoEightIncoming.IncomingProfile rows base
  image9 : (X rows base 52 9+L rows base 52 9)%10+
    (8+9*L rows base 52 9+(X rows base 52 9+H rows base 52 10)/10)%10=8
  high_link : H rows base 52 10=(X rows base 52 10+H rows base 52 11)/10
  low_link : L rows base 52 10=(X rows base 52 9+L rows base 52 9)/10
  image10 : (X rows base 52 10+(X rows base 52 9+L rows base 52 9)/10)%10+
    (X rows base 52 9+H rows base 52 10)%10=X rows base 53 9
  selected : IncomingPort (X rows base 53 9) (L rows base 52 9)
    (X rows base 52 9) (H rows base 52 10) (X rows base 52 10) (H rows base 52 11)

theorem caps_incoming_column
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw11 : 11≤width)
    (prior : Terminal56SixSixteenSixteenTwoEightIncoming.OriginalProfile width rows base)
    (forward : ForwardProfile rows base) :
    IncomingColumnProfile rows base := by
  have ports52 := edge_ports width (base+52) _ _
    (actual_edge width rows hc _ (phase_lt base 52 hb (by decide)))
  have value53 : (Q rows base 53).getD 8 0=8 :=
    take_value _ _ 9 8 (by decide) prior.q53
  have image9 := prior.incoming.ninth_image.symm.trans value53
  rw [prior.incoming.ninth_tag] at image9
  have highNext := high_recurrence width rows hc base hb 52 10 (by decide) (by omega)
  have index52 : 9<(Q rows base 52).length := by rw [ports52.1]; omega
  have lowNext : L rows base 52 10=(X rows base 52 9+L rows base 52 9)/10 :=
    lowCarryAt_succ _ _ 9 index52
  have image10 := caps_moving52_reflected width rows hc base hb 9 (by omega)
  change X rows base 53 9=
    (X rows base 52 10+L rows base 52 10)%10+
    (X rows base 52 9+(X rows base 52 10+H rows base 52 11)/10)%10 at image10
  rw [lowNext,←highNext] at image10
  have source := source_values
    (X rows base 53 9) (H rows base 53 10) (H rows base 54 10) (H rows base 55 10)
    (X rows base 54 9) (X rows base 55 9) (X rows base 56 9) (X rows base 57 8)
    (H rows base 57 9) (H rows base 58 9) (H rows base 59 9)
    (X rows base 58 8) (X rows base 59 8) forward.selected
  have cases53 : X rows base 53 9=0 ∨ X rows base 53 9=4 := by
    rcases source with zero | four
    · exact Or.inl zero.1
    · exact Or.inr four.1
  let l : Fin 2 := ⟨L rows base 52 9,Nat.lt_succ_of_le (ports52.2.2.2.1 9)⟩
  let s : Fin 19 := ⟨X rows base 52 9,Nat.lt_succ_of_le
    (value_bound width rows hc base hb 52 9 (by decide))⟩
  let e : Fin 2 := ⟨H rows base 52 10,Nat.lt_succ_of_le
    (high_bound width rows hc base hb 52 10 (by decide))⟩
  let t : Fin 19 := ⟨X rows base 52 10,Nat.lt_succ_of_le
    (value_bound width rows hc base hb 52 10 (by decide))⟩
  let f : Fin 2 := ⟨H rows base 52 11,Nat.lt_succ_of_le
    (high_bound width rows hc base hb 52 11 (by decide))⟩
  have selected := incoming_tenth l s e t f (X rows base 53 9)
    image9 highNext.symm image10.symm cases53
  exact {
    prior := prior.incoming
    image9 := image9
    high_link := highNext
    low_link := lowNext
    image10 := image10.symm
    selected := selected }

structure OriginalProfile (width : Nat) (rows : List (List Nat)) (base : Nat) : Prop where
  prior : Terminal56SixSixteenSixteenTwoEightIncoming.OriginalProfile width rows base
  width_eleven : 11≤width
  forward : ForwardProfile rows base
  incoming : IncomingColumnProfile rows base

theorem caps_phase56_six_sixteen_sixteen_two_eight_tenth_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (Q rows base 56).take 3=[14,12,6])
    (h16 : (Q rows base 56).getD 4 0=16)
    (hSixteen : (Q rows base 56).getD 5 0=16)
    (hTwo : (Q rows base 55).getD 6 0=2)
    (hEight : (Q rows base 61).getD 5 0=8) :
    OriginalProfile width rows base := by
  have prior :=
    caps_phase56_six_sixteen_sixteen_two_eight_incoming_profile
      width rows hc base hb h56 h16 hSixteen hTwo hEight
  obtain ⟨widthEleven,forward⟩ := caps_forward_profile width rows hc base hb prior
  have incoming := caps_incoming_column width rows hc base hb widthEleven prior forward
  exact ⟨prior,widthEleven,forward,incoming⟩

theorem caps_phase56_six_sixteen_sixteen_two_eight_tenth_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (Q rows base 56).take 3=[14,12,6])
    (h16 : (Q rows base 56).getD 4 0=16)
    (hSixteen : (Q rows base 56).getD 5 0=16)
    (hTwo : (Q rows base 55).getD 6 0=2)
    (hEight : (Q rows base 61).getD 5 0=8) :
    11≤width ∧ H rows base 57 8=1 ∧ H rows base 59 8=0 ∧
    ((X rows base 53 9=0 ∧ H rows base 53 10=0) ∨
      (X rows base 53 9=4 ∧ H rows base 53 10=1 ∧
        H rows base 54 10+H rows base 55 10=1)) ∧
    X rows base 52 9∈[0,9] ∧ X rows base 52 10∈[0,4,9,13] := by
  have p := caps_phase56_six_sixteen_sixteen_two_eight_tenth_profile
    width rows hc base hb h56 h16 hSixteen hTwo hEight
  have selected := source_values
    (X rows base 53 9) (H rows base 53 10) (H rows base 54 10) (H rows base 55 10)
    (X rows base 54 9) (X rows base 55 9) (X rows base 56 9) (X rows base 57 8)
    (H rows base 57 9) (H rows base 58 9) (H rows base 59 9)
    (X rows base 58 8) (X rows base 59 8) p.forward.selected
  refine ⟨p.width_eleven,p.forward.cut57_eight,p.forward.cut59_eight,selected,?_⟩
  have incoming := p.incoming.selected
  simp only [IncomingPort] at incoming
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  rcases incoming with first | second | third | fourth <;> omega

#print axioms caps_forward_profile
#print axioms caps_incoming_column
#print axioms caps_phase56_six_sixteen_sixteen_two_eight_tenth_profile
#print axioms caps_phase56_six_sixteen_sixteen_two_eight_tenth_values
end W20ScalarT240.Terminal56SixSixteenSixteenTwoEightTenth
