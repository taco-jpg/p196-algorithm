import P196.NeutralNineTailBudget.Data

/-! Actual synthetic LEFT20 windows projected to their trailing-nine run.
The original physical high-exit guard is retained, including the only
possible pure-nine nonmoving stasis phase. Pending compilation/replay. -/
namespace NeutralNineTailBudget

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge N76LiteralBridge.AlternatingCharge
open NeutralNineLeftCharge

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def targetWord (t : Nat) (P : List Nat) : List Nat :=
  (tableFrame (t%76)).targetLeft++(P++[9,9])++
    List.replicate (tableFrame (t%76)).targetRight.length 9

theorem target_as_nines (t : Nat) (P : List Nat) :
    targetWord t P=(tableFrame (t%76)).targetLeft++P++List.replicate (3-move t) 9 := by
  have ht := (table_facts t).2.2.2.1
  have hm := move_bound t
  have hn : 2+(tableFrame (t%76)).targetRight.length=3-move t := by
    change _=1-move t at ht
    omega
  have hr : [9,9]++List.replicate (tableFrame (t%76)).targetRight.length 9=
      List.replicate (3-move t) 9 := by
    change List.replicate 2 9++List.replicate _ 9=_
    rw [List.replicate_append_replicate,hn]
  simp only [targetWord,List.append_assoc,hr]

theorem target_tail (t : Nat) (P : List Nat) :
    tailNines (targetWord t P)=3-move t+
      tailNines ((tableFrame (t%76)).targetLeft++P) := by
  rw [target_as_nines,tailNines_append_nines]

theorem target_crop_tail (t : Nat) (P : List Nat) :
    tailNines P=min P.length (tailNines (targetWord t P)-(3-move t)) := by
  rw [target_tail]
  simpa only [Nat.add_sub_cancel_left] using
    (tailNines_prefix_min (tableFrame (t%76)).targetLeft P).symm

private theorem moving_target_tail_bound (t : Nat) (P : List Nat)
    (hw : P.length=20) (hm : move t=1)
    (hn : (tableFrame (t%76)).targetLeft≠[9]) :
    tailNines (targetWord t P)≤22 := by
  have hl := (table_facts t).2.2.1
  have hl1 : (tableFrame (t%76)).targetLeft.length=1 := hl.trans hm
  obtain ⟨x,hx⟩ := List.length_eq_one_iff.mp hl1
  have hxn : x≠9 := by intro h; apply hn; simpa only [h] using hx
  have hz : tailNines (tableFrame (t%76)).targetLeft=0 := by
    rw [hx]
    simpa only [List.nil_append,List.replicate_zero,List.append_nil] using
      tailNines_last_nonnine [] x 0 hxn
  have hb := tailNines_bound P
  rw [target_tail,tailNines_append,hz,hm,hw]
  split <;> omega

private theorem accepted_window (P P' : List Nat) (t : Nat)
    (h : Accept (leftFrameAt t (leftCarry P t)) (P++[9,9]) (P'++[9,9])) :
    let c := leftCarry P t
    let r := exitCarry (P++[9,9]).reverse (1-c)
    window (P++[9,9]) (tableFrame (t%76)).lowIn (1-c) [9*(1-c)]
      (highPrefix (tableFrame (t%76)) r)
      (List.replicate (tableFrame (t%76)).highRight0.length (9*c))=targetWord t P' := by
  simpa only [frameWindow,leftFrameAt,PeriodicCapGluing.leftFrame,highPrefix,
    ite_self,targetWord] using h.2.2.1

private theorem append_two_nines (A : List Nat) (r : Nat) :
    (A++List.replicate r 9)++[9,9]=A++List.replicate (r+2) 9 := by
  have h : List.replicate r 9++[9,9]=List.replicate (r+2) 9 := by
    change List.replicate r 9++List.replicate 2 9=List.replicate (r+2) 9
    exact List.replicate_append_replicate
  rw [List.append_assoc,h]

/-- Every actual accepted even LEFT20 edge erodes one free neutral cell,
after accounting for the actual move. The caller supplies the checked
phase26 charge obstruction; no RIGHT cap is assumed. -/
theorem even_run (P P' : List Nat) (t : Nat)
    (hw : P.length=20) (hw' : P'.length=20) (he : t%2=0)
    (hno : t%76=26 → P≠List.replicate 20 9)
    (h : Accept (leftFrameAt t (leftCarry P t)) (P++[9,9]) (P'++[9,9])) :
    tailNines P'+1=tailNines P+move t := by
  let f := tableFrame (t%76)
  let c := leftCarry P t
  let j := exitCarry (P++[9,9]).reverse (1-c)
  have hf := N76UniformCapGluing.table_shape (t%76) (Nat.mod_lt _ (by decide))
  have hc : c≤1 := exit_bound (P++[9,9]) f.lowIn hf.lowIn h.1
  have hg : highGuard f j=true := h.2.1
  have hH : (highPrefix f j).length=1 := by
    simpa only [he,if_pos rfl] using high_prefix_length t j
  obtain ⟨b,hb⟩ := List.length_eq_one_iff.mp hH
  have hHL : f.highLeft0.length=1 := by
    simpa only [parity76,he,if_pos rfl] using (table_facts t).2.1
  have hSum : f.highLeft0.length+f.highRight0.length=1 := hf.highSum
  have hR : f.highRight0.length=0 := by omega
  have hwin := accepted_window P P' t h
  change window (P++[9,9]) f.lowIn (1-c) [9*(1-c)]
    (highPrefix f j) (List.replicate f.highRight0.length (9*c))=targetWord t P' at hwin
  rw [hb,hR,List.replicate_zero] at hwin
  have hm := move_bound t
  have hcrop := target_crop_tail t P'
  have htb := target_tail t P'
  rcases tailNines_decompose P with hp | ⟨A,x,hx,hp⟩
  · have hl := congrArg List.length hp
    simp only [List.length_replicate,hw] at hl
    have hr : tailNines P=20 := hl.symm
    have hp20 : P=List.replicate 20 9 := by simpa only [hr] using hp
    have hQ : P++[9,9]=List.replicate 22 9 := by rw [hp20]; rfl
    have hci : c=f.lowIn := by
      change exitCarry (P++[9,9]) f.lowIn=f.lowIn
      rw [hQ]
      exact nine_exit 22 f.lowIn hf.lowIn
    have hj : j=1-c := by
      change exitCarry (P++[9,9]).reverse (1-c)=1-c
      rw [hQ,List.reverse_replicate]
      exact nine_exit 22 (1-c) (by omega)
    rw [hQ,← hci,even_nines_window 22 c b hc] at hwin
    by_cases hm0 : move t=0
    · have hbn : 9*(1-c)+b≠9 := by
        intro hbad
        have hbval : b=9*c := by omega
        have hguard : highGuard f (1-f.lowIn)=true := by
          simpa only [hj,hci] using hg
        have hprefix : highPrefix f (1-f.lowIn)=[9*f.lowIn] := by
          calc
            highPrefix f (1-f.lowIn)=highPrefix f j := by rw [hj,hci]
            _ = [b] := hb
            _ = [9*f.lowIn] := by rw [hbval,hci]
        exact hno (all_nine_stasis_phase t he hm0 hguard hprefix) hp20
      have hrt : tailNines (targetWord t P')=22 := by
        rw [← hwin]
        simpa only [List.nil_append] using tailNines_last_nonnine [] (9*(1-c)+b) 22 hbn
      rw [hw',hrt,hm0] at hcrop
      omega
    · have hm1 : move t=1 := by omega
      have hrt : 22≤tailNines (targetWord t P') := by
        rw [← hwin]
        have hh := tailNines_append_nines [9*(1-c)+b] 22
        change tailNines ((9*(1-c)+b)::List.replicate 22 9)=_ at hh
        omega
      rw [hw',hm1] at hcrop
      omega
  · let r := tailNines P
    change P=A++[x]++List.replicate r 9 at hp
    have hQ : P++[9,9]=A++x::List.replicate (r+2) 9 := by
      calc
        P++[9,9]=(A++[x]++List.replicate r 9)++[9,9] := congrArg (·++[9,9]) hp
        _ = (A++[x])++List.replicate (r+2) 9 := append_two_nines (A++[x]) r
        _ = A++x::List.replicate (r+2) 9 := by simp only [List.append_assoc,List.singleton_append]
    have hA : bounded A := by
      intro y hy
      exact h.1 y (by rw [hQ]; exact List.mem_append_left _ hy)
    have hxb : x≤18 := h.1 x (by rw [hQ]; simp)
    have hl := congrArg List.length hp
    simp only [List.length_append,List.length_cons,List.length_nil,List.length_replicate,hw] at hl
    have hr : r≤19 := by omega
    obtain ⟨B,hB,hraw⟩ := even_nonnine_window A x (r+2) f.lowIn b hA hxb hx hf.lowIn
    have hcarry : exitCarry (A++x::List.replicate (r+2) 9) f.lowIn=c := by
      change _=exitCarry (P++[9,9]) f.lowIn
      rw [hQ]
    rw [hcarry] at hraw
    rw [hQ,hraw] at hwin
    have hs := oppositeBand_scalar x (exitCarry A f.lowIn) hxb hx
      (exit_bound A f.lowIn hf.lowIn hA)
    have hrt : tailNines (targetWord t P')=r+2 := by
      rw [← hwin]
      exact tailNines_last_nonnine B (oppositeBand x) (r+2) hs.2.2.1
    rw [hw',hrt] at hcrop
    rw [hrt] at htb
    change tailNines P'+1=r+move t
    omega

/-- The complete odd window preserves its neutral suffix. An actual
moving odd target excludes pure-nine saturation at the physical left cut. -/
theorem odd_run (P P' : List Nat) (t : Nat)
    (hw : P.length=20) (hw' : P'.length=20) (ho : t%2=1)
    (h : Accept (leftFrameAt t (leftCarry P t)) (P++[9,9]) (P'++[9,9])) :
    tailNines P+move t≤tailNines P' := by
  let f := tableFrame (t%76)
  let c := leftCarry P t
  let j := exitCarry (P++[9,9]).reverse (1-c)
  let r := tailNines P
  have hf := N76UniformCapGluing.table_shape (t%76) (Nat.mod_lt _ (by decide))
  have hHlen : (highPrefix f j).length=0 := by
    have hn : ¬t%2=0 := by omega
    simpa only [if_neg hn] using high_prefix_length t j
  have hH : highPrefix f j=[] := List.length_eq_zero_iff.mp hHlen
  have hHL : f.highLeft0.length=0 := by
    have hn : ¬(t%76)%2=0 := by rw [parity76]; omega
    simpa only [if_neg hn] using (table_facts t).2.1
  have hSum : f.highLeft0.length+f.highRight0.length=1 := hf.highSum
  have hR : f.highRight0.length=1 := by omega
  have hwin := accepted_window P P' t h
  change window (P++[9,9]) f.lowIn (1-c) [9*(1-c)]
    (highPrefix f j) (List.replicate f.highRight0.length (9*c))=targetWord t P' at hwin
  rw [hH,hR] at hwin
  change window (P++[9,9]) f.lowIn (1-c) [9*(1-c)] [] [9*c]=targetWord t P' at hwin
  have hex : ∃ A, P=A++List.replicate r 9 := by
    rcases tailNines_decompose P with hp | ⟨A,x,hx,hp⟩
    · exact ⟨[],by simpa only [List.nil_append] using hp⟩
    · exact ⟨A++[x],hp⟩
  obtain ⟨A,hA⟩ := hex
  have hQ : P++[9,9]=A++List.replicate (r+2) 9 := by
    exact (congrArg (·++[9,9]) hA).trans (append_two_nines A r)
  have hbA : bounded A := by
    intro x hx
    exact h.1 x (by rw [hQ]; exact List.mem_append_left _ hx)
  have hcA := exit_bound A f.lowIn hf.lowIn hbA
  have hcarry : exitCarry A f.lowIn=c := by
    change _=exitCarry (P++[9,9]) f.lowIn
    rw [hQ,exit_append,nine_exit (r+2) _ hcA]
  have hc : c≤1 := by omega
  have hraw := odd_suffix_window A f.lowIn c (r+2) hc hcarry
  rw [hQ,hraw] at hwin
  have hrt : r+3≤tailNines (targetWord t P') := by
    rw [← hwin,tailNines_append_nines]
    omega
  have hm := move_bound t
  have hb := tailNines_bound P
  have hrm : r+move t≤20 := by
    by_cases hm1 : move t=1
    · have ht := moving_target_tail_bound t P' hw' hm1 (moving_odd_target t ho hm1)
      omega
    · omega
  have hcrop := target_crop_tail t P'
  rw [hw'] at hcrop
  change r+move t≤tailNines P'
  omega

#print axioms even_run
#print axioms odd_run
end NeutralNineTailBudget
