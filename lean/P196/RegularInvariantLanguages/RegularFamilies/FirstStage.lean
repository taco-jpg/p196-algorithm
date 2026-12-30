import P196.RegularInvariantLanguages.RegularFamilies.Carry

/-! The entire W/P stage: initial step, exact doubling, reset, and
strict overshoot, all with arbitrary positive base and band length. -/

namespace PaperRegularFamily

open Agent120.Neutral

theorem norm_W (b r : Nat) (hb : 2≤b) :
    norm b (pairs (W b (r+2))) 0=(P b 1 r,0) := by
  rw [pairs_W b r hb]
  have hL : norm b [1,0] 0=([1,0],0) := by
    apply norm_two b 0 1 0 1 0 0 0 <;> omega
  have hC : norm b [2*b-2,2*b-3,2*b-3,2*b-2] 0=
      ([b-2,b-2,b-2,b-1],1) := by
    apply norm_four b 0 _ _ _ _ _ _ _ _ 1 1 1 1 <;> omega
  have hR : norm b [0,1] 1=([1,1],0) := by
    apply norm_two b 1 0 1 1 1 0 0 <;> omega
  have hn := norm_neutral_band b r 0 1 0 _ _ _ _ _ _ hb (by omega) (by omega) hL hC hR
  simpa [P,Nat.sub_sub] using hn

theorem word_W (b r : Nat) (hb : 2≤b) : wordStep b (W b (r+2))=P b 1 r :=
  fullNorm_of_zero b _ _ (norm_W b r hb)

theorem norm_P_low (b a r : Nat) (ha : 1≤a) (hl : 2*a<b) :
    norm b (pairs (P b a r)) 0=(P b (2*a) r,0) := by
  rw [pairs_P b a r ha (by omega)]
  have hL : norm b [2*a,2*a-1] 0=([2*a,2*a-1],0) := by
    apply norm_two b 0 _ _ _ _ 0 0 <;> omega
  have hC : norm b [2*b-2*a-1,2*b-2*a-2,2*b-2*a-2,2*b-2*a-1] 0=
      ([b-2*a-1,b-2*a-1,b-2*a-1,b-2*a],1) := by
    apply norm_four b 0 _ _ _ _ _ _ _ _ 1 1 1 1 <;> omega
  have hR : norm b [2*a-1,2*a] 1=([2*a,2*a],0) := by
    apply norm_two b 1 _ _ _ _ 0 0 <;> omega
  have hn := norm_neutral_band b r 0 1 0 _ _ _ _ _ _ (by omega)
    (by omega) (by omega) hL hC hR
  simpa [coeff,P] using hn

theorem word_P_low (b a r : Nat) (ha : 1≤a) (hl : 2*a<b) :
    wordStep b (P b a r)=P b (2*a) r :=
  fullNorm_of_zero b _ _ (norm_P_low b a r ha hl)

theorem norm_P_reset (b a r : Nat) (ha : 1≤a) (he : 2*a=b) :
    norm b (pairs (P b a r)) 0=
      (band [0,0] 0 [0,b-1,b-2,b-1] (b-1) [b-1,0] r,1) := by
  rw [pairs_P b a r ha (by omega),he]
  have hCeq : 2*b-b-1=b-1 ∧ 2*b-b-2=b-2 := by omega
  rw [hCeq.1,hCeq.2]
  have hL : norm b [b,b-1] 0=([0,0],1) := by
    apply norm_two b 0 _ _ _ _ 1 1 <;> omega
  have hC : norm b [b-1,b-2,b-2,b-1] 1=([0,b-1,b-2,b-1],0) := by
    apply norm_four b 1 _ _ _ _ _ _ _ _ 1 0 0 0 <;> omega
  have hR : norm b [b-1,b] 0=([b-1,0],1) := by
    apply norm_two b 0 _ _ _ _ 0 1 <;> omega
  have hn := norm_neutral_band b r 1 0 1 _ _ _ _ _ _ (by omega)
    (by omega) (by omega) hL hC hR
  simpa [coeff,he] using hn

theorem replicate_push (a r : Nat) (tail : List Nat) :
    List.replicate r a ++ a::tail=a::(List.replicate r a ++ tail) := by
  have hh : List.replicate r a ++ [a]=a::List.replicate r a := by
    rw [← List.replicate_succ',List.replicate_succ]
  have he := congrArg (fun w : List Nat => w++tail) hh
  simpa only [List.append_assoc,List.cons_append,List.nil_append] using he

theorem word_P_reset (b a r : Nat) (ha : 1≤a) (he : 2*a=b) :
    wordStep b (P b a r)=Wt b (r+2) := by
  rw [wordStep,fullNorm_of_one b _ _ (norm_P_reset b a r ha he)]
  simp only [band,Wt,W,List.append_assoc,List.cons_append,List.nil_append,
    List.replicate_succ]
  rw [replicate_push 0 r,replicate_push (b-1) r]

theorem norm_P_overshoot (b a r : Nat) (ha : 1≤a) (hab : a<b) (hh : b<2*a) :
    norm b (pairs (P b a r)) 0=
      (band [2*a-b,2*a-b] 0
        [2*b-2*a,2*b-2*a-2,2*b-2*a-2,2*b-2*a-1]
        (b-1) [2*a-b-1,2*a-b+1] r,1) := by
  rw [pairs_P b a r ha hab]
  have hL : norm b [2*a,2*a-1] 0=([2*a-b,2*a-b],1) := by
    apply norm_two b 0 _ _ _ _ 1 1 <;> omega
  have hC : norm b [2*b-2*a-1,2*b-2*a-2,2*b-2*a-2,2*b-2*a-1] 1=
      ([2*b-2*a,2*b-2*a-2,2*b-2*a-2,2*b-2*a-1],0) := by
    apply norm_four b 1 _ _ _ _ _ _ _ _ 0 0 0 0 <;> omega
  have hR : norm b [2*a-1,2*a] 0=([2*a-b-1,2*a-b+1],1) := by
    apply norm_two b 0 _ _ _ _ 1 1 <;> omega
  have hn := norm_neutral_band b r 1 0 1 _ _ _ _ _ _ (by omega)
    (by omega) (by omega) hL hC hR
  simpa [coeff] using hn

theorem word_P_overshoot (b a r : Nat) (ha : 1≤a) (hab : a<b) (hh : b<2*a) :
    wordStep b (P b a r)=pOvershoot b a r := by
  rw [wordStep,fullNorm_of_one b _ _ (norm_P_overshoot b a r ha hab hh)]
  simp only [pOvershoot,band,List.append_assoc]
  rfl

theorem ordinary_W (b r : Nat) (hb : 2≤b) :
    step b (val b (W b (r+2)))=val b (P b 1 r) := by
  rw [ordinary_step b _ hb (W_canonical b _ hb),word_W b r hb]

theorem ordinary_P_low (b a r : Nat) (ha : 1≤a) (hl : 2*a<b) :
    step b (val b (P b a r))=val b (P b (2*a) r) := by
  rw [ordinary_step b _ (by omega) (P_canonical b a r ha (by omega)),word_P_low b a r ha hl]

theorem ordinary_P_reset (b a r : Nat) (ha : 1≤a) (he : 2*a=b) :
    step b (val b (P b a r))=val b (Wt b (r+2)) := by
  rw [ordinary_step b _ (by omega) (P_canonical b a r ha (by omega)),word_P_reset b a r ha he]

theorem ordinary_P_overshoot (b a r : Nat) (ha : 1≤a) (hab : a<b) (hh : b<2*a) :
    step b (val b (P b a r))=val b (pOvershoot b a r) := by
  rw [ordinary_step b _ (by omega) (P_canonical b a r ha hab),word_P_overshoot b a r ha hab hh]

end PaperRegularFamily
