import P196.RegularInvariantLanguages.RegularFamilies.FirstStage

/-! The complete second stage, including base two, the internal 4a
threshold, and both possible carries in the overshoot middle column. -/

namespace PaperRegularFamily

open Agent120.Neutral

theorem norm_Wt (b r : Nat) (hb : 2≤b) :
    norm b (pairs (Wt b (r+1))) 0=(Q b 1 r,0) := by
  rw [pairs_Wt b r hb]
  have hL : norm b [1,0] 0=([1,0],0) := by
    apply norm_two b 0 1 0 1 0 0 0 <;> omega
  have hC : norm b [2*b-2,2*b-4,2*b-2] 0=(qCenter b 1,1) := by
    by_cases hb2 : b=2
    · subst b
      decide +kernel
    · have hl : 2<b := by omega
      have hn : norm b [2*b-2,2*b-4,2*b-2] 0=([b-2,b-3,b-1],1) := by
        apply norm_three b 0 _ _ _ _ _ _ 1 1 1 <;> omega
      simpa [qCenter,hl,Nat.sub_sub] using hn
  have hR : norm b [0,1] 1=([1,1],0) := by
    apply norm_two b 1 0 1 1 1 0 0 <;> omega
  have hn := norm_neutral_band b r 0 1 0 _ _ _ _ _ _ hb
    (by omega) (by omega) hL hC hR
  simpa [Q] using hn

theorem word_Wt (b r : Nat) (hb : 2≤b) : wordStep b (Wt b (r+1))=Q b 1 r :=
  fullNorm_of_zero b _ _ (norm_Wt b r hb)

theorem norm_Q_low (b a r : Nat) (ha : 1≤a) (hl : 2*a<b) :
    norm b (pairs (Q b a r)) 0=(Q b (2*a) r,0) := by
  rw [pairs_Q_low b a r ha hl]
  have hL : norm b [2*a,2*a-1] 0=([2*a,2*a-1],0) := by
    apply norm_two b 0 _ _ _ _ 0 0 <;> omega
  have hC : norm b [2*b-2*a-1,2*b-4*a-2,2*b-2*a-1] 0=(qCenter b (2*a),1) := by
    by_cases h4 : 4*a<b
    · have hn : norm b [2*b-2*a-1,2*b-4*a-2,2*b-2*a-1] 0=
          ([b-2*a-1,b-4*a-1,b-2*a],1) := by
        apply norm_three b 0 _ _ _ _ _ _ 1 1 1 <;> omega
      simpa [qCenter,show 2*(2*a)=4*a by omega,h4] using hn
    · have hn : norm b [2*b-2*a-1,2*b-4*a-2,2*b-2*a-1] 0=
          ([b-2*a-1,2*b-4*a-1,b-2*a-1],1) := by
        apply norm_three b 0 _ _ _ _ _ _ 1 0 1 <;> omega
      simpa [qCenter,show 2*(2*a)=4*a by omega,h4] using hn
  have hR : norm b [2*a-1,2*a] 1=([2*a,2*a],0) := by
    apply norm_two b 1 _ _ _ _ 0 0 <;> omega
  have hn := norm_neutral_band b r 0 1 0 _ _ _ _ _ _ (by omega)
    (by omega) (by omega) hL hC hR
  simpa [coeff,Q] using hn

theorem word_Q_low (b a r : Nat) (ha : 1≤a) (hl : 2*a<b) :
    wordStep b (Q b a r)=Q b (2*a) r :=
  fullNorm_of_zero b _ _ (norm_Q_low b a r ha hl)

theorem norm_Q_reset (b a r : Nat) (ha : 1≤a) (he : 2*a=b) :
    norm b (pairs (Q b a r)) 0=
      (band [0,0] 0 [b-1,b-2,b-1] (b-1) [b-1,0] r,1) := by
  rw [pairs_Q_high b a r ha (by omega) (by omega),he]
  have he₀ : 2*b-b-2=b-2 := by omega
  have he₁ : 4*b-4*a-2=2*b-2 := by omega
  rw [he₀,he₁]
  have hL : norm b [b,b-1] 0=([0,0],1) := by
    apply norm_two b 0 _ _ _ _ 1 1 <;> omega
  have hC : norm b [b-2,2*b-2,b-2] 1=([b-1,b-2,b-1],0) := by
    apply norm_three b 1 _ _ _ _ _ _ 0 1 0 <;> omega
  have hR : norm b [b-1,b] 0=([b-1,0],1) := by
    apply norm_two b 0 _ _ _ _ 0 1 <;> omega
  have hn := norm_neutral_band b r 1 0 1 _ _ _ _ _ _ (by omega)
    (by omega) (by omega) hL hC hR
  simpa [coeff,he] using hn

theorem word_Q_reset (b a r : Nat) (ha : 1≤a) (he : 2*a=b) :
    wordStep b (Q b a r)=W b (r+2) := by
  rw [wordStep,fullNorm_of_one b _ _ (norm_Q_reset b a r ha he)]
  simp only [band,W,List.append_assoc,List.cons_append,List.nil_append,
    List.replicate_succ]
  rw [replicate_push (b-1) r]

theorem norm_Q_overshoot (b a r : Nat) (ha : 1≤a) (hab : a<b) (hh : b<2*a) :
    norm b (pairs (Q b a r)) 0=
      (band [2*a-b,2*a-b] 0
        [2*b-2*a-1,(4*b-4*a-2)%b,2*b-2*a-2+(4*b-4*a-2)/b]
        (b-1) [2*a-b-1,2*a-b+1] r,1) := by
  rw [pairs_Q_high b a r ha hab (by omega)]
  have hL : norm b [2*a,2*a-1] 0=([2*a-b,2*a-b],1) := by
    apply norm_two b 0 _ _ _ _ 1 1 <;> omega
  have hm : (4*b-4*a-2)/b≤1 := by
    have hd : (4*b-4*a-2)/b<2 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
    omega
  have hC : norm b [2*b-2*a-2,4*b-4*a-2,2*b-2*a-2] 1=
      ([2*b-2*a-1,(4*b-4*a-2)%b,2*b-2*a-2+(4*b-4*a-2)/b],0) := by
    apply norm_three b 1 _ _ _ _ _ _ 0 ((4*b-4*a-2)/b) 0
    · omega
    · exact Nat.mod_lt _ (by omega)
    · omega
    · omega
    · simpa using (Nat.mod_add_div (4*b-4*a-2) b).symm
    · omega
  have hR : norm b [2*a-1,2*a] 0=([2*a-b-1,2*a-b+1],1) := by
    apply norm_two b 0 _ _ _ _ 1 1 <;> omega
  have hn := norm_neutral_band b r 1 0 1 _ _ _ _ _ _ (by omega)
    (by omega) (by omega) hL hC hR
  simpa [coeff] using hn

theorem word_Q_overshoot (b a r : Nat) (ha : 1≤a) (hab : a<b) (hh : b<2*a) :
    wordStep b (Q b a r)=qOvershoot b a r := by
  rw [wordStep,fullNorm_of_one b _ _ (norm_Q_overshoot b a r ha hab hh)]
  have hm : 2*(2*b-2*a)-2=4*b-4*a-2 := by omega
  simp only [qOvershoot,hm,band,List.append_assoc]
  rfl

theorem ordinary_Wt (b r : Nat) (hb : 2≤b) :
    step b (val b (Wt b (r+1)))=val b (Q b 1 r) := by
  rw [ordinary_step b _ hb (Wt_canonical b _ hb),word_Wt b r hb]

theorem ordinary_Q_low (b a r : Nat) (ha : 1≤a) (hl : 2*a<b) :
    step b (val b (Q b a r))=val b (Q b (2*a) r) := by
  rw [ordinary_step b _ (by omega) (Q_canonical b a r ha (by omega)),word_Q_low b a r ha hl]

theorem ordinary_Q_reset (b a r : Nat) (ha : 1≤a) (he : 2*a=b) :
    step b (val b (Q b a r))=val b (W b (r+2)) := by
  rw [ordinary_step b _ (by omega) (Q_canonical b a r ha (by omega)),word_Q_reset b a r ha he]

theorem ordinary_Q_overshoot (b a r : Nat) (ha : 1≤a) (hab : a<b) (hh : b<2*a) :
    step b (val b (Q b a r))=val b (qOvershoot b a r) := by
  rw [ordinary_step b _ (by omega) (Q_canonical b a r ha hab),word_Q_overshoot b a r ha hab hh]

end PaperRegularFamily
