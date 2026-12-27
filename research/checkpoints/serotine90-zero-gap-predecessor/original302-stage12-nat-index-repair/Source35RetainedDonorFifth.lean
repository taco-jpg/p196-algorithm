import P196Research82.Source35OriginalRowIdentification

/-!
SOURCE_ONLY_UNCOMPILED. Index4 transport on the supplied original38 donor.
No history selector is called. The original x13 fifth coefficient and bit
bound are explicit supplied inputs, already retained in original88.
The w=1 condition remains an inner selection. Four private declarations
are literal copies from retained source b2801ba4.
-/
namespace P196Research82.Source35RetainedDonorFifth
open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open P196Research82.Source35OriginalRowIdentification
set_option autoImplicit false
set_option Elab.async false

private theorem folded_step
    (a : Nat → Nat) (K j lo hi T : Nat) (ha : Admissible K a)
    (hc : carry a K=0) (hj : j<K)
    (hlo : carry a j=lo) (hhi : carry a (K-j)=hi)
    (ht : nextColumns a K j=T) :
    a j≤18 ∧ carry a (j+1)≤1 ∧ carry a (K-(j+1))≤1 ∧
    carry a (j+1)=(a j+lo)/10 ∧
    hi=(a j+carry a (K-(j+1)))/10 ∧
    T+10*(carry a (j+1)+hi)=2*a j+lo+carry a (K-(j+1)) := by
  have hs := ha.2.2.2.1
  have hb := carry_bounded a K ha.2.2.1
  have hlow : carry a (j+1)=(a j+lo)/10 := by
    change (a j+carry a j)/10=(a j+lo)/10
    rw [hlo]
  have hback := (folded_carry_transition a K j hj hs).2
  have hback' : hi=(a j+carry a (K-(j+1)))/10 := by
    simpa only [hhi,show K-1-j=K-(j+1) by omega] using hback
  have he := next_column_no_overflow a K j hj hs hc
  have he' : T+10*(carry a (j+1)+hi)=2*a j+lo+carry a (K-(j+1)) := by
    simpa only [ht,hlo,hhi,show K-1-j=K-(j+1) by omega] using he
  exact ⟨ha.2.2.1 j hj,hb (j+1) (by omega),
    hb (K-(j+1)) (Nat.sub_le K (j+1)),hlow,hback',he'⟩

private structure Growth (T e l h x l' h' : Nat) : Prop where
  prior_bound : e≤18
  source_bound : x≤18
  low_bound : l≤1
  high_bound : h≤1
  next_low_bound : l'≤1
  next_high_bound : h'≤1
  low : l'=(x+l)/10
  high : h=(x+h')/10
  label : T+10*(l'+(e+h)/10)=x+e+l+h

private theorem growth_at
    (a : Nat → Nat) (K j : Nat) (ha : Admissible K a)
    (hc : carry a K=1) (hj0 : 0<j) (hj : j<K) :
    Growth (nextColumns a K j) (a (j-1))
      (carry a j) (carry a (K-j)) (a j)
      (carry a (j+1)) (carry a (K-(j+1))) := by
  have hs := ha.2.2.2.1
  have hb := carry_bounded a K ha.2.2.1
  have low : carry a (j+1)=(a j+carry a j)/10 := rfl
  have back := (folded_carry_transition a K j hj hs).2
  have back' : carry a (K-j)=(a j+carry a (K-(j+1)))/10 := by
    simpa only [show K-1-j=K-(j+1) by omega] using back
  have prior := (folded_carry_transition a K (j-1) (by omega) hs).2
  have prior' : carry a (K-j+1)=(a (j-1)+carry a (K-j))/10 := by
    simpa only [show K-(j-1)=K-j+1 by omega,
      show K-1-(j-1)=K-j by omega] using prior
  have label := next_column_overflow_interior a K j hj0 hj hs hc
  rw [prior'] at label
  exact {
    prior_bound := ha.2.2.1 (j-1) (by omega)
    source_bound := ha.2.2.1 j hj
    low_bound := hb j (by omega)
    high_bound := hb (K-j) (Nat.sub_le K j)
    next_low_bound := hb (j+1) (by omega)
    next_high_bound := hb (K-(j+1)) (Nat.sub_le K (j+1))
    low := low
    high := back'
    label := label
  }

private theorem decimal_quotient_bounds
    (x q : Nat) (hq : q=x/10) : 10*q≤x ∧ x<10*(q+1) := by
  have hrem := Nat.mod_lt x (by decide : 0<10)
  have hsum := Nat.mod_add_div x 10
  rw [←hq] at hsum
  clear hq
  omega

theorem same_retained_donor_fifth
    (T L e : Nat) (q z dy dx a : Nat → Nat) (u v w H : Nat)
    (hL : 6 ≤ L)
    (hRows : DonorNongrowingRows T L q z dy dx a u v w H)
    (he : e ≤ 1) (hq4 : columnSum q L 4 = 2+9*e)
    (hwOne : w = 1) :
    DonorNongrowingRows T L q z dy dx a u v w H ∧
    columnSum z L 4 = 1+4*e ∧
    carry (columnSum z L) 5 = 0 ∧
    carry (columnSum z L) (L-5) = e ∧
    columnSum dy L 4 = 2*e ∧
    carry (columnSum dy L) 5 = 0 ∧
    carry (columnSum dy L) (L-5) = 0 ∧
    columnSum dx L 4 = e ∧
    carry (columnSum dx L) 5 = 0 ∧
    carry (columnSum dx L) (L-5) = 0 ∧
    columnSum a (L-1) 4 = 9+e ∧
    carry (columnSum a (L-1)) 5 = 1 ∧
    (e = 0 → carry (columnSum a (L-1)) ((L-1)-5) = 1) := by
  have hCopy := hRows
  obtain ⟨hz, hzNG, _hzWidth, _hzHead, hzLow, hzHigh, _hzDigits, hzColumns,
    hdy, hdyNG, _hdyWidth, _hdyHead, hdyLow, hdyHigh, _hdyDigits, hdyColumns,
    hdx, hdxNG, _hdxWidth, _hdxHead, hdxLow, hdxHigh, _hdxDigits, hdxColumns,
    ha, haG, _haWidth, haHead, haLow, haHigh, _haDigits, haColumns,
    _hu, _hv, _hw, _hH, _hwv, hwH⟩ := hCopy
  have hHOne : H = 1 := hwH hwOne
  have hzAdm := NormalizationBridge.canonical_admissible _ _ _ hz
  have hdyAdm := NormalizationBridge.canonical_admissible _ _ _ hdy
  have hdxAdm := NormalizationBridge.canonical_admissible _ _ _ hdx
  have haAdm := NormalizationBridge.canonical_admissible _ _ _ ha
  have hzLowList : [carry (columnSum z L) 0, carry (columnSum z L) 1, carry (columnSum z L) 2, carry (columnSum z L) 3, carry (columnSum z L) 4] = [0,0,0,0,0] := hzLow
  have hzLow4 : carry (columnSum z L) 4 = 0 :=
    (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj hzLowList).2).2).2).2).1
  have hzHighList : [carry (columnSum z L) (L-0), carry (columnSum z L) (L-1), carry (columnSum z L) (L-2), carry (columnSum z L) (L-3), carry (columnSum z L) (L-4)] = [0,0,0,0,0] := hzHigh
  have hzHigh4 : carry (columnSum z L) (L-4) = 0 :=
    (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj hzHighList).2).2).2).2).1
  have hdyLowList : [carry (columnSum dy L) 0, carry (columnSum dy L) 1, carry (columnSum dy L) 2, carry (columnSum dy L) 3, carry (columnSum dy L) 4] = [0,0,1,0,1] := hdyLow
  have hdyLow4 : carry (columnSum dy L) 4 = 1 :=
    (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj hdyLowList).2).2).2).2).1
  have hdyHighList : [carry (columnSum dy L) (L-0), carry (columnSum dy L) (L-1), carry (columnSum dy L) (L-2), carry (columnSum dy L) (L-3), carry (columnSum dy L) (L-4)] = [0,1,0,1,0] := hdyHigh
  have hdyHigh4 : carry (columnSum dy L) (L-4) = 0 :=
    (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj hdyHighList).2).2).2).2).1
  have hdxLowList : [carry (columnSum dx L) 0, carry (columnSum dx L) 1, carry (columnSum dx L) 2, carry (columnSum dx L) 3, carry (columnSum dx L) 4] = [0,0,0,1,0] := hdxLow
  have hdxLow4 : carry (columnSum dx L) 4 = 0 :=
    (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj hdxLowList).2).2).2).2).1
  have hdxHighList : [carry (columnSum dx L) (L-0), carry (columnSum dx L) (L-1), carry (columnSum dx L) (L-2), carry (columnSum dx L) (L-3), carry (columnSum dx L) (L-4)] = [0,0,1,0,0] := hdxHigh
  have hdxHigh4 : carry (columnSum dx L) (L-4) = 0 :=
    (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj hdxHighList).2).2).2).2).1
  have haLowList : [carry (columnSum a (L-1)) 0, carry (columnSum a (L-1)) 1, carry (columnSum a (L-1)) 2, carry (columnSum a (L-1)) 3, carry (columnSum a (L-1)) 4] = [0,1,u,v,w] := haLow
  have haLow4 : carry (columnSum a (L-1)) 4 = w :=
    (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj haLowList).2).2).2).2).1
  have haHighList : [carry (columnSum a (L-1)) ((L-1)-0), carry (columnSum a (L-1)) ((L-1)-1), carry (columnSum a (L-1)) ((L-1)-2), carry (columnSum a (L-1)) ((L-1)-3), carry (columnSum a (L-1)) ((L-1)-4)] = [1,u,v,w,H] := haHigh
  have haHigh4 : carry (columnSum a (L-1)) ((L-1)-4) = H :=
    (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj haHighList).2).2).2).2).1
  have haLowOne : carry (columnSum a (L-1)) 4 = 1 := haLow4.trans hwOne
  have haHighOne : carry (columnSum a (L-1)) ((L-1)-4) = 1 := haHigh4.trans hHOne
  have haHeadList : [columnSum a (L-1) 0, columnSum a (L-1) 1,
      columnSum a (L-1) 2, columnSum a (L-1) 3] = [10,4+9*u,6+9*v,9*w] := haHead
  have haThreeRaw : columnSum a (L-1) 3 = 9*w :=
    (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj haHeadList).2).2).2).1
  have haThree : columnSum a (L-1) 3 = 9 := by omega
  have hzTarget : nextColumns (columnSum z L) L 4 = 2+9*e :=
    (hzColumns 4 (by omega)).trans hq4
  have hzOut : columnSum z L 4 = 1+4*e ∧
      carry (columnSum z L) 5 = 0 ∧ carry (columnSum z L) (L-5) = e := by
    obtain ⟨hx,hl,hh,el,eh,ee⟩ :=
      folded_step (columnSum z L) L 4 0 0 (2+9*e) hzAdm hzNG
        (by omega) hzLow4 hzHigh4 hzTarget
    simp only [Nat.reduceAdd] at hl hh el eh ee
    have hLowRange := decimal_quotient_bounds _ _ el
    have hHighRange := decimal_quotient_bounds _ _ eh
    clear el eh
    have hCases : e=0 ∨ e=1 := by omega
    rcases hCases with heZero | heOne <;> omega
  have hdyTarget : nextColumns (columnSum dy L) L 4 = 1+4*e :=
    (hdyColumns 4 (by omega)).trans hzOut.1
  have hdyOut : columnSum dy L 4 = 2*e ∧
      carry (columnSum dy L) 5 = 0 ∧ carry (columnSum dy L) (L-5) = 0 := by
    obtain ⟨hx,hl,hh,el,eh,ee⟩ :=
      folded_step (columnSum dy L) L 4 1 0 (1+4*e) hdyAdm hdyNG
        (by omega) hdyLow4 hdyHigh4 hdyTarget
    simp only [Nat.reduceAdd] at hl hh el eh ee
    have hLowRange := decimal_quotient_bounds _ _ el
    have hHighRange := decimal_quotient_bounds _ _ eh
    clear el eh
    have hCases : e=0 ∨ e=1 := by omega
    rcases hCases with heZero | heOne <;> omega
  have hdxTarget : nextColumns (columnSum dx L) L 4 = 2*e :=
    (hdxColumns 4 (by omega)).trans hdyOut.1
  have hdxOut : columnSum dx L 4 = e ∧
      carry (columnSum dx L) 5 = 0 ∧ carry (columnSum dx L) (L-5) = 0 := by
    obtain ⟨hx,hl,hh,el,eh,ee⟩ :=
      folded_step (columnSum dx L) L 4 0 0 (2*e) hdxAdm hdxNG
        (by omega) hdxLow4 hdxHigh4 hdxTarget
    simp only [Nat.reduceAdd] at hl hh el eh ee
    have hLowRange := decimal_quotient_bounds _ _ el
    have hHighRange := decimal_quotient_bounds _ _ eh
    clear el eh
    have hCases : e=0 ∨ e=1 := by omega
    rcases hCases with heZero | heOne <;> omega
  have haTarget : nextColumns (columnSum a (L-1)) (L-1) 4 = e :=
    (haColumns 4 (by omega)).trans hdxOut.1
  have ga := growth_at (columnSum a (L-1)) (L-1) 4 haAdm haG
    (by decide) (by omega)
  simp only [Nat.reduceSub,Nat.reduceAdd,haTarget,haThree,haLowOne,haHighOne] at ga
  have haLabel := ga.label
  change e+10*(carry (columnSum a (L-1)) 5+1) =
    columnSum a (L-1) 4+9+1+1 at haLabel
  have haLowRange := decimal_quotient_bounds _ _ ga.low
  have haHighRange := decimal_quotient_bounds _ _ ga.high
  have haLowBound := ga.next_low_bound
  have haHighBound := ga.next_high_bound
  have haSourceBound := ga.source_bound
  have haOut : columnSum a (L-1) 4 = 9+e ∧
      carry (columnSum a (L-1)) 5 = 1 ∧
      (e=0 → carry (columnSum a (L-1)) ((L-1)-5) = 1) := by
    refine ⟨?_,?_,?_⟩
    · omega
    · omega
    · intro heZero
      omega
  exact ⟨hRows,hzOut.1,hzOut.2.1,hzOut.2.2,
    hdyOut.1,hdyOut.2.1,hdyOut.2.2,hdxOut.1,hdxOut.2.1,hdxOut.2.2,
    haOut.1,haOut.2.1,haOut.2.2⟩

#print axioms same_retained_donor_fifth

end P196Research82.Source35RetainedDonorFifth
