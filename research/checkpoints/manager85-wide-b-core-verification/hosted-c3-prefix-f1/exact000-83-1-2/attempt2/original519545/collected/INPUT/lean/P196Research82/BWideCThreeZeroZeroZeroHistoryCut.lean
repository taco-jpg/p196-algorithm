import P196.Direct196Overflow.ZeroGapASecondActual

/-!
Source-only contradiction for the already supplied case000 ancestry package.
The proof uses its existing low and reflected cuts at coefficient index4.
No history or predecessor selector is called.
-/
namespace P196Research82.BWideCThreeZeroZeroZeroHistoryCut
open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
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

private theorem growth_affine_equation
    (c b T h x l h' : Nat) (hc1 : 1≤c) (hc8 : c≤8) (hb : b≤1)
    (hg : Growth T (c+9*b) b h x l h') :
    T+10*l=x+c+h := by
  have hh := hg.high_bound
  have hprior : (c+9*b+h)/10=b := by
    have bCases : b=0 ∨ b=1 := by omega
    rcases bCases with rfl | rfl
    · simp only [Nat.mul_zero,Nat.add_zero]
      omega
    · simp only [Nat.mul_one]
      omega
  have heq := hg.label
  rw [hprior] at heq
  omega

private theorem growth_affine_lower_bound
    (c b T h x l h' : Nat) (hc1 : 1≤c) (hc8 : c≤8) (hb : b≤1)
    (hg : Growth T (c+9*b) b h x l h') : c≤T+1 := by
  have he := growth_affine_equation c b T h x l h' hc1 hc8 hb hg
  have hlow := decimal_quotient_bounds _ _ hg.low
  omega

private theorem nongrowing_zero_zero_small
    (T x l h : Nat) (hT : T≤9)
    (hlo : l=x/10) (hhi : 0=(x+h)/10)
    (hlabel : T+10*l=2*x+h) : x≤4 := by
  have lowRange := decimal_quotient_bounds _ _ hlo
  have highRange := decimal_quotient_bounds _ _ hhi
  omega

private theorem nongrowing_one_zero_small
    (T x l h : Nat) (hT : T≤4)
    (hlo : l=(x+1)/10) (hhi : 0=(x+h)/10)
    (hlabel : T+10*l=2*x+1+h) : x≤1 := by
  have lowRange := decimal_quotient_bounds _ _ hlo
  have highRange := decimal_quotient_bounds _ _ hhi
  omega

theorem supplied_zero_zero_zero_history_false
    (s W : Nat) (v p q r a z : Nat → Nat) (b c d H : Nat)
    (hW : 6≤W)
    (hRows :
      Canonical (orbit 196 (s-1)) p W ∧
      carry (columnSum p W) W=0 ∧
      nextWidth (columnSum p W) W=W ∧
      wordPrefix (columnSum p W) 4=[5,2,3,10] ∧
      wordPrefix (carry (columnSum p W)) 5=[0,0,0,0,1] ∧
      wordPrefix (fun i => carry (columnSum p W) (W-i)) 5=[0,0,0,1,0] ∧
      (∀ i, i<W → output (columnSum p W) i=v i) ∧
      (∀ i, i<W → nextColumns (columnSum p W) W i=columnSum v W i) ∧
      Canonical (orbit 196 (s-2)) q W ∧
      carry (columnSum q W) W=0 ∧
      nextWidth (columnSum q W) W=W ∧
      wordPrefix (columnSum q W) 4=[2,11,1,5] ∧
      wordPrefix (carry (columnSum q W)) 5=[0,0,1,0,0] ∧
      wordPrefix (fun i => carry (columnSum q W) (W-i)) 5=[0,1,0,0,0] ∧
      (∀ i, i<W → output (columnSum q W) i=p i) ∧
      (∀ i, i<W → nextColumns (columnSum q W) W i=columnSum p W i) ∧
      Canonical (orbit 196 (s-3)) r W ∧
      carry (columnSum r W) W=0 ∧
      nextWidth (columnSum r W) W=W ∧
      wordPrefix (columnSum r W) 4=[1,5,10,12] ∧
      wordPrefix (carry (columnSum r W)) 5=[0,0,0,1,1] ∧
      wordPrefix (fun i => carry (columnSum r W) (W-i)) 5=[0,0,1,1,0] ∧
      (∀ i, i<W → output (columnSum r W) i=q i) ∧
      (∀ i, i<W → nextColumns (columnSum r W) W i=columnSum q W i) ∧
      Canonical (orbit 196 (s-4)) a (W-1) ∧
      carry (columnSum a (W-1)) (W-1)=1 ∧
      nextWidth (columnSum a (W-1)) (W-1)=W ∧
      wordPrefix (columnSum a (W-1)) 4=[10,4+9*b,6+9*c,6+9*d] ∧
      wordPrefix (carry (columnSum a (W-1))) 5=[0,1,b,c,d] ∧
      wordPrefix (fun i => carry (columnSum a (W-1)) ((W-1)-i)) 5=[1,b,c,d,H] ∧
      (∀ i, i<W → extended (columnSum a (W-1)) (W-1) i=r i) ∧
      (∀ i, i<W → nextColumns (columnSum a (W-1)) (W-1) i=columnSum r W i) ∧
      b≤1 ∧
      c≤1 ∧
      d≤1 ∧
      H≤1 ∧
      ((Canonical (orbit 196 (s-5)) z (W-1) ∧
        carry (columnSum z (W-1)) (W-1)=0 ∧
        nextWidth (columnSum z (W-1)) (W-1)=(W-1) ∧
        wordPrefix (columnSum z (W-1)) 4=[5,2+4*b,3+10*b+4*c,3-b+10*c+4*d+b*d] ∧
        wordPrefix (carry (columnSum z (W-1))) 5=[0,0,0,b,c] ∧
        wordPrefix (fun i => carry (columnSum z (W-1)) ((W-1)-i)) 5=[0,0,b,c,b+d-2*b*d] ∧
        (∀ i, i<(W-1) → output (columnSum z (W-1)) i=a i) ∧
        (∀ i, i<(W-1) → nextColumns (columnSum z (W-1)) (W-1) i=columnSum a (W-1) i)) ∨
       (b=0 ∧ c=0 ∧ d=0 ∧ ∃ e f J : Nat,
        e≤1 ∧
        f≤1 ∧
        J≤1 ∧
        Canonical (orbit 196 (s-5)) z (W-2) ∧
        carry (columnSum z (W-2)) (W-2)=1 ∧
        nextWidth (columnSum z (W-2)) (W-2)=(W-1) ∧
        wordPrefix (columnSum z (W-2)) 4=[9,14,1+9*e,5+9*f] ∧
        wordPrefix (carry (columnSum z (W-2))) 5=[0,0,1,e,f] ∧
        wordPrefix (fun i => carry (columnSum z (W-2)) ((W-2)-i)) 5=[1,1,e,f,J] ∧
        (∀ i, i<(W-1) → extended (columnSum z (W-2)) (W-2) i=a i) ∧
        (∀ i, i<(W-1) → nextColumns (columnSum z (W-2)) (W-2) i=columnSum a (W-1) i) ∧
        (e=1 ∨ f=1)))) : False := by
  rcases hRows with ⟨hpCanon,hcP,hwP,prefixP,lowP,highP,digitsP,colsP,hqCanon,hcQ,hwQ,prefixQ,lowQ,highQ,digitsQ,colsQ,hrCanon,hcR,hwR,prefixR,lowR,highR,digitsR,colsR,haCanon,hcA,hwA,prefixA,lowA,highA,digitsA,colsA,hb,hc,hd,hH,hZCases⟩
  have admP : Admissible W (columnSum p W) :=
    NormalizationBridge.canonical_admissible _ _ _ hpCanon
  have admQ : Admissible W (columnSum q W) :=
    NormalizationBridge.canonical_admissible _ _ _ hqCanon
  have admR : Admissible W (columnSum r W) :=
    NormalizationBridge.canonical_admissible _ _ _ hrCanon
  have admA : Admissible (W-1) (columnSum a (W-1)) :=
    NormalizationBridge.canonical_admissible _ _ _ haCanon
  have pLow4 : (carry (columnSum p W)) 4=1 := by
    simpa using Direct196Overflow.ZeroGapBWhole.prefix_value
      (carry (columnSum p W)) 5 [0,0,0,0,1] lowP 4 (by decide)
  have pHigh4 : (fun i => carry (columnSum p W) (W-i)) 4=0 := by
    simpa using Direct196Overflow.ZeroGapBWhole.prefix_value
      (fun i => carry (columnSum p W) (W-i)) 5 [0,0,0,1,0] highP 4 (by decide)
  have qLow4 : (carry (columnSum q W)) 4=0 := by
    simpa using Direct196Overflow.ZeroGapBWhole.prefix_value
      (carry (columnSum q W)) 5 [0,0,1,0,0] lowQ 4 (by decide)
  have qHigh4 : (fun i => carry (columnSum q W) (W-i)) 4=0 := by
    simpa using Direct196Overflow.ZeroGapBWhole.prefix_value
      (fun i => carry (columnSum q W) (W-i)) 5 [0,1,0,0,0] highQ 4 (by decide)
  have rLow4 : (carry (columnSum r W)) 4=1 := by
    simpa using Direct196Overflow.ZeroGapBWhole.prefix_value
      (carry (columnSum r W)) 5 [0,0,0,1,1] lowR 4 (by decide)
  have rHigh4 : (fun i => carry (columnSum r W) (W-i)) 4=0 := by
    simpa using Direct196Overflow.ZeroGapBWhole.prefix_value
      (fun i => carry (columnSum r W) (W-i)) 5 [0,0,1,1,0] highR 4 (by decide)
  have aThree : (columnSum a (W-1)) 3=6+9*d := by
    simpa using Direct196Overflow.ZeroGapBWhole.prefix_value
      (columnSum a (W-1)) 4 [10,4+9*b,6+9*c,6+9*d] prefixA 3 (by decide)
  have aLow4 : (carry (columnSum a (W-1))) 4=d := by
    simpa using Direct196Overflow.ZeroGapBWhole.prefix_value
      (carry (columnSum a (W-1))) 5 [0,1,b,c,d] lowA 4 (by decide)
  have aHigh4 : (fun i => carry (columnSum a (W-1)) ((W-1)-i)) 4=H := by
    simpa using Direct196Overflow.ZeroGapBWhole.prefix_value
      (fun i => carry (columnSum a (W-1)) ((W-1)-i)) 5 [1,b,c,d,H] highA 4 (by decide)
  have cellP := folded_step (columnSum p W) W 4 1 0 (columnSum v W 4)
    admP hcP (by omega) pLow4 pHigh4 (colsP 4 (by omega))
  simp only [Nat.reduceAdd,Nat.reduceSub,Nat.add_zero,Nat.zero_add] at cellP
  obtain ⟨pBound,pLowBound,pHighBound,pLow,pHigh,pLabel⟩ := cellP
  have pRange := decimal_quotient_bounds _ _ pHigh
  have pFour : columnSum p W 4≤9 := by omega
  have cellQ := folded_step (columnSum q W) W 4 0 0 (columnSum p W 4)
    admQ hcQ (by omega) qLow4 qHigh4 (colsQ 4 (by omega))
  simp only [Nat.reduceAdd,Nat.reduceSub,Nat.add_zero,Nat.zero_add] at cellQ
  obtain ⟨qBound,qLowBound,qHighBound,qLow,qHigh,qLabel⟩ := cellQ
  have qFour : columnSum q W 4≤4 :=
    nongrowing_zero_zero_small (columnSum p W 4) (columnSum q W 4)
      (carry (columnSum q W) 5) (carry (columnSum q W) (W-5))
      pFour qLow qHigh qLabel
  have cellR := folded_step (columnSum r W) W 4 1 0 (columnSum q W 4)
    admR hcR (by omega) rLow4 rHigh4 (colsR 4 (by omega))
  simp only [Nat.reduceAdd,Nat.reduceSub,Nat.add_zero,Nat.zero_add] at cellR
  obtain ⟨rBound,rLowBound,rHighBound,rLow,rHigh,rLabel⟩ := cellR
  have rFour : columnSum r W 4≤1 :=
    nongrowing_one_zero_small (columnSum q W 4) (columnSum r W 4)
      (carry (columnSum r W) 5) (carry (columnSum r W) (W-5))
      qFour rLow rHigh rLabel
  have nextA4 : nextColumns (columnSum a (W-1)) (W-1) 4=columnSum r W 4 :=
    colsA 4 (by omega)
  have cellA := growth_at (columnSum a (W-1)) (W-1) 4
    admA hcA (by decide) (by omega)
  simp only [Nat.reduceAdd,Nat.reduceSub,nextA4,aThree,aLow4,aHigh4] at cellA
  have rLarge := growth_affine_lower_bound
    6 d (columnSum r W 4) H (columnSum a (W-1) 4)
    (carry (columnSum a (W-1)) 5)
    (carry (columnSum a (W-1)) ((W-1)-5))
    (by decide) (by decide) hd cellA
  omega

theorem late_supplied_zero_zero_zero_history_false
    (t W : Nat) (v p q r a z : Nat → Nat) (b c d H : Nat)
    (ht : 110≤t)
    (hRows :
      Canonical (orbit 196 (t-18)) p W ∧
      carry (columnSum p W) W=0 ∧
      nextWidth (columnSum p W) W=W ∧
      wordPrefix (columnSum p W) 4=[5,2,3,10] ∧
      wordPrefix (carry (columnSum p W)) 5=[0,0,0,0,1] ∧
      wordPrefix (fun i => carry (columnSum p W) (W-i)) 5=[0,0,0,1,0] ∧
      (∀ i, i<W → output (columnSum p W) i=v i) ∧
      (∀ i, i<W → nextColumns (columnSum p W) W i=columnSum v W i) ∧
      Canonical (orbit 196 (t-19)) q W ∧
      carry (columnSum q W) W=0 ∧
      nextWidth (columnSum q W) W=W ∧
      wordPrefix (columnSum q W) 4=[2,11,1,5] ∧
      wordPrefix (carry (columnSum q W)) 5=[0,0,1,0,0] ∧
      wordPrefix (fun i => carry (columnSum q W) (W-i)) 5=[0,1,0,0,0] ∧
      (∀ i, i<W → output (columnSum q W) i=p i) ∧
      (∀ i, i<W → nextColumns (columnSum q W) W i=columnSum p W i) ∧
      Canonical (orbit 196 (t-20)) r W ∧
      carry (columnSum r W) W=0 ∧
      nextWidth (columnSum r W) W=W ∧
      wordPrefix (columnSum r W) 4=[1,5,10,12] ∧
      wordPrefix (carry (columnSum r W)) 5=[0,0,0,1,1] ∧
      wordPrefix (fun i => carry (columnSum r W) (W-i)) 5=[0,0,1,1,0] ∧
      (∀ i, i<W → output (columnSum r W) i=q i) ∧
      (∀ i, i<W → nextColumns (columnSum r W) W i=columnSum q W i) ∧
      Canonical (orbit 196 (t-21)) a (W-1) ∧
      carry (columnSum a (W-1)) (W-1)=1 ∧
      nextWidth (columnSum a (W-1)) (W-1)=W ∧
      wordPrefix (columnSum a (W-1)) 4=[10,4+9*b,6+9*c,6+9*d] ∧
      wordPrefix (carry (columnSum a (W-1))) 5=[0,1,b,c,d] ∧
      wordPrefix (fun i => carry (columnSum a (W-1)) ((W-1)-i)) 5=[1,b,c,d,H] ∧
      (∀ i, i<W → extended (columnSum a (W-1)) (W-1) i=r i) ∧
      (∀ i, i<W → nextColumns (columnSum a (W-1)) (W-1) i=columnSum r W i) ∧
      b≤1 ∧
      c≤1 ∧
      d≤1 ∧
      H≤1 ∧
      ((Canonical (orbit 196 (t-22)) z (W-1) ∧
        carry (columnSum z (W-1)) (W-1)=0 ∧
        nextWidth (columnSum z (W-1)) (W-1)=(W-1) ∧
        wordPrefix (columnSum z (W-1)) 4=[5,2+4*b,3+10*b+4*c,3-b+10*c+4*d+b*d] ∧
        wordPrefix (carry (columnSum z (W-1))) 5=[0,0,0,b,c] ∧
        wordPrefix (fun i => carry (columnSum z (W-1)) ((W-1)-i)) 5=[0,0,b,c,b+d-2*b*d] ∧
        (∀ i, i<(W-1) → output (columnSum z (W-1)) i=a i) ∧
        (∀ i, i<(W-1) → nextColumns (columnSum z (W-1)) (W-1) i=columnSum a (W-1) i)) ∨
       (b=0 ∧ c=0 ∧ d=0 ∧ ∃ e f J : Nat,
        e≤1 ∧
        f≤1 ∧
        J≤1 ∧
        Canonical (orbit 196 (t-22)) z (W-2) ∧
        carry (columnSum z (W-2)) (W-2)=1 ∧
        nextWidth (columnSum z (W-2)) (W-2)=(W-1) ∧
        wordPrefix (columnSum z (W-2)) 4=[9,14,1+9*e,5+9*f] ∧
        wordPrefix (carry (columnSum z (W-2))) 5=[0,0,1,e,f] ∧
        wordPrefix (fun i => carry (columnSum z (W-2)) ((W-2)-i)) 5=[1,1,e,f,J] ∧
        (∀ i, i<(W-1) → extended (columnSum z (W-2)) (W-2) i=a i) ∧
        (∀ i, i<(W-1) → nextColumns (columnSum z (W-2)) (W-2) i=columnSum a (W-1) i) ∧
        (e=1 ∨ f=1)))) : False := by
  have hpAt : Canonical (orbit 196 (t-18)) p W := hRows.1
  obtain ⟨dBound,Wbound,hdBound,hLower,_⟩ :=
    DecimalWidthGrowth.numeric196_width_bounds (t-18)
  obtain ⟨hWidth,_⟩ := SevenColumnKernel.PalindromeBridge.canonical_unique hdBound hpAt
  have hW26 : 26≤W := by omega
  exact supplied_zero_zero_zero_history_false
    (t-17) W v p q r a z b c d H (by omega)
    (by
      simpa only [show (t-17)-1=t-18 by omega,
        show (t-17)-2=t-19 by omega,show (t-17)-3=t-20 by omega,
        show (t-17)-4=t-21 by omega,show (t-17)-5=t-22 by omega] using hRows)

#print axioms supplied_zero_zero_zero_history_false
#print axioms late_supplied_zero_zero_zero_history_false

end P196Research82.BWideCThreeZeroZeroZeroHistoryCut
