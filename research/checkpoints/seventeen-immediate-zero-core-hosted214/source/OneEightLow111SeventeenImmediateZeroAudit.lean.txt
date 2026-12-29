import OneEightLow111SeventeenImmediateZero

namespace P196.Research.OneEightLow111SeventeenImmediateZeroLiteralAudit
open DecimalDigits FoldedDecimal Lychrel196
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000

theorem literal_same_matched_zero_seven_successor_ports
    (P U : Nat → Nat) (W L j : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hLW : L=W+1) (hGrowP : carry P W=1)
    (hPU : ∀ s, s<W+1 → nextColumns P W s=U s)
    (hP0 : P 0=10)
    (hcU : carry U L=0)
    (hcT : carry (nextColumns U L) L=0)
    (hcR : carry (nextColumns (nextColumns U L) L) L=0)
    (hj : j<W) (matched : (P (j) = (0) + 9 * carry P (W - (j)) ∧ carry P ((j) + 1) = carry P (W - (j)))) (uSeven : U j=7)
    (ul : carry U j=1)
    (tl : carry (nextColumns U L) j=1)
    (rl : carry (nextColumns (nextColumns U L) L) j=0) :
    (((j)+1)<W ∧
  carry U ((j)+1)=0 ∧ carry (nextColumns U L) ((j)+1)=1 ∧ carry (nextColumns (nextColumns U L) L) ((j)+1)=1 ∧
  carry U (L-((j)+1))≤1 ∧ carry (nextColumns U L) (L-((j)+1))≤1 ∧ carry (nextColumns (nextColumns U L) L) (L-((j)+1))≤1 ∧
  (nextColumns U L) (j)=15+carry U (L-((j)+1)) ∧
  (nextColumns (nextColumns U L) L) (j)=11+2*carry U (L-((j)+1))+carry (nextColumns U L) (L-((j)+1)) ∧
  (nextColumns (nextColumns (nextColumns U L) L) L) (j)=2+4*carry U (L-((j)+1))+2*carry (nextColumns U L) (L-((j)+1))+carry (nextColumns (nextColumns U L) L) (L-((j)+1)) ∧
  2≤(nextColumns (nextColumns (nextColumns U L) L) L) (j) ∧ (nextColumns (nextColumns (nextColumns U L) L) L) (j)≤8 ∧ U ((j)+1)≤10 ∧
  ((∃ zeroNextBase, zeroNextBase≤9 ∧ (P ((j)+1) = (zeroNextBase) + 9 * carry P (W - ((j)+1)) ∧ carry P (((j)+1) + 1) = carry P (W - ((j)+1))) ∧ U ((j)+1)=zeroNextBase) ∨
   ((P ((j)+1) = 9 ∧ carry P (((j)+1) + 1) = 0 ∧ carry P (W - ((j)+1)) = 1) ∧ U ((j)+1)=10)) ∧
  (∃ positiveFinish, (j)≤positiveFinish ∧ positiveFinish+1<W ∧
    (∃ positiveBase, 1≤positiveBase ∧ positiveBase≤9 ∧ (P (positiveFinish+1) = (positiveBase) + 9 * carry P (W - (positiveFinish+1)) ∧ carry P ((positiveFinish+1) + 1) = carry P (W - (positiveFinish+1))) ∧
      (((P (positiveFinish) = 9 ∧ carry P ((positiveFinish) + 1) = 1 ∧ carry P (W - (positiveFinish)) = 0) ∧ positiveBase≤8 ∧ U (positiveFinish+1)=positiveBase+10) ∨
       ((P (positiveFinish) = (0) + 9 * carry P (W - (positiveFinish)) ∧ carry P ((positiveFinish) + 1) = carry P (W - (positiveFinish))) ∧ U (positiveFinish+1)=positiveBase) ∨
       ((P (positiveFinish) = 9 ∧ carry P ((positiveFinish) + 1) = 0 ∧ carry P (W - (positiveFinish)) = 1) ∧ U (positiveFinish+1)+1=positiveBase))) ∧
    (∀ transientIndex, (j)≤transientIndex → transientIndex≤positiveFinish → ((P (transientIndex) = 9 ∧ carry P ((transientIndex) + 1) = 1 ∧ carry P (W - (transientIndex)) = 0) ∨ (P (transientIndex) = (0) + 9 * carry P (W - (transientIndex)) ∧ carry P ((transientIndex) + 1) = carry P (W - (transientIndex))) ∨ (P (transientIndex) = 9 ∧ carry P ((transientIndex) + 1) = 0 ∧ carry P (W - (transientIndex)) = 1))) ∧
    (∀ edgeIndex, (j)≤edgeIndex → edgeIndex<positiveFinish → (((P (edgeIndex) = 9 ∧ carry P ((edgeIndex) + 1) = 1 ∧ carry P (W - (edgeIndex)) = 0) ∧ (P ((edgeIndex)+1) = 9 ∧ carry P (((edgeIndex)+1) + 1) = 1 ∧ carry P (W - ((edgeIndex)+1)) = 0) ∧ U ((edgeIndex)+1)=9) ∨
      ((P (edgeIndex) = 9 ∧ carry P ((edgeIndex) + 1) = 1 ∧ carry P (W - (edgeIndex)) = 0) ∧ (P ((edgeIndex)+1) = (0) + 9 * carry P (W - ((edgeIndex)+1)) ∧ carry P (((edgeIndex)+1) + 1) = carry P (W - ((edgeIndex)+1))) ∧ U ((edgeIndex)+1)=10) ∨
      ((P (edgeIndex) = (0) + 9 * carry P (W - (edgeIndex)) ∧ carry P ((edgeIndex) + 1) = carry P (W - (edgeIndex))) ∧ (P ((edgeIndex)+1) = (0) + 9 * carry P (W - ((edgeIndex)+1)) ∧ carry P (((edgeIndex)+1) + 1) = carry P (W - ((edgeIndex)+1))) ∧ U ((edgeIndex)+1)=0) ∨
      ((P (edgeIndex) = (0) + 9 * carry P (W - (edgeIndex)) ∧ carry P ((edgeIndex) + 1) = carry P (W - (edgeIndex))) ∧ (P ((edgeIndex)+1) = 9 ∧ carry P (((edgeIndex)+1) + 1) = 0 ∧ carry P (W - ((edgeIndex)+1)) = 1) ∧ U ((edgeIndex)+1)=10) ∨
      ((P (edgeIndex) = 9 ∧ carry P ((edgeIndex) + 1) = 0 ∧ carry P (W - (edgeIndex)) = 1) ∧ (P ((edgeIndex)+1) = 9 ∧ carry P (((edgeIndex)+1) + 1) = 0 ∧ carry P (W - ((edgeIndex)+1)) = 1) ∧ U ((edgeIndex)+1)=9))))) := by
  exact P196.Research.OneEightLow111SeventeenImmediateZero.same_matched_zero_seven_successor_ports
    P U W L j hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR hj matched uSeven ul tl rl

theorem literal_same_seventeen_immediate_zero_ports
    (P U : Nat → Nat) (W L k : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hLW : L=W+1) (hGrowP : carry P W=1)
    (hPU : ∀ s, s<W+1 → nextColumns P W s=U s)
    (hP0 : P 0=10)
    (hcU : carry U L=0)
    (hcT : carry (nextColumns U L) L=0)
    (hcR : carry (nextColumns (nextColumns U L) L) L=0)
    (hk : k<W) (entry : ((P k = 7 + 9 * carry P (W - k) ∧
      carry P (k + 1) = carry P (W - k)) ∧ U k=17 ∧
  carry U k=0 ∧ carry (nextColumns U L) k=0 ∧
  carry (nextColumns (nextColumns U L) L) k=0 ∧
  carry (nextColumns (nextColumns U L) L) (L-k)=1 ∧
  ¬(carry U (L-(k+1))=1 ∧ carry (nextColumns U L) (L-(k+1))=1 ∧
    carry (nextColumns (nextColumns U L) L) (L-(k+1))=1))) :
    (k+1<W ∧ U (k+1)≤16 ∧
  ((∃ nextBase, nextBase≤9 ∧ (P (k+1) = nextBase + 9 * carry P (W - (k+1)) ∧
      carry P ((k+1) + 1) = carry P (W - (k+1))) ∧
      U (k+1)=7+nextBase) ∨
   (nextColumns U L k=14 ∧
    nextColumns (nextColumns U L) L k=9 ∧
    nextColumns (nextColumns (nextColumns U L) L) L k=9 ∧
    (P (k+1) = 9 ∧ carry P ((k+1) + 1) = 1 ∧ carry P (W - (k+1)) = 0) ∧ U (k+1)=6 ∧
    (∃ laterExit laterBase, (k+1)<laterExit ∧ laterExit<W ∧ laterBase≤8 ∧
      (P laterExit = laterBase + 9 * carry P (W - laterExit) ∧
      carry P (laterExit + 1) = carry P (W - laterExit)) ∧ U laterExit=laterBase+10 ∧
      (∀ s, (k+1)≤s → s<laterExit →
        (P s = 9 ∧ carry P (s + 1) = 1 ∧ carry P (W - s) = 0) ∧ ((k+1)<s → U s=9)))))) ∧
    ((P (k+1) = (0) + 9 * carry P (W - (k+1)) ∧ carry P ((k+1) + 1) = carry P (W - (k+1))) → (U ((k)+1)=7 ∧ (nextColumns U L) (k)=14 ∧ (nextColumns (nextColumns U L) L) (k)=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) (k)=9 ∧
  carry U ((k)+1)=1 ∧ carry (nextColumns U L) ((k)+1)=1 ∧ carry (nextColumns (nextColumns U L) L) ((k)+1)=0 ∧
  carry U (L-((k)+1))=0 ∧ carry (nextColumns U L) (L-((k)+1))=1 ∧ carry (nextColumns (nextColumns U L) L) (L-((k)+1))=1 ∧
  ((((k)+1)+1)<W ∧
  carry U (((k)+1)+1)=0 ∧ carry (nextColumns U L) (((k)+1)+1)=1 ∧ carry (nextColumns (nextColumns U L) L) (((k)+1)+1)=1 ∧
  carry U (L-(((k)+1)+1))≤1 ∧ carry (nextColumns U L) (L-(((k)+1)+1))≤1 ∧ carry (nextColumns (nextColumns U L) L) (L-(((k)+1)+1))≤1 ∧
  (nextColumns U L) ((k)+1)=15+carry U (L-(((k)+1)+1)) ∧
  (nextColumns (nextColumns U L) L) ((k)+1)=11+2*carry U (L-(((k)+1)+1))+carry (nextColumns U L) (L-(((k)+1)+1)) ∧
  (nextColumns (nextColumns (nextColumns U L) L) L) ((k)+1)=2+4*carry U (L-(((k)+1)+1))+2*carry (nextColumns U L) (L-(((k)+1)+1))+carry (nextColumns (nextColumns U L) L) (L-(((k)+1)+1)) ∧
  2≤(nextColumns (nextColumns (nextColumns U L) L) L) ((k)+1) ∧ (nextColumns (nextColumns (nextColumns U L) L) L) ((k)+1)≤8 ∧ U (((k)+1)+1)≤10 ∧
  ((∃ zeroNextBase, zeroNextBase≤9 ∧ (P (((k)+1)+1) = (zeroNextBase) + 9 * carry P (W - (((k)+1)+1)) ∧ carry P ((((k)+1)+1) + 1) = carry P (W - (((k)+1)+1))) ∧ U (((k)+1)+1)=zeroNextBase) ∨
   ((P (((k)+1)+1) = 9 ∧ carry P ((((k)+1)+1) + 1) = 0 ∧ carry P (W - (((k)+1)+1)) = 1) ∧ U (((k)+1)+1)=10)) ∧
  (∃ positiveFinish, ((k)+1)≤positiveFinish ∧ positiveFinish+1<W ∧
    (∃ positiveBase, 1≤positiveBase ∧ positiveBase≤9 ∧ (P (positiveFinish+1) = (positiveBase) + 9 * carry P (W - (positiveFinish+1)) ∧ carry P ((positiveFinish+1) + 1) = carry P (W - (positiveFinish+1))) ∧
      (((P (positiveFinish) = 9 ∧ carry P ((positiveFinish) + 1) = 1 ∧ carry P (W - (positiveFinish)) = 0) ∧ positiveBase≤8 ∧ U (positiveFinish+1)=positiveBase+10) ∨
       ((P (positiveFinish) = (0) + 9 * carry P (W - (positiveFinish)) ∧ carry P ((positiveFinish) + 1) = carry P (W - (positiveFinish))) ∧ U (positiveFinish+1)=positiveBase) ∨
       ((P (positiveFinish) = 9 ∧ carry P ((positiveFinish) + 1) = 0 ∧ carry P (W - (positiveFinish)) = 1) ∧ U (positiveFinish+1)+1=positiveBase))) ∧
    (∀ transientIndex, ((k)+1)≤transientIndex → transientIndex≤positiveFinish → ((P (transientIndex) = 9 ∧ carry P ((transientIndex) + 1) = 1 ∧ carry P (W - (transientIndex)) = 0) ∨ (P (transientIndex) = (0) + 9 * carry P (W - (transientIndex)) ∧ carry P ((transientIndex) + 1) = carry P (W - (transientIndex))) ∨ (P (transientIndex) = 9 ∧ carry P ((transientIndex) + 1) = 0 ∧ carry P (W - (transientIndex)) = 1))) ∧
    (∀ edgeIndex, ((k)+1)≤edgeIndex → edgeIndex<positiveFinish → (((P (edgeIndex) = 9 ∧ carry P ((edgeIndex) + 1) = 1 ∧ carry P (W - (edgeIndex)) = 0) ∧ (P ((edgeIndex)+1) = 9 ∧ carry P (((edgeIndex)+1) + 1) = 1 ∧ carry P (W - ((edgeIndex)+1)) = 0) ∧ U ((edgeIndex)+1)=9) ∨
      ((P (edgeIndex) = 9 ∧ carry P ((edgeIndex) + 1) = 1 ∧ carry P (W - (edgeIndex)) = 0) ∧ (P ((edgeIndex)+1) = (0) + 9 * carry P (W - ((edgeIndex)+1)) ∧ carry P (((edgeIndex)+1) + 1) = carry P (W - ((edgeIndex)+1))) ∧ U ((edgeIndex)+1)=10) ∨
      ((P (edgeIndex) = (0) + 9 * carry P (W - (edgeIndex)) ∧ carry P ((edgeIndex) + 1) = carry P (W - (edgeIndex))) ∧ (P ((edgeIndex)+1) = (0) + 9 * carry P (W - ((edgeIndex)+1)) ∧ carry P (((edgeIndex)+1) + 1) = carry P (W - ((edgeIndex)+1))) ∧ U ((edgeIndex)+1)=0) ∨
      ((P (edgeIndex) = (0) + 9 * carry P (W - (edgeIndex)) ∧ carry P ((edgeIndex) + 1) = carry P (W - (edgeIndex))) ∧ (P ((edgeIndex)+1) = 9 ∧ carry P (((edgeIndex)+1) + 1) = 0 ∧ carry P (W - ((edgeIndex)+1)) = 1) ∧ U ((edgeIndex)+1)=10) ∨
      ((P (edgeIndex) = 9 ∧ carry P ((edgeIndex) + 1) = 0 ∧ carry P (W - (edgeIndex)) = 1) ∧ (P ((edgeIndex)+1) = 9 ∧ carry P (((edgeIndex)+1) + 1) = 0 ∧ carry P (W - ((edgeIndex)+1)) = 1) ∧ U ((edgeIndex)+1)=9))))))) := by
  exact P196.Research.OneEightLow111SeventeenImmediateZero.same_seventeen_immediate_zero_ports
    P U W L k hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR hk entry

#check literal_same_matched_zero_seven_successor_ports
#print axioms literal_same_matched_zero_seven_successor_ports
#check literal_same_seventeen_immediate_zero_ports
#print axioms literal_same_seventeen_immediate_zero_ports
end P196.Research.OneEightLow111SeventeenImmediateZeroLiteralAudit
