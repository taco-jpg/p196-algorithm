import SlowHighGaugeCore
namespace Fusion196.SlowHighGaugeActual
open DecimalDigits FoldedDecimal OverflowCarryNormalization CarryHistory
open Fusion196.SlowHighGaugeCore
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- The actual moving cut delay convention: an unshifted growth uses
the previous high digit, a shifted growth uses this column's low digit. -/
def gaugeDigit (q:Nat→Nat)(L sh i:Nat):Nat:=
  if carry q L=0 then 0 else if sh=0 then extended q L (L-i) else output q i

theorem gaugeDigit_bound {q:Nat→Nat}{L sh i:Nat}(ha:Admissible L q):
    gaugeDigit q L sh i≤9:=by
  unfold gaugeDigit
  split
  · omega
  split
  · unfold extended
    split
    · exact output_bounded _ _
    · have h:=carry_bounded q L ha.2.2.1 L (by omega)
      omega
  · exact output_bounded _ _

/-- Exact original local arithmetic at an ordinary column and its
ordinary right neighbor. A moving frame may shift one cell only on G. -/
theorem physical_cell {q:Nat→Nat}{L sh i:Nat}(ha:Admissible L q)
    (hs:sh≤carry q L)(hi:i+1<L):
    Cell (carry q L) sh (q i) (nextColumns q L (i+sh))
      (carry q i) (carry q (L-i)) (gaugeDigit q L sh i)
      (carry q (i+1)) (carry q (L-(i+1))) (gaugeDigit q L sh (i+1)):=by
  have hg:=carry_bounded q L ha.2.2.1 L (by omega)
  have hlow:=carry_bounded q L ha.2.2.1 i (by omega)
  have hl2:=carry_bounded q L ha.2.2.1 (i+1) (by omega)
  have hh:=carry_bounded q L ha.2.2.1 (L-i) (by omega)
  have hh2:=carry_bounded q L ha.2.2.1 (L-(i+1)) (by omega)
  have hq:=ha.2.2.1 i (by omega)
  have hy:=NormalizationBridge.admissible_next q L ha
  have hi2:i+sh<nextWidth q L:=by
    unfold nextWidth
    split <;> omega
  have hsym:q (L-1-i)=q i:=(ha.2.2.2.1 i (by omega)).symm
  have he:L-i=(L-1-i)+1:=by omega
  have he2:L-(i+1)=L-1-i:=by omega
  have high:carry q (L-i)=(q i+carry q (L-(i+1)))/10:=by
    rw [he,he2]
    simp only [carry,hsym]
  refine ⟨hg,hs,hq,hy.2.2.1 _ hi2,hlow,hh,hl2,hh2,gaugeDigit_bound ha,gaugeDigit_bound ha,rfl,high,?_,?_,?_⟩
  · intro h0
    have hsh:sh=0:=by omega
    simp only [hsh,Nat.add_zero,nextColumns,h0,if_true,columnSum,reflected,output,hsym,he2]
  · rintro ⟨h1,h0⟩
    have hne:carry q L≠0:=by omega
    have hm:L+1-1-i=L-i:=by omega
    have hm2:L-i-1=L-1-i:=by omega
    constructor
    · simp only [h0,Nat.add_zero,nextColumns,h1,Nat.one_ne_zero,if_false,columnSum,reflected,hm,gaugeDigit,if_true]
      unfold extended
      rw [if_pos (by omega : i<L)]
      rfl
    · simp only [gaugeDigit,h1,Nat.one_ne_zero,if_false,h0,if_true,extended,show L-(i+1)<L by omega,if_true,output,he2,hsym,show L-1-i<L by omega,if_true]
  · rintro ⟨h1,hsh⟩
    have hm:L+1-1-(i+1)=L-1-i:=by omega
    constructor
    · simp only [hsh,nextColumns,h1,Nat.one_ne_zero,if_false,columnSum,reflected,hm,gaugeDigit,extended,
        show i+1<L by omega,show L-1-i<L by omega,if_true,output,hsym,he2]
      omega
    · simp only [gaugeDigit,h1,Nat.one_ne_zero,if_false,hsh,output]

def W (q:Nat→Nat)(L t:Nat):Nat:=(iterPairs q L t).1
def Q (q:Nat→Nat)(L t:Nat):Nat→Nat:=(iterPairs q L t).2
def G (q:Nat→Nat)(L t:Nat):Nat:=carry (Q q L t) (W q L t)
def S (q:Nat→Nat)(L t:Nat):Nat:=
  if G q L t=1 ∧ W q L t%2=1 then 1 else 0
def m (q:Nat→Nat)(L t:Nat):Nat:=W q L t/2

theorem W_succ (q:Nat→Nat)(L t:Nat)(ha:Admissible L q):
    W q L (t+1)=W q L t+G q L t:=by
  have hg: G q L t≤1:=by
    unfold G W Q
    exact carry_bounded _ _ (iterPairs_admissible q L t ha).2.2.1 _ (by omega)
  change nextWidth (Q q L t) (W q L t)=_
  unfold nextWidth
  change (if G q L t=0 then W q L t else W q L t+1)=_
  split <;> omega
theorem G_bound (q:Nat→Nat)(L t:Nat)(ha:Admissible L q):G q L t≤1:=by
  unfold G W Q
  exact carry_bounded _ _ (iterPairs_admissible q L t ha).2.2.1 _ (by omega)
theorem S_bound (q:Nat→Nat)(L t:Nat):S q L t≤G q L t:=by
  unfold S
  split <;> omega
theorem m_succ (q:Nat→Nat)(L t:Nat)(ha:Admissible L q):
    m q L (t+1)=m q L t+S q L t:=by
  unfold m S
  rw [W_succ q L t ha]
  have h:=G_bound q L t ha
  split <;> omega
theorem m_later (q:Nat→Nat)(L t k:Nat)(ha:Admissible L q):
    m q L t≤m q L (t+k):=by
  induction k with
  |zero=>simp
  |succ k ih=>
    rw [show t+(k+1)=t+k+1 by omega,m_succ q L (t+k) ha]
    omega

theorem cofinal_unshift (q:Nat→Nat)(L:Nat)(ha:Admissible L q):
    ∀t,∃u,t≤u∧G q L u=1∧S q L u=0:=by
  intro t
  apply Classical.byContradiction
  intro hn
  have hG:∀u,t≤u→G q L u=1→S q L u=1:=by
    intro u hu hg
    have hh:S q L u≠0:=by
      intro hs
      exact hn ⟨u,hu,hg,hs⟩
    have hB:=S_bound q L u
    omega
  have bound:∀k,W q L (t+k)=W q L t∨
      (W q L (t+k)=W q L t+1∧W q L t%2=1):=by
    intro k
    induction k with
    |zero=>simp
    |succ k ih=>
      rw [show t+(k+1)=t+k+1 by omega,W_succ q L (t+k) ha]
      have hg:=G_bound q L (t+k) ha
      by_cases hz:G q L (t+k)=0
      · simpa [hz] using ih
      · have he:G q L (t+k)=1:=by omega
        have hs:=hG (t+k) (by omega) he
        unfold S at hs
        split at hs
        · omega
        · contradiction
  let k:=4*(W q L t+2)+5
  have hb:=bound k
  have hw:=DecimalWidthGrowth.width_lower_bound q L (t+k) ha
  change t+k+4*L≤4*W q L (t+k)+4 at hw
  dsimp [k] at *
  omega

#print axioms physical_cell
#print axioms cofinal_unshift
end Fusion196.SlowHighGaugeActual
