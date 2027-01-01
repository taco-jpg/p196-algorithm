import SlowHighGaugeActual
namespace Fusion196.SlowHighGaugeActual
open DecimalDigits FoldedDecimal OverflowCarryNormalization CarryHistory
open Fusion196.SlowHighGaugeCore
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def cutGood (q:Nat→Nat)(L t i:Nat):Prop:=
  PortLike (G q L t) (S q L t)
    (carry (Q q L t) i) (carry (Q q L t) (W q L t-i))
    (gaugeDigit (Q q L t) (W q L t) (S q L t) i)

theorem move_one_left (q:Nat→Nat)(L t0 d:Nat)(ha:Admissible L q)
    (hd:1≤d)(hmin:d+1≤m q L t0)
    (R:∀k,cutGood q L (t0+k) (m q L (t0+k)-d)):
    ∀k,cutGood q L (t0+k) (m q L (t0+k)-(d+1)):=by
  let I:Nat→Nat:=fun k=>m q L (t0+k)-(d+1)
  let T:Nat→Nat:=fun k=>t0+k
  let col:Nat→Nat:=fun k=>Q q L (T k) (I k)
  let l:Nat→Nat:=fun k=>carry (Q q L (T k)) (I k)
  let h:Nat→Nat:=fun k=>carry (Q q L (T k)) (W q L (T k)-I k)
  let a:Nat→Nat:=fun k=>gaugeDigit (Q q L (T k)) (W q L (T k)) (S q L (T k)) (I k)
  let ll:Nat→Nat:=fun k=>carry (Q q L (T k)) (I k+1)
  let hh:Nat→Nat:=fun k=>carry (Q q L (T k)) (W q L (T k)-(I k+1))
  let aa:Nat→Nat:=fun k=>gaugeDigit (Q q L (T k)) (W q L (T k)) (S q L (T k)) (I k+1)
  have hlarge (k:Nat):d+1≤m q L (T k):=Nat.le_trans hmin (m_later q L t0 k ha)
  have hI (k:Nat):I (k+1)=I k+S q L (T k):=by
    dsimp [I,T]
    rw [show t0+(k+1)=t0+k+1 by omega,m_succ q L (t0+k) ha]
    have e:=hlarge k
    dsimp [T] at e
    omega
  have hRight (k:Nat):I k+1=m q L (T k)-d:=by
    dsimp [I,T]
    have e:=hlarge k
    dsimp [T] at e
    omega
  have hOrd (k:Nat):I k+1<W q L (T k):=by
    rw [hRight]
    have e:=hlarge k
    unfold m at *
    omega
  have cells (k:Nat):Cell (G q L (T k)) (S q L (T k))
      (col k) (col (k+1)) (l k) (h k) (a k) (ll k) (hh k) (aa k):=by
    unfold col l h a ll hh aa
    rw [hI k,show T (k+1)=T k+1 by dsimp [T];omega]
    change Cell (carry (Q q L (T k)) (W q L (T k))) (S q L (T k))
      (Q q L (T k) (I k)) (nextColumns (Q q L (T k)) (W q L (T k)) (I k+S q L (T k))) _ _ _ _ _ _
    exact physical_cell (iterPairs_admissible q L (T k) ha) (S_bound q L (T k)) (hOrd k)
  have right (k:Nat):PortLike (G q L (T k)) (S q L (T k)) (ll k) (hh k) (aa k):=by
    unfold ll hh aa
    rw [hRight]
    exact R k
  have cof:∀k,∃j,k≤j∧G q L (T j)=1∧S q L (T j)=0:=by
    intro k
    obtain ⟨u,hu,hg,hs⟩:=cofinal_unshift q L ha (T k)
    have he:T (u-t0)=u:=by dsimp[T] at *;omega
    refine ⟨u-t0,by dsimp[T] at hu;omega,?_,?_⟩ <;> rw [he] <;> assumption
  have result:=backward_column (fun k=>G q L (T k)) (fun k=>S q L (T k)) col l h a ll hh aa cells right cof
  exact result.2

/-- No genuine admissible original pair-sum orbit has a persistent
matched-high moving-gauge cut at any fixed positive distance from
its true center. The proof is arbitrary-time and does not assume a
periodic cap, stock, or clock. -/
theorem no_persistent_cut (q:Nat→Nat)(L t0 d:Nat)(ha:Admissible L q)(hd:1≤d)
    (H:∀t,t0≤t→d≤m q L t∧cutGood q L t (m q L t-d)):False:=by
  obtain ⟨u,hu,hg,hs⟩:=cofinal_unshift q L ha t0
  have hdu: d≤m q L u :=(H u hu).1
  have all:∀k,d+k≤m q L u→∀j,cutGood q L (u+j) (m q L (u+j)-(d+k)):=by
    intro k
    induction k with
    |zero=>
      intro _ j
      simpa using (H (u+j) (by omega)).2
    |succ k ih=>
      intro hk j
      have hmin:d+k+1≤m q L u:=by omega
      have h:=move_one_left q L u (d+k) ha (by omega) hmin (ih (by omega)) j
      simpa only [Nat.add_assoc] using h
  have z:=all (m q L u-d) (by omega) 0
  rw [Nat.add_zero,show d+(m q L u-d)=m q L u by omega,Nat.sub_self] at z
  unfold cutGood at z
  have h0: (carry (Q q L u) 0)=1:=((z.2.2 hg).1 hs).1
  simp [carry] at h0

/-- Two adjoining genuine ordinary 18 cells cannot permanently
straddle a cut at fixed positive distance from the moving center.
The left neighbor fixes the true low bit; the right fixes the high
bit; the shifted/unshifted gauge delay is the same 9. -/
theorem no_persistent_18_pair (q:Nat→Nat)(L t0 d:Nat)(ha:Admissible L q)(hd:1≤d)
    (H:∀t,t0≤t→d+1≤m q L t∧
      Q q L t (m q L t-d-1)=18∧Q q L t (m q L t-d)=18):False:=by
  apply no_persistent_cut q L t0 d ha hd
  intro t ht
  obtain ⟨hb,hprev,hcur⟩:=H t ht
  refine ⟨by omega,?_⟩
  let i:=m q L t-d
  have hi:0<i:=by dsimp[i];omega
  have hL:i<W q L t:=by dsimp[i];unfold m at *;omega
  have hi0:i-1+1=i:=by omega
  have adm:Admissible (W q L t) (Q q L t):=iterPairs_admissible q L t ha
  have hsym:Q q L t (W q L t-1-i)=18:=by
    rw [←adm.2.2.2.1 i hL]
    exact hcur
  have hsym2:Q q L t (W q L t-i)=18:=by
    have hS:=adm.2.2.2.1 (i-1) (by omega)
    rw [show W q L t-1-(i-1)=W q L t-i by omega] at hS
    rw [←hS]
    exact hprev
  have hl:carry (Q q L t) i=1:=by
    rw [←hi0]
    change (Q q L t (i-1)+carry (Q q L t) (i-1))/10=1
    have h1:Q q L t (i-1)=18:=hprev
    have hc:=carry_bounded _ _ adm.2.2.1 (i-1) (by omega)
    omega
  have hh:carry (Q q L t) (W q L t-i)=1:=by
    rw [show W q L t-i=W q L t-1-i+1 by omega]
    change (Q q L t (W q L t-1-i)+carry (Q q L t) (W q L t-1-i))/10=1
    have hc:=carry_bounded _ _ adm.2.2.1 (W q L t-1-i) (by omega)
    omega
  change PortLike (G q L t) (S q L t) (carry (Q q L t) i)
    (carry (Q q L t) (W q L t-i)) (gaugeDigit (Q q L t) (W q L t) (S q L t) i)
  rw [hl,hh]
  refine ⟨rfl,fun _=>rfl,?_⟩
  intro hg
  constructor
  · intro hs
    refine ⟨rfl,?_⟩
    unfold gaugeDigit
    change (if G q L t=0 then 0 else if S q L t=0 then extended (Q q L t) (W q L t) (W q L t-i) else output (Q q L t) i)=9
    simp only [hg,hs,Nat.one_ne_zero,if_false,if_true,extended,show W q L t-i<W q L t by omega,output,hsym2,hh]
  · intro hs
    refine Or.inl ⟨rfl,?_⟩
    unfold gaugeDigit
    change (if G q L t=0 then 0 else if S q L t=0 then extended (Q q L t) (W q L t) (W q L t-i) else output (Q q L t) i)=9
    have h1:Q q L t i=18:=hcur
    simp only [hg,hs,Nat.one_ne_zero,if_false,output,h1,hl]

#print axioms move_one_left
#print axioms no_persistent_cut
#print axioms no_persistent_18_pair
end Fusion196.SlowHighGaugeActual
