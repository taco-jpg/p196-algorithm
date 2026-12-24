import P196.DigitCarry.Centres.PairSourceClosure.Orbit
import P196.DigitCarry.Centres.PairSourceClosure.Rec2

/-! The actual all-width centre-defect exclusion. The original ordinary
return supplies the duration, charge return, physical last pair, and
literal exterior source; only the two stated odd length classes remain. -/

namespace PaperPairSourceClosure

open PaperCentreBoundaryFlux MovingCorridorFlux PaperBulkLinearCharges

theorem exterior_time_congr (t s r : Nat) (ht : t%8=s%8) :
    exteriorSource t r=exteriorSource s r := by
  have h2 : t%2=s%2 := by omega
  simp only [exteriorSource,rec2P,rec2A,rec2D,ht,h2]

theorem final_pair_exterior (L k : Nat) (hk : 0<k) :
    rec2PairExterior L (96*k-1)=(10:Int)^L*lastExterior (L-11) := by
  have h6 : (2*(96*k-1))%8=6 := by omega
  have h7 : (2*(96*k-1)+1)%8=7 := by omega
  rw [rec2PairExterior,exterior_time_congr (2*(96*k-1)) 6 (L-11) h6,
    exterior_time_congr (2*(96*k-1)+1) 7 (L-11) h7]
  rfl

theorem final_pair_power (H h k : Nat) (he : H+1=h+48*k) :
    Cong 11 ((10:Int)^H) (-((10:Int)^h)) := by
  have hp:=(decimal_periods_mod99 k).mul_left ((10:Int)^h)
  rw [←ten_power_add,Int.mul_one,←he,Int.pow_succ] at hp
  have hp11 : Cong 11 ((10:Int)^H*10) ((10:Int)^h) :=
    Int.dvd_trans (by decide : (11:Int)∣99) hp
  have hm : Cong 11 ((10:Int)^H*10) (-((10:Int)^H)) := by
    unfold Cong
    exact ⟨(10:Int)^H,by omega⟩
  have hh:=(hm.symm.trans hp11).mul_left (-1)
  simpa only [Int.neg_mul,Int.one_mul,Int.neg_neg] using hh

theorem last_pair_defect_constant (L e r k : Nat) (hL : 13≤L) (he : e<2) (hk : 0<k) :
    Cong 11 (rec2PairExterior L (96*k-1)-
      (10:Int)^(201+e+48*r+48*k-1)-background 0 L (201+e+48*r)) 8 := by
  have hp:=final_pair_power (201+e+48*r+48*k-1) (201+e+48*r) k (by omega)
  have hh:=((Cong.refl 11 ((10:Int)^L*lastExterior (L-11))).sub hp).sub
    (Cong.refl 11 (background 0 L (201+e+48*r)))
  rw [show (10:Int)^L*lastExterior (L-11)-(-((10:Int)^(201+e+48*r)))=
    (10:Int)^L*lastExterior (L-11)+(10:Int)^(201+e+48*r) by omega] at hh
  rw [final_pair_exterior L k hk]
  exact hh.trans (rec2_obstruction_constant L e r hL he)

theorem excluded_defect (Q E q q0 B : Int)
    (havoid : ¬Cong 11 Q (E-q)) (hpower : Cong 11 q (-q0))
    (hbase : Cong 11 (E+q0-B) 8) : ¬Cong 11 (Q-B) 8 := by
  intro hbad
  have hh:=(hbad.trans hbase.symm).add (Cong.refl 11 B)
  have hleft : Q-B+B=Q := by omega
  have hright : E+q0-B+B=E+q0 := by omega
  rw [hleft,hright] at hh
  have hp:=(Cong.refl 11 E).sub hpower
  rw [show E-(-q0)=E+q0 by omega] at hp
  exact havoid (hh.trans hp.symm)

theorem rec2_odd_defect_exclusion (seed L T k e r : Nat)
    (h : Rec2OrbitReturn seed L T k) (he : e<2)
    (hlen : (orbitPairs 10 seed 0).length=401+2*e+96*r) :
    ¬Cong 11 (defect (orbitPairs 10 seed 0) L) 8 := by
  have hfull:=rec2_central_constraint seed L T k h
  have hT:=hfull.1
  have hk:=hfull.2.1
  let j:=96*k-1
  have hlast : 2*j+2=T := by dsimp only [j]; omega
  have hjlt : 2*j+1<T := by omega
  have hpast:=alternating_length_growth seed L j
    (fun t ht=>h.exterior t (by omega)) (fun t ht=>h.midpoint t (by omega))
  have heven : (orbitPairs 10 seed (2*j)).length%2=0 := by
    rw [hpast,hlen]
    dsimp only [j]
    omega
  have hhalf0 : halfLength (orbitPairs 10 seed 0)=201+e+48*r := by
    unfold halfLength
    rw [hlen]
    omega
  have hhalf : halfLength (orbitPairs 10 seed (2*j))+1=
      halfLength (orbitPairs 10 seed 0)+48*k := by
    unfold halfLength
    rw [hpast,hlen]
    dsimp only [j]
    omega
  have havoid:=ordinary_even_pair_exclusion seed L j
    (h.exterior _ (by omega)) (h.exterior _ (by omega)) (h.exterior _ (by omega))
    (h.midpoint _ (by omega)) (h.midpoint _ (by omega)) heven
  rw [hlast] at havoid
  have hexterior : rec2PairExterior L j=(10:Int)^L*lastExterior (L-11) :=
    final_pair_exterior L k hk
  rw [hexterior] at havoid
  have hreturn : Cong 11 (orbitCharge seed L T) (orbitCharge seed L 0) :=
    Int.dvd_trans (by decide : (11:Int)∣99)
      (returned_charge _ _ 0 (L-11) L k h.returned)
  have hstartavoid : ¬Cong 11 (orbitCharge seed L 0)
      ((10:Int)^L*lastExterior (L-11)-(10:Int)^halfLength (orbitPairs 10 seed (2*j))) :=
    fun hh=>havoid (hreturn.trans hh)
  have hpower:=final_pair_power _ _ k hhalf
  have hbase:=rec2_obstruction_constant L e r h.cut he
  rw [←hhalf0] at hbase
  exact excluded_defect (orbitCharge seed L 0) ((10:Int)^L*lastExterior (L-11))
    ((10:Int)^halfLength (orbitPairs 10 seed (2*j))) ((10:Int)^halfLength (orbitPairs 10 seed 0))
    (background 0 L (halfLength (orbitPairs 10 seed 0))) hstartavoid hpower hbase

theorem rec2_defect_exclusion (seed L T k o r : Nat)
    (h : Rec2OrbitReturn seed L T k) (ho : o=1 ∨ o=3)
    (hlen : (orbitPairs 10 seed 0).length=400+o+96*r) :
    (defect (orbitPairs 10 seed 0) L)%11≠8 := by
  have hh : ¬Cong 11 (defect (orbitPairs 10 seed 0) L) 8 := by
    apply rec2_odd_defect_exclusion seed L T k ((o-1)/2) r h
    · rcases ho with rfl|rfl <;> decide
    · rw [hlen]
      rcases ho with rfl|rfl <;> omega
  intro hz
  exact hh ((cong_iff_emod 11 _ _).mpr hz)

theorem rec2_source_classification (seed L T k o r : Nat)
    (h : Rec2OrbitReturn seed L T k) (ho : o<4)
    (hlen : (orbitPairs 10 seed 0).length=400+o+96*r) :
    T=192*k ∧ 0<k ∧
      (rec2Relaxed (400+o+96*r) L k).length=(if o%2=0 then 99 else 90) ∧
      (o%2≠0 → (defect (orbitPairs 10 seed 0) L)%11≠8) := by
  have ht:=rec2_central_constraint seed L T k h
  refine ⟨ht.1,ht.2.1,?_,?_⟩
  · have hc:=(rec2_relaxed_count (400+o+96*r) L k ht.2.1).2
    have he : (400+o+96*r)%2=o%2 := by omega
    simpa only [he] using hc
  · intro hn
    exact rec2_defect_exclusion seed L T k o r h (by omega) hlen

end PaperPairSourceClosure
