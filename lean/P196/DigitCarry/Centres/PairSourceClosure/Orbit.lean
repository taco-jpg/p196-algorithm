import P196.DigitCarry.Centres.PairSourceClosure.Exterior
import P196.DigitCarry.Centres.PairSourceClosure.Relaxation

/-! Every actual rec2 ordinary trace maps into the exact relaxed source
set. The accumulated source is obtained by subtracting the propagated
initial charge; no abstract recurrence is supplied as a hypothesis. -/

namespace PaperPairSourceClosure

open PaperCentreBoundaryFlux MovingCorridorFlux PaperBulkLinearCharges

theorem ordinary_pair_transfer (seed L j : Nat)
    (he0 : Rec2Exterior (orbitPairs 10 seed (2*j)) (2*j) L)
    (he1 : Rec2Exterior (orbitPairs 10 seed (2*j+1)) (2*j+1) L)
    (he2 : Rec2Exterior (orbitPairs 10 seed (2*j+2)) (2*j+2) L)
    (hc0 : L<halfLength (orbitPairs 10 seed (2*j))-1)
    (hc1 : L<halfLength (orbitPairs 10 seed (2*j+1))-1) :
    ∃ v,v∈(if (orbitPairs 10 seed (2*j)).length%2=0 then evenAlphabet else oddAlphabet) ∧
      Cong 99 (orbitCharge seed L (2*j+2))
        (22*orbitCharge seed L (2*j)+rec2PairExterior L j+
          (10:Int)^pairExponent (orbitPairs 10 seed (2*j))*v) := by
  have hg0:=actual_orbit_clock seed (2*j) L he0 hc0
  have hg1:=actual_orbit_clock seed (2*j+1) L he1 hc1
  simp only [show (2*j)%2=0 by omega,if_true] at hg0
  simp only [show (2*j+1)%2≠0 by omega,if_false] at hg1
  obtain ⟨v,hv,hz⟩:=ordinary_pair_alphabet seed (2*j) hg0 hg1
  have hx0:=ordinary_exterior_source_exact seed (2*j) L he0 he1 hc0
  have hx1:=ordinary_exterior_source_exact seed (2*j+1) L he1 (by simpa only [Nat.add_assoc] using he2) hc1
  have hq:=ordinary_pair_charge seed L (2*j) (by omega) he0 he1 hc0 hc1
  have heq : 22*orbitCharge seed L (2*j)+2*orbitLower seed L (2*j)+
      orbitLower seed L (2*j+1)+2*orbitMidpoint seed (2*j)+orbitMidpoint seed (2*j+1)=
      (22*orbitCharge seed L (2*j)+rec2PairExterior L j)+
        (2*orbitMidpoint seed (2*j)+orbitMidpoint seed (2*j+1)) := by
    rw [hx0,hx1]
    unfold rec2PairExterior
    rw [Int.mul_add]
    have hh : 2*((10:Int)^L*exteriorSource (2*j) (L-11))=
        (10:Int)^L*(2*exteriorSource (2*j) (L-11)) := by ac_rfl
    omega
  rw [heq] at hq
  exact ⟨v,hv,hq.trans ((Cong.refl 99 (22*orbitCharge seed L (2*j)+rec2PairExterior L j)).add hz)⟩

theorem ordinary_even_pair_exclusion (seed L j : Nat)
    (he0 : Rec2Exterior (orbitPairs 10 seed (2*j)) (2*j) L)
    (he1 : Rec2Exterior (orbitPairs 10 seed (2*j+1)) (2*j+1) L)
    (he2 : Rec2Exterior (orbitPairs 10 seed (2*j+2)) (2*j+2) L)
    (hc0 : L<halfLength (orbitPairs 10 seed (2*j))-1)
    (hc1 : L<halfLength (orbitPairs 10 seed (2*j+1))-1)
    (hp : (orbitPairs 10 seed (2*j)).length%2=0) :
    ¬Cong 11 (orbitCharge seed L (2*j+2))
      (rec2PairExterior L j-(10:Int)^halfLength (orbitPairs 10 seed (2*j))) := by
  obtain ⟨v,hv,hq⟩:=ordinary_pair_transfer seed L j he0 he1 he2 hc0 hc1
  simp only [hp,if_true,pairExponent] at hv hq
  have h11 : Cong 11 (orbitCharge seed L (2*j+2))
      (22*orbitCharge seed L (2*j)+rec2PairExterior L j+
        (10:Int)^halfLength (orbitPairs 10 seed (2*j))*v) :=
    Int.dvd_trans (by decide : (11:Int)∣99) hq
  have hz : Cong 11
      (22*orbitCharge seed L (2*j)+rec2PairExterior L j+
        (10:Int)^halfLength (orbitPairs 10 seed (2*j))*v)
      (rec2PairExterior L j+(10:Int)^halfLength (orbitPairs 10 seed (2*j))*v) := by
    unfold Cong
    exact ⟨2*orbitCharge seed L (2*j),by omega⟩
  exact (scaled_alphabet_mod11 true _ _ _).mp ⟨v,hv,h11.trans hz⟩

def pairedSource (seed L n : Nat) : Int :=
  orbitCharge seed L (2*n)-(22:Int)^n*orbitCharge seed L 0

theorem ordinary_source_relaxed (seed L n : Nat)
    (he : ∀ t,t≤2*n → Rec2Exterior (orbitPairs 10 seed t) t L)
    (hc : ∀ t,t<2*n → L<halfLength (orbitPairs 10 seed t)-1) :
    pairedSource seed L n%99∈relaxed
      (sourceParity (orbitPairs 10 seed 0).length)
      (sourceExponent (orbitPairs 10 seed 0).length) (rec2PairExterior L) n := by
  induction n with
  | zero => simp [pairedSource,relaxed]
  | succ n ih =>
    have hp:=ih (fun t ht=>he t (by omega)) (fun t ht=>hc t (by omega))
    obtain ⟨v,hv,hq⟩:=ordinary_pair_transfer seed L n
      (he _ (by omega)) (he _ (by omega)) (he _ (by omega))
      (hc _ (by omega)) (hc _ (by omega))
    have hl:=alternating_length_growth seed L n
      (fun t ht=>he t (by omega)) (fun t ht=>hc t (by omega))
    have hvmem : v∈alphabet (sourceParity (orbitPairs 10 seed 0).length n) := by
      simp only [alphabet,sourceParity,beq_iff_eq]
      rwa [hl] at hv
    have hexp : pairExponent (orbitPairs 10 seed (2*n))=
        sourceExponent (orbitPairs 10 seed 0).length n := by
      simp only [pairExponent,sourceExponent,halfLength,hl]
    rw [hexp] at hq
    have hsub:=hq.sub (Cong.refl 99 ((22:Int)^(n+1)*orbitCharge seed L 0))
    have heq :
        (22*orbitCharge seed L (2*n)+rec2PairExterior L n+
          (10:Int)^sourceExponent (orbitPairs 10 seed 0).length n*v)-
            (22:Int)^(n+1)*orbitCharge seed L 0=
        22*pairedSource seed L n+rec2PairExterior L n+
          (10:Int)^sourceExponent (orbitPairs 10 seed 0).length n*v := by
      simp only [pairedSource,Int.pow_succ,Int.mul_sub]
      have hh : (22:Int)^n*22*orbitCharge seed L 0=22*((22:Int)^n*orbitCharge seed L 0) := by ac_rfl
      omega
    rw [heq] at hsub
    have hindex : 2*n+2=2*(n+1) := by omega
    rw [hindex] at hsub
    change Cong 99 (pairedSource seed L (n+1))
      (22*pairedSource seed L n+rec2PairExterior L n+
        (10:Int)^sourceExponent (orbitPairs 10 seed 0).length n*v) at hsub
    have hprev:=((cong_mod 99 (pairedSource seed L n)).symm.mul_left 22).add
      (Cong.refl 99 (rec2PairExterior L n))
    have hprev':=hprev.add (Cong.refl 99 ((10:Int)^sourceExponent (orbitPairs 10 seed 0).length n*v))
    have hz:=(cong_mod 99 (pairedSource seed L (n+1))).trans (hsub.trans hprev')
    apply (mem_sourceStep _ _ _ _ _).mpr
    exact ⟨Int.emod_nonneg _ (by decide),Int.emod_lt_of_pos _ (by decide),
      pairedSource seed L n%99,hp,v,hvmem,hz⟩

theorem returned_source_relaxed (seed L T k : Nat) (h : Rec2OrbitReturn seed L T k) :
    T=192*k ∧ 0<k ∧
      pairedSource seed L (96*k)%99∈rec2Relaxed (orbitPairs 10 seed 0).length L k := by
  have ht:=rec2_central_constraint seed L T k h
  refine ⟨ht.1,ht.2.1,?_⟩
  exact ordinary_source_relaxed seed L (96*k)
    (fun t hh=>h.exterior t (by omega)) (fun t hh=>h.midpoint t (by omega))

end PaperPairSourceClosure
