import P196.P8ReturnReachability.Clock

/-! Exact ordinary decimal growth forced by one original three-lap return.
The theorem consumes the literal return and bounded width66 centre. It supplies
no returned centre and no actual196 orbit intersection. -/
namespace Rec0Rotation.CompactFactorDecimalGrowth
open Agent120.Neutral LatticeBand P8UniversalPump P8ReturnReachability
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

private theorem template_digits_length (t : Fin 8) (q : Nat) (C : List Nat)
    (hC : ∀ v ∈ C, v≤18) (hq : 1≤q) :
    (digits 10 (val 10 (template t q C))).length =
      78+40*q+C.length+(marker t).length := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hA,hU,_,_⟩ := finite_phase_identities t
  have hc : (lowCap t).length=39 := by
    simp only [lowCap,norm_length,(phase_bounds t).1]
  have ht : (lowTile t).length=20 := by
    simp only [lowTile,norm_length,(phase_bounds t).2.1]
  have hac : (alignedHighCap t).length=39 := hA.symm.trans hc
  have hat : (alignedHighTile t).length=20 := hU.symm.trans ht
  have hq' : q-1+1=q := by omega
  have hd := actual_digits t (q-1) C hC
  rw [hq'] at hd
  rw [hd]
  simp only [List.length_append,length_rp,coreDigits,norm_length,
    List.length_reverse,hc,ht,hac,hat,(phase_bounds t).2.1]
  omega

private theorem returned_growth (C : List Nat) (q : Nat)
    (hC : ∀ v ∈ C, v≤18) (hq : 240≤q)
    (hret : wordIter 240 (template 0 q C)=template 0 (q+3) C)
    (n : Nat) :
    (digits 10 (orbit 10 (val 10 (template 0 q C)) n)).length =
      79+40*q+C.length+n/2 := by
  let k := n/240
  let r := n%240
  have hr : r<240 := Nat.mod_lt n (by decide)
  have hnr : n=k*240+r := by
    dsimp [k,r]
    simpa only [Nat.mul_comm] using (Nat.div_add_mod n 240).symm
  have hphase : phaseIter 0 240=0 :=
    phaseIter_period 0 240 ⟨30,by decide⟩
  have hblocks := wordIter_reference_blocks 0 240 q 3 C hC hphase hq hret k
  have hremain : 1≤q+k*3-r := by omega
  have hwidth : r+(q+k*3-r)=q+k*3 := by omega
  have htail := wordIter_template 0 C hC r (q+k*3-r)
  rw [hwidth] at htail
  have hvalue :
      orbit 10 (val 10 (template 0 q C)) n =
        val 10 (template (phaseIter 0 r) (q+k*3-r) (coreIter 0 C r)) := by
    rw [orbit_wordIter,hnr,wordIter_add,hblocks,htail]
  rw [hvalue,template_digits_length (phaseIter 0 r) (q+k*3-r)
    (coreIter 0 C r) (coreIter_bounded 0 C hC r) hremain,
    coreIter_zero_length,marker_phaseIter_zero_length]
  split <;> omega

/-- Every ordinary step has the exact width145+40q+floor(n/2).
The six-endpoint Factor32 certificate supplies hlen, hC and hret; this
consequence does not supply an actual196 join or earlier-prefix safety. -/
theorem returned_core_growth (C : List Nat) (q : Nat)
    (hlen : C.length=66) (hC : ∀ v ∈ C, v≤18)
    (hq : 240≤q)
    (hret : wordIter 240 (template 0 q C)=template 0 (q+3) C)
    (n : Nat) :
    (digits 10 (orbit 10 (val 10 (template 0 q C)) n)).length =
      145+40*q+n/2 := by
  have h := returned_growth C q hC hq hret n
  rw [hlen] at h
  omega

#print axioms returned_core_growth
end Rec0Rotation.CompactFactorDecimalGrowth
