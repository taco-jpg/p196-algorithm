import HCParityPruneBit1
import HCParityPruneBitBatch1
import HCParityPruneBitBatch2
import HCParityPruneBitBatch3
import HCParityPruneBitBatch4
import HCParityPruneBitBatch5
import HCParityPruneBitBatch6
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 5000000

theorem comp_parity_bits_all (a : Fin 223) (q : Fin 19) : CompBitStep a q := by
  have hbound : a.val<223 := a.isLt
  by_cases hh0 : a.val<10
  ·
    let b : Fin 10 := ⟨a.val-0,by omega⟩
    have hb : (⟨b.val+0,by have := b.isLt; omega⟩ : Fin 223)=a := by apply Fin.ext; dsimp [b] <;> omega
    simpa only [hb] using parity_bit_step_0 b q
  ·
    by_cases hh10 : a.val<20
    ·
      let b : Fin 10 := ⟨a.val-10,by omega⟩
      have hb : (⟨b.val+10,by have := b.isLt; omega⟩ : Fin 223)=a := by apply Fin.ext; dsimp [b] <;> omega
      simpa only [hb] using parity_bit_step_10 b q
    ·
      by_cases hh20 : a.val<30
      ·
        let b : Fin 10 := ⟨a.val-20,by omega⟩
        have hb : (⟨b.val+20,by have := b.isLt; omega⟩ : Fin 223)=a := by apply Fin.ext; dsimp [b] <;> omega
        simpa only [hb] using parity_bit_step_20 b q
      ·
        by_cases hh30 : a.val<40
        ·
          let b : Fin 10 := ⟨a.val-30,by omega⟩
          have hb : (⟨b.val+30,by have := b.isLt; omega⟩ : Fin 223)=a := by apply Fin.ext; dsimp [b] <;> omega
          simpa only [hb] using parity_bit_step_30 b q
        ·
          by_cases hh40 : a.val<50
          ·
            let b : Fin 10 := ⟨a.val-40,by omega⟩
            have hb : (⟨b.val+40,by have := b.isLt; omega⟩ : Fin 223)=a := by apply Fin.ext; dsimp [b] <;> omega
            simpa only [hb] using parity_bit_step_40 b q
          ·
            by_cases hh50 : a.val<60
            ·
              let b : Fin 10 := ⟨a.val-50,by omega⟩
              have hb : (⟨b.val+50,by have := b.isLt; omega⟩ : Fin 223)=a := by apply Fin.ext; dsimp [b] <;> omega
              simpa only [hb] using parity_bit_step_50 b q
            ·
              by_cases hh60 : a.val<70
              ·
                let b : Fin 10 := ⟨a.val-60,by omega⟩
                have hb : (⟨b.val+60,by have := b.isLt; omega⟩ : Fin 223)=a := by apply Fin.ext; dsimp [b] <;> omega
                simpa only [hb] using parity_bit_step_60 b q
              ·
                by_cases hh70 : a.val<80
                ·
                  let b : Fin 10 := ⟨a.val-70,by omega⟩
                  have hb : (⟨b.val+70,by have := b.isLt; omega⟩ : Fin 223)=a := by apply Fin.ext; dsimp [b] <;> omega
                  simpa only [hb] using parity_bit_step_70 b q
                ·
                  by_cases hh80 : a.val<90
                  ·
                    let b : Fin 10 := ⟨a.val-80,by omega⟩
                    have hb : (⟨b.val+80,by have := b.isLt; omega⟩ : Fin 223)=a := by apply Fin.ext; dsimp [b] <;> omega
                    simpa only [hb] using parity_bit_step_80 b q
                  ·
                    by_cases hh90 : a.val<100
                    ·
                      let b : Fin 10 := ⟨a.val-90,by omega⟩
                      have hb : (⟨b.val+90,by have := b.isLt; omega⟩ : Fin 223)=a := by apply Fin.ext; dsimp [b] <;> omega
                      simpa only [hb] using parity_bit_step_90 b q
                    ·
                      by_cases hh100 : a.val<110
                      ·
                        let b : Fin 10 := ⟨a.val-100,by omega⟩
                        have hb : (⟨b.val+100,by have := b.isLt; omega⟩ : Fin 223)=a := by apply Fin.ext; dsimp [b] <;> omega
                        simpa only [hb] using parity_bit_step_100 b q
                      ·
                        by_cases hh110 : a.val<120
                        ·
                          let b : Fin 10 := ⟨a.val-110,by omega⟩
                          have hb : (⟨b.val+110,by have := b.isLt; omega⟩ : Fin 223)=a := by apply Fin.ext; dsimp [b] <;> omega
                          simpa only [hb] using parity_bit_step_110 b q
                        ·
                          by_cases hh120 : a.val<130
                          ·
                            let b : Fin 10 := ⟨a.val-120,by omega⟩
                            have hb : (⟨b.val+120,by have := b.isLt; omega⟩ : Fin 223)=a := by apply Fin.ext; dsimp [b] <;> omega
                            simpa only [hb] using parity_bit_step_120 b q
                          ·
                            by_cases hh130 : a.val<140
                            ·
                              let b : Fin 10 := ⟨a.val-130,by omega⟩
                              have hb : (⟨b.val+130,by have := b.isLt; omega⟩ : Fin 223)=a := by apply Fin.ext; dsimp [b] <;> omega
                              simpa only [hb] using parity_bit_step_130 b q
                            ·
                              by_cases hh140 : a.val<150
                              ·
                                let b : Fin 10 := ⟨a.val-140,by omega⟩
                                have hb : (⟨b.val+140,by have := b.isLt; omega⟩ : Fin 223)=a := by apply Fin.ext; dsimp [b] <;> omega
                                simpa only [hb] using parity_bit_step_140 b q
                              ·
                                by_cases hh150 : a.val<160
                                ·
                                  let b : Fin 10 := ⟨a.val-150,by omega⟩
                                  have hb : (⟨b.val+150,by have := b.isLt; omega⟩ : Fin 223)=a := by apply Fin.ext; dsimp [b] <;> omega
                                  simpa only [hb] using parity_bit_step_150 b q
                                ·
                                  by_cases hh160 : a.val<170
                                  ·
                                    let b : Fin 10 := ⟨a.val-160,by omega⟩
                                    have hb : (⟨b.val+160,by have := b.isLt; omega⟩ : Fin 223)=a := by apply Fin.ext; dsimp [b] <;> omega
                                    simpa only [hb] using parity_bit_step_160 b q
                                  ·
                                    by_cases hh170 : a.val<180
                                    ·
                                      let b : Fin 10 := ⟨a.val-170,by omega⟩
                                      have hb : (⟨b.val+170,by have := b.isLt; omega⟩ : Fin 223)=a := by apply Fin.ext; dsimp [b] <;> omega
                                      simpa only [hb] using parity_bit_step_170 b q
                                    ·
                                      by_cases hh180 : a.val<190
                                      ·
                                        let b : Fin 10 := ⟨a.val-180,by omega⟩
                                        have hb : (⟨b.val+180,by have := b.isLt; omega⟩ : Fin 223)=a := by apply Fin.ext; dsimp [b] <;> omega
                                        simpa only [hb] using parity_bit_step_180 b q
                                      ·
                                        by_cases hh190 : a.val<200
                                        ·
                                          let b : Fin 10 := ⟨a.val-190,by omega⟩
                                          have hb : (⟨b.val+190,by have := b.isLt; omega⟩ : Fin 223)=a := by apply Fin.ext; dsimp [b] <;> omega
                                          simpa only [hb] using parity_bit_step_190 b q
                                        ·
                                          by_cases hh200 : a.val<210
                                          ·
                                            let b : Fin 10 := ⟨a.val-200,by omega⟩
                                            have hb : (⟨b.val+200,by have := b.isLt; omega⟩ : Fin 223)=a := by apply Fin.ext; dsimp [b] <;> omega
                                            simpa only [hb] using parity_bit_step_200 b q
                                          ·
                                            by_cases hh210 : a.val<220
                                            ·
                                              let b : Fin 10 := ⟨a.val-210,by omega⟩
                                              have hb : (⟨b.val+210,by have := b.isLt; omega⟩ : Fin 223)=a := by apply Fin.ext; dsimp [b] <;> omega
                                              simpa only [hb] using parity_bit_step_210 b q
                                            ·
                                              let b : Fin 3 := ⟨a.val-220,by omega⟩
                                              have hb : (⟨b.val+220,by have := b.isLt; omega⟩ : Fin 223)=a := by apply Fin.ext; dsimp [b] <;> omega
                                              simpa only [hb] using parity_bit_step_220 b q

theorem compact_parity_step_all (a : Fin 223) (r : Fin 2) (q : Fin 19)
    (h : (a,r)∉compactParityForbidden) :
    (compact.step a q.val,gapFlip r)∉compactParityForbidden :=
  comp_bit_step_sound a r q (comp_parity_bits_all a q) h

theorem extra_parity_step_all (a : Fin 223) (c : Fin 145) (r : Fin 2) (q : Fin 19)
    (hc : c∈center2Fiber a) (hcomp : (a,r)∉compactParityForbidden)
    (hex : (a,c,r)∉centerParityExtraForbidden) :
    (compact.step a q.val,c2Min.step c q.val,gapFlip r)∉centerParityExtraForbidden := by
  by_cases ha : a∈gapAnc
  · exact extra_parity_small_gate a ha c hc r q hcomp hex
  · intro hn
    have ht := extra_target_member _ _ _ hn
    exact ha (gap_back_all a q (extra_targets_anc _ ht))

def parityOf (n : Nat) : Fin 2 := ⟨n%2,Nat.mod_lt _ (by decide)⟩

/-- Exact pure-prefix invariant, on every physical alphabet word; no
    assumptions about reachability in a guessed physical graph. -/
theorem parity_prune_run (a : Fin 223) (c : Fin 145) (r : Fin 2) (xs : List Nat)
    (hc : c∈center2Fiber a) (hcomp : (a,r)∉compactParityForbidden)
    (hex : (a,c,r)∉centerParityExtraForbidden) (hxs : ∀ q∈xs,q<19) :
    (compact.run a xs,parityOf (r.val+xs.length))∉compactParityForbidden ∧
    (compact.run a xs,c2Min.run c xs,parityOf (r.val+xs.length))∉centerParityExtraForbidden := by
  induction xs generalizing a c r with
  | nil =>
    have hr : parityOf (r.val+([] : List Nat).length)=r := by
      apply Fin.ext
      change (r.val+0)%2=r.val
      have := r.isLt
      omega
    rw [hr]
    exact ⟨hcomp,hex⟩
  | cons q qs ih =>
    let q' : Fin 19 := ⟨q,hxs q (by simp)⟩
    have htail : ∀ x∈qs,x<19 := fun x hx => hxs x (by simp [hx])
    have h1 := compact_parity_step_all a r q' hcomp
    have h2 := extra_parity_step_all a c r q' hc hcomp hex
    have h3 := center2_fiber_step a c q hc
    have h := ih (compact.step a q) (c2Min.step c q) (gapFlip r) h3 h1 h2 htail
    have hp : parityOf ((gapFlip r).val+qs.length)=parityOf (r.val+(q::qs).length) := by
      apply Fin.ext
      change ((gapFlip r).val+qs.length)%2=(r.val+(q::qs).length)%2
      rw [gap_flip_val,List.length_cons]
      have := r.isLt
      omega
    rw [hp] at h
    simpa only [DFA.run_cons] using h

theorem parity_prune_reached (xs : List Nat) (hxs : ∀ q∈xs,q<19) :
    (compact.run compact.start xs,parityOf xs.length)∉compactParityForbidden ∧
    (compact.run compact.start xs,c2Min.run c2Min.start xs,parityOf xs.length)∉centerParityExtraForbidden := by
  simpa only [Fin.val_zero,Nat.zero_add] using
    parity_prune_run compact.start c2Min.start 0 xs center2_fiber_init comp_parity_start extra_parity_start hxs

def HCParityEligible (a : Fin 223) (h : Fin 29) (c : Fin 145) (z : Fin 11) (r : Fin 2) : Prop :=
  HCEligible a h c z ∧ (a,r)∉compactParityForbidden ∧ (a,c,r)∉centerParityExtraForbidden

theorem hc_physical_parity_eligible (a : Fin 223) (h : Fin 29) (c : Fin 145) (z : Fin 11) (r : Fin 2)
    (hp : CofinalPhysRes hcProfile (hcPack a h c,z) 2 r.val) : HCParityEligible a h c z r := by
  have hf : CofinalPhysical hcProfile (hcPack a h c,z) := by
    intro B
    obtain ⟨u,v,hl,hu,hq,hcent,_⟩ := hp B
    exact ⟨u,v,hl,hu,hq,hcent⟩
  obtain ⟨u,v,hl,_,hq,hcent,hr⟩ := hp 0
  rw [hc_run_pack] at hq
  obtain ⟨ha,hh,hc⟩ := hc_pack_injective hq
  have hpr := parity_prune_reached u.pairs (link_source_alphabet hl)
  have hr' : parityOf u.pairs.length=r := Fin.ext hr
  rw [ha,hc,hr'] at hpr
  exact ⟨hc_physical_eligible a h c z hf,hpr.1,hpr.2⟩

#print axioms comp_parity_bits_all
#print axioms compact_parity_step_all
#print axioms extra_parity_step_all
#print axioms parity_prune_run
#print axioms parity_prune_reached
#print axioms hc_physical_parity_eligible
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
