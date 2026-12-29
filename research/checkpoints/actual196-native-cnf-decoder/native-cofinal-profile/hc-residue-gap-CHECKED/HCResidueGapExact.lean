import HCResidueGapBackBatch1
import HCResidueGapBackBatch2
import HCResidueGapBackBatch3
import HCResidueGapBackBatch4
import HCResidueGapStepBatch1
import HCResidueGapStepBatch2
import HCResidueGapStepBatch3
import HCResidueGapStepBatch4
import HCResidueGapStepBatch5
import HCResidueGapStepBatch6
import HCResidueGapStepBatch7
import HCResidueGapStepBatch8
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor NativeEncodingCompleteness Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 5000000

theorem gap_back_all (a : Fin 223) (q : Fin 19) : compact.step a q.val∈gapAnc → a∈gapAnc := by
  have hbound : a.val<223:=a.isLt
  by_cases hh0 : a.val<16
  ·
    let b : Fin 16 := ⟨a.val-0,by omega⟩
    have hb : (⟨b.val+0,by have := b.isLt; omega⟩ : Fin 223)=a := by apply Fin.ext; dsimp [b] <;> omega
    simpa only [hb] using gap_back_0 b q
  ·
    by_cases hh16 : a.val<32
    ·
      let b : Fin 16 := ⟨a.val-16,by omega⟩
      have hb : (⟨b.val+16,by have := b.isLt; omega⟩ : Fin 223)=a := by apply Fin.ext; dsimp [b] <;> omega
      simpa only [hb] using gap_back_16 b q
    ·
      by_cases hh32 : a.val<48
      ·
        let b : Fin 16 := ⟨a.val-32,by omega⟩
        have hb : (⟨b.val+32,by have := b.isLt; omega⟩ : Fin 223)=a := by apply Fin.ext; dsimp [b] <;> omega
        simpa only [hb] using gap_back_32 b q
      ·
        by_cases hh48 : a.val<64
        ·
          let b : Fin 16 := ⟨a.val-48,by omega⟩
          have hb : (⟨b.val+48,by have := b.isLt; omega⟩ : Fin 223)=a := by apply Fin.ext; dsimp [b] <;> omega
          simpa only [hb] using gap_back_48 b q
        ·
          by_cases hh64 : a.val<80
          ·
            let b : Fin 16 := ⟨a.val-64,by omega⟩
            have hb : (⟨b.val+64,by have := b.isLt; omega⟩ : Fin 223)=a := by apply Fin.ext; dsimp [b] <;> omega
            simpa only [hb] using gap_back_64 b q
          ·
            by_cases hh80 : a.val<96
            ·
              let b : Fin 16 := ⟨a.val-80,by omega⟩
              have hb : (⟨b.val+80,by have := b.isLt; omega⟩ : Fin 223)=a := by apply Fin.ext; dsimp [b] <;> omega
              simpa only [hb] using gap_back_80 b q
            ·
              by_cases hh96 : a.val<112
              ·
                let b : Fin 16 := ⟨a.val-96,by omega⟩
                have hb : (⟨b.val+96,by have := b.isLt; omega⟩ : Fin 223)=a := by apply Fin.ext; dsimp [b] <;> omega
                simpa only [hb] using gap_back_96 b q
              ·
                by_cases hh112 : a.val<128
                ·
                  let b : Fin 16 := ⟨a.val-112,by omega⟩
                  have hb : (⟨b.val+112,by have := b.isLt; omega⟩ : Fin 223)=a := by apply Fin.ext; dsimp [b] <;> omega
                  simpa only [hb] using gap_back_112 b q
                ·
                  by_cases hh128 : a.val<144
                  ·
                    let b : Fin 16 := ⟨a.val-128,by omega⟩
                    have hb : (⟨b.val+128,by have := b.isLt; omega⟩ : Fin 223)=a := by apply Fin.ext; dsimp [b] <;> omega
                    simpa only [hb] using gap_back_128 b q
                  ·
                    by_cases hh144 : a.val<160
                    ·
                      let b : Fin 16 := ⟨a.val-144,by omega⟩
                      have hb : (⟨b.val+144,by have := b.isLt; omega⟩ : Fin 223)=a := by apply Fin.ext; dsimp [b] <;> omega
                      simpa only [hb] using gap_back_144 b q
                    ·
                      by_cases hh160 : a.val<176
                      ·
                        let b : Fin 16 := ⟨a.val-160,by omega⟩
                        have hb : (⟨b.val+160,by have := b.isLt; omega⟩ : Fin 223)=a := by apply Fin.ext; dsimp [b] <;> omega
                        simpa only [hb] using gap_back_160 b q
                      ·
                        by_cases hh176 : a.val<192
                        ·
                          let b : Fin 16 := ⟨a.val-176,by omega⟩
                          have hb : (⟨b.val+176,by have := b.isLt; omega⟩ : Fin 223)=a := by apply Fin.ext; dsimp [b] <;> omega
                          simpa only [hb] using gap_back_176 b q
                        ·
                          by_cases hh192 : a.val<208
                          ·
                            let b : Fin 16 := ⟨a.val-192,by omega⟩
                            have hb : (⟨b.val+192,by have := b.isLt; omega⟩ : Fin 223)=a := by apply Fin.ext; dsimp [b] <;> omega
                            simpa only [hb] using gap_back_192 b q
                          ·
                            let b : Fin 15 := ⟨a.val-208,by omega⟩
                            have hb : (⟨b.val+208,by have := b.isLt; omega⟩ : Fin 223)=a := by apply Fin.ext; dsimp [b] <;> omega
                            simpa only [hb] using gap_back_208 b q

theorem gap_step_all (a : GapNode) (ha : a∈gapNodes) : GapStepGate a := by
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp ha
  have hlen : gapNodes.length=91 := by decide +kernel
  have hib : i<91 := by omega
  by_cases hh0 : i<12
  ·
    let b : Fin 12 := ⟨i-0,by omega⟩
    have hb : b.val+0=i := by dsimp [b] <;> omega
    have ht := gap_step_0 b
    rw [hb,getElem!_pos gapNodes i hi,he] at ht
    exact ht
  ·
    by_cases hh12 : i<24
    ·
      let b : Fin 12 := ⟨i-12,by omega⟩
      have hb : b.val+12=i := by dsimp [b] <;> omega
      have ht := gap_step_12 b
      rw [hb,getElem!_pos gapNodes i hi,he] at ht
      exact ht
    ·
      by_cases hh24 : i<36
      ·
        let b : Fin 12 := ⟨i-24,by omega⟩
        have hb : b.val+24=i := by dsimp [b] <;> omega
        have ht := gap_step_24 b
        rw [hb,getElem!_pos gapNodes i hi,he] at ht
        exact ht
      ·
        by_cases hh36 : i<48
        ·
          let b : Fin 12 := ⟨i-36,by omega⟩
          have hb : b.val+36=i := by dsimp [b] <;> omega
          have ht := gap_step_36 b
          rw [hb,getElem!_pos gapNodes i hi,he] at ht
          exact ht
        ·
          by_cases hh48 : i<60
          ·
            let b : Fin 12 := ⟨i-48,by omega⟩
            have hb : b.val+48=i := by dsimp [b] <;> omega
            have ht := gap_step_48 b
            rw [hb,getElem!_pos gapNodes i hi,he] at ht
            exact ht
          ·
            by_cases hh60 : i<72
            ·
              let b : Fin 12 := ⟨i-60,by omega⟩
              have hb : b.val+60=i := by dsimp [b] <;> omega
              have ht := gap_step_60 b
              rw [hb,getElem!_pos gapNodes i hi,he] at ht
              exact ht
            ·
              by_cases hh72 : i<84
              ·
                let b : Fin 12 := ⟨i-72,by omega⟩
                have hb : b.val+72=i := by dsimp [b] <;> omega
                have ht := gap_step_72 b
                rw [hb,getElem!_pos gapNodes i hi,he] at ht
                exact ht
              ·
                let b : Fin 7 := ⟨i-84,by omega⟩
                have hb : b.val+84=i := by dsimp [b] <;> omega
                have ht := gap_step_84 b
                rw [hb,getElem!_pos gapNodes i hi,he] at ht
                exact ht

theorem gap_run_back {N : Nat} (R : DFA N) (L : List (Fin N))
    (hback : ∀ (a : Fin N) (q : Fin 19), R.step a q.val∈L → a∈L)
    (a : Fin N) (xs : List Nat) (hxs : ∀ q∈xs,q<19) (hr : R.run a xs∈L) : a∈L := by
  induction xs generalizing a with
  | nil => exact hr
  | cons q qs ih =>
    have hq := hxs q (by simp)
    have ht : ∀ r∈qs,r<19 := fun r hr => hxs r (by simp [hr])
    rw [DFA.run_cons] at hr
    exact hback a ⟨q,hq⟩ (ih (R.step a q) ht hr)

theorem gap_source_head (xs : List Nat) (hxs : ∀ q∈xs,q<19)
    (ha : compact.run compact.start xs=47) (hh : fullHead29.run fullHead29.start xs=13) :
    xs.head?=some 12 := by
  cases xs with
  | nil => have h : (0:Fin 223)=47 := ha; contradiction
  | cons q qs =>
    have hq := hxs q (by simp)
    have htail : ∀ r∈qs,r<19 := fun r hr => hxs r (by simp [hr])
    rw [DFA.run_cons] at ha hh
    have hca : compact.run (compact.step compact.start q) qs∈gapAnc := by rw [ha]; decide
    have hha : fullHead29.run (fullHead29.step fullHead29.start q) qs∈gapHeadAnc := by rw [hh]; decide
    have hq' := gap_first_twelve ⟨q,hq⟩
      (gap_run_back compact gapAnc gap_back_all _ qs htail hca)
      (gap_run_back fullHead29 gapHeadAnc gap_head_back _ qs htail hha)
    change some q=some 12
    change q=12 at hq'
    rw [hq']

theorem gap_flip_val (p : Fin 2) : (gapFlip p).val=(p.val+1)%2 := by
  have h : p=0 ∨ p=1 := by have := p.isLt; omega
  rcases h with rfl|rfl <;> rfl

/-- Induction on the ORIGINAL physical Walk. Each candidate invariant
    node was checked directly against Transition, not inferred from a
    bounded simulated trace or an unproved graph completeness claim. -/
theorem gap_walk_end {s : State} {u v : Word} (hw : Walk s u v)
    (a : GapNode) (p : Nat) (ha : a∈gapNodes) (hsv : s∈sourceViews a.1.val)
    (hpar : a.2.2.2.val=p%2) (hfin : compact.run a.2.1 u.pairs=47)
    (htotal : (p+u.pairs.length)%2=1) (hcenter : u.center=none)
    (hhead : s.started=false → u.pairs.head?=some 12)
    (halphabet : ∀ q∈u.pairs,q<19) :
    compact.final (compact.run a.2.2.1 v.pairs) v.center=true := by
  induction hw generalizing a p with
  | stop s c ht =>
    change c=none at hcenter
    subst c
    have hq : a.2.1=47 := hfin
    have hp : a.2.2.2=1 := by
      apply Fin.ext
      change a.2.2.2.val=1
      change (p+0)%2=1 at htotal
      omega
    exact gap_terminal_all a ha hq hp s hsv ht
  | more s t q u v ht hw ih =>
    have hfirst : s.started=false → q=12 := by
      intro hf
      have hh := hhead hf
      change some q=some 12 at hh
      exact Option.some.inj hh
    have hq : q<19 := Nat.lt_succ_of_le ht.1
    have hb : t.high<2 := Nat.lt_succ_of_le ht.2.2.1
    have hnext : nextState s q t.high=t := ht.2.2.2.2.symm
    have htail : ∀ r∈u.pairs,r<19 := fun r hr => halphabet r (by simp [push,hr])
    have hf : compact.run (compact.step a.2.1 q) u.pairs=47 := by
      simpa only [push,DFA.run_cons] using hfin
    have hfa : compact.run (compact.step a.2.1 q) u.pairs∈gapAnc := by rw [hf]; decide
    have hanc := gap_run_back compact gapAnc gap_back_all _ _ htail hfa
    have hgate := gap_step_all a ha s hsv (⟨q,hq⟩ : Fin 19) (⟨t.high,hb⟩ : Fin 2)
    simp only [Fin.val_mk] at hgate
    rw [hnext] at hgate
    obtain ⟨b,hbmem,hbs,hba,hbb,hbp⟩ := hgate ht hfirst hanc
    have hpar' : b.2.2.2.val=(p+1)%2 := by
      rw [hbp,gap_flip_val,hpar]
      omega
    have hfin' : compact.run b.2.1 u.pairs=47 := by rwa [hba]
    have ht' : (p+1+u.pairs.length)%2=1 := by
      change (p+(q::u.pairs).length)%2=1 at htotal
      simp only [List.length_cons] at htotal
      omega
    have hs' : t.started=true := by rw [←hnext]; rfl
    have hh' : t.started=false → u.pairs.head?=some 12 := by
      intro hff
      rw [hs'] at hff
      contradiction
    have h := ih b (p+1) hbmem hbs hpar' hfin' ht' hcenter hh' htail
    simpa only [push,DFA.run_cons,←hbb] using h

theorem gap_original_target_allowed {u v : Word} (hl : Link u v)
    (ha : compact.run compact.start u.pairs=47)
    (hh : fullHead29.run fullHead29.start u.pairs=13)
    (hz : u.center=none) (hp : u.pairs.length%2=1) : compact.accepts v := by
  have halphabet := link_source_alphabet hl
  have hhead := gap_source_head u.pairs halphabet ha hh
  obtain ⟨g,hg,hw⟩ := (link_iff _ _).1 hl
  have hg' : initial g∈sourceViews 0 := by
    have hg' : g=0 ∨ g=1 := by omega
    rcases hg' with rfl|rfl <;> simp [sourceViews]
  exact gap_walk_end hw (0,0,0,0) 0 gap_initial_mem hg' rfl ha
    (by simpa only [Nat.zero_add] using hp) hz (fun _ => hhead) halphabet

/-- The exact physical source family exists at ALL sufficiently long
    source lengths, so odd residue is not a transient/empty fiber. -/
def gapMid : MixedNode HCStates 223 := (26,hcPack 11 13 11,4)
def gapLoop : MixedNode HCStates 223 := (4,hcPack 43 13 50,6)
def gapEnd : MixedNode HCStates 223 := (8,hcPack 47 13 54,6)
def gapX : FinalCell HCStates := (hcPack 47 13 54,0)
def gapY : FinalCell 223 := (6,7)

instance gapDecMixed (a b : MixedNode HCStates 223) (q o : Nat) :
    Decidable (MixedArc hcProfile compact a b q o) :=
  inferInstanceAs (Decidable (q<19 ∧ (b.1.val,o)∈stepRows a.1.val q ∧
    hcProfile.step a.2.1 q=b.2.1 ∧ compact.step a.2.2 o=b.2.2))
theorem gap_mid_arc : MixedArc hcProfile compact (mixedOrigin hcProfile compact) gapMid 12 3 := by decide +kernel
theorem gap_loop_entry : MixedArc hcProfile compact gapMid gapLoop 2 5 := by decide +kernel
theorem gap_unit_loop : MixedArc hcProfile compact gapLoop gapLoop 2 4 := by decide +kernel
theorem gap_suffix_arc : MixedArc hcProfile compact gapLoop gapEnd 6 8 := by decide +kernel
theorem gap_finish : (⟨none,7⟩ : FinishRow)∈finishRows gapEnd.1.val 0 := by decide +kernel

theorem gap_x_every_residue (p r : Nat) (hp : 0<p) (hr : r<p) :
    CofinalBetweenRes hcProfile compact gapX gapY p r := by
  have h1 := mixed_reach_more hcProfile compact (mixed_reach_start hcProfile compact) gap_mid_arc
  have h2 := mixed_reach_more hcProfile compact h1 gap_loop_entry
  have h3 := mixed_unit_all_lengths hcProfile compact gapLoop h2 2 4 gap_unit_loop
  have h4 := mixed_all_lengths_more hcProfile compact gapLoop gapEnd 6 8 gap_suffix_arc h3
  exact mixed_all_lengths_res_terminal hcProfile compact gapEnd h4 0 ⟨none,7⟩ gap_finish (by decide) p r hp hr

theorem gap_x_odd_physical : CofinalPhysRes hcProfile gapX 2 1 := by
  intro B
  obtain ⟨u,v,hl,hu,_,hq,hc,_,_,hr⟩ := gap_x_every_residue 2 1 (by decide) (by decide) B
  exact ⟨u,v,hl,hu,hq,hc,hr⟩

theorem gap_rank_one : hcMinRank gapX=1 := by decide +kernel
theorem gap_source_allowed : allowed compact (cellProject hcProjO gapX)=true := by decide +kernel

/-- Exact already-checked cofinal HC coverage forces positive rank on
    every physically cofinal allowed cell. Hence a rank-one source
    can descend only into a denied old compact terminal. -/
theorem hc_allowed_cofinal_rank_positive (y : FinalCell HCStates)
    (hp : CofinalPhysical hcProfile y) (ha : allowed compact (cellProject hcProjO y)=true) :
    0<hcMinRank y := by
  obtain ⟨a,h,c,z,rfl⟩ := hc_cell_decomp y
  rw [hc_projectO_cell] at ha
  have he := hc_physical_eligible a h c z hp
  have hg := hc_cover_cert_member a h c he.1
  rcases hc_cover_gate_sound a h c z hg he ha with ⟨b,hb,hr⟩|⟨b,hb,hr⟩ <;> omega

theorem gap_exact_target_positive (y : FinalCell HCStates)
    (he : CofinalBetweenRes hcProfile hcProfile gapX y 2 1) : 0<hcMinRank y := by
  have he' : CofinalLink hcProfile gapX y := by
    intro B
    obtain ⟨u,v,hl,hu,hv,hru,hcu,hrv,hcv,_⟩ := he B
    exact ⟨u,v,hl,hu,hv,hru,hcu,hrv,hcv⟩
  have hp := (cofinal_physical_endpoints hcProfile gapX y he').2
  obtain ⟨u,v,hl,_,_,hru,hcu,hrv,hcv,hmod⟩ := he 0
  change hcProfile.run hcProfile.start u.pairs=hcPack 47 13 54 at hru
  rw [hc_run_pack] at hru
  obtain ⟨ha,hh,_⟩ := hc_pack_injective hru
  change u.center=none at hcu
  have hacc := gap_original_target_allowed hl ha hh hcu hmod
  apply hc_allowed_cofinal_rank_positive y hp
  unfold DFA.accepts at hacc
  rw [←hc_run_projectsO v.pairs,hrv,hcv] at hacc
  exact hacc

/-- Exact genuine parity gap of the EXISTING unrefined rank. This
    disproves HCResidueCover 2, not the possibility of a different
    residue-specific rank or an arbitrary DFA theorem. -/
theorem hc_residue_cover_two_fails : ¬ HCResidueCover 2 := by
  intro hcover
  rcases hcover gapX 1 gap_x_odd_physical with hd|⟨b,hb,hr⟩|⟨b,hb,hr⟩
  · exact Bool.false_ne_true (hd.symm.trans gap_source_allowed)
  · obtain ⟨y,hy,he⟩ := cofinal_between_res_lift hcProfile fullProfile hcProjH hc_run_projectsH gapX b 2 1 hb
    have hp := gap_exact_target_positive y he
    have hle := hc_min_leH y
    rw [hy] at hle
    rw [gap_rank_one] at hr
    omega
  · obtain ⟨y,hy,he⟩ := cofinal_between_res_lift hcProfile center2Profile hcProjC hc_run_projectsC gapX b 2 1 hb
    have hp := gap_exact_target_positive y he
    have hle := hc_min_leC y
    rw [hy] at hle
    rw [gap_rank_one] at hr
    omega

#print axioms gap_back_all
#print axioms gap_step_all
#print axioms gap_run_back
#print axioms gap_source_head
#print axioms gap_flip_val
#print axioms gap_walk_end
#print axioms gap_original_target_allowed
#print axioms gap_mid_arc
#print axioms gap_loop_entry
#print axioms gap_unit_loop
#print axioms gap_suffix_arc
#print axioms gap_finish
#print axioms gap_x_every_residue
#print axioms gap_x_odd_physical
#print axioms gap_rank_one
#print axioms gap_source_allowed
#print axioms hc_allowed_cofinal_rank_positive
#print axioms gap_exact_target_positive
#print axioms hc_residue_cover_two_fails
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
