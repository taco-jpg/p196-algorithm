import HCHMark3Step00
import HCHMark3Step08
import HCHMark3Step16
import HCHMark3Step24
import HCHMark3Step32
import HCHMark3Step40
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor NativeEncodingCompleteness Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2000
set_option maxHeartbeats 5000000

theorem h3_step_all (a : H3Node) (ha : a∈h3Nodes) : H3StepGate a := by
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp ha
  have hlen : h3Nodes.length=48 := by decide
  have hb : i<48 := by omega
  by_cases h0 : i<8
  · let b : Fin 8 := ⟨i-0,by omega⟩
    have heb : b.val+0=i := by dsimp [b] <;> omega
    have ht := h3_step_batch_0 b
    rw [heb,getElem!_pos h3Nodes i hi,he] at ht
    exact ht
  ·
    by_cases h8 : i<16
    · let b : Fin 8 := ⟨i-8,by omega⟩
      have heb : b.val+8=i := by dsimp [b] <;> omega
      have ht := h3_step_batch_8 b
      rw [heb,getElem!_pos h3Nodes i hi,he] at ht
      exact ht
    ·
      by_cases h16 : i<24
      · let b : Fin 8 := ⟨i-16,by omega⟩
        have heb : b.val+16=i := by dsimp [b] <;> omega
        have ht := h3_step_batch_16 b
        rw [heb,getElem!_pos h3Nodes i hi,he] at ht
        exact ht
      ·
        by_cases h24 : i<32
        · let b : Fin 8 := ⟨i-24,by omega⟩
          have heb : b.val+24=i := by dsimp [b] <;> omega
          have ht := h3_step_batch_24 b
          rw [heb,getElem!_pos h3Nodes i hi,he] at ht
          exact ht
        ·
          by_cases h32 : i<40
          · let b : Fin 8 := ⟨i-32,by omega⟩
            have heb : b.val+32=i := by dsimp [b] <;> omega
            have ht := h3_step_batch_32 b
            rw [heb,getElem!_pos h3Nodes i hi,he] at ht
            exact ht
          ·
            let b : Fin 8 := ⟨i-40,by omega⟩
            have heb : b.val+40=i := by dsimp [b] <;> omega
            have ht := h3_step_batch_40 b
            rw [heb,getElem!_pos h3Nodes i hi,he] at ht
            exact ht

/-- Original Walk completeness for this negative H exit. The 48
    proposed nodes are checked directly against every original
    Transition and Terminal, so scalar graph completeness is NOT
    assumed. Any occurrence of source coefficient three forces the
    marked invariant at the terminal. -/
theorem h3_walk_end {s : State} {u v : Word} (hw : Walk s u v)
    (a : H3Node) (ha : a∈h3Nodes) (hsv : s∈sourceViews a.row.val)
    (hcomp : compact.run a.comp u.pairs=3)
    (hhead : fullHead29.run a.head u.pairs=12)
    (hmark : a.mark=true ∨ 3∈u.pairs)
    (hcenter : u.center=slotCenter 4)
    (halphabet : ∀ q∈u.pairs,q<19) :
    fullProfile.run a.out v.pairs=188 ∧ v.center=slotCenter 7 := by
  induction hw generalizing a with
  | stop s c ht =>
    change c=slotCenter 4 at hcenter
    subst c
    have hm : a.mark=true := by
      rcases hmark with h|h
      · exact h
      · change 3∈([] : List Nat) at h
        exact False.elim (List.not_mem_nil h)
    exact h3_terminal_all a ha hcomp hhead hm s hsv ht
  | more s t q u v ht hw ih =>
    have hq : q<19 := Nat.lt_succ_of_le ht.1
    have hb : t.high<2 := Nat.lt_succ_of_le ht.2.2.1
    have hnext : nextState s q t.high=t := ht.2.2.2.2.symm
    have htail : ∀ r∈u.pairs,r<19 := fun r hr => halphabet r (by simp [push,hr])
    have hfc : compact.run (compact.step a.comp q) u.pairs=3 := by
      simpa only [push,DFA.run_cons] using hcomp
    have hfh : fullHead29.run (fullHead29.step a.head q) u.pairs=12 := by
      simpa only [push,DFA.run_cons] using hhead
    have hcanc : compact.run (compact.step a.comp q) u.pairs∈h3CompactAnc := by rw [hfc]; decide
    have hhanc : fullHead29.run (fullHead29.step a.head q) u.pairs∈h3HeadAnc := by rw [hfh]; decide
    have hca := h3_run_back compact h3CompactAnc h3_back _ _ htail hcanc
    have hha := h3_run_back fullHead29 h3HeadAnc h3_head_back _ _ htail hhanc
    have hgate := h3_step_all a ha s hsv (⟨q,hq⟩ : Fin 19) (⟨t.high,hb⟩ : Fin 2)
    simp only [Fin.val_mk] at hgate
    rw [hnext] at hgate
    obtain ⟨b,hbmem,hbs,hbc,hbh,hbout,hbm⟩ := hgate ht hca hha
    have hmark' : b.mark=true ∨ 3∈u.pairs := by
      rcases hmark with h|h
      · left; simp [hbm,h]
      · change 3∈q::u.pairs at h
        rcases List.mem_cons.mp h with h|h
        · left; simp [hbm,←h]
        · exact Or.inr h
    have h := ih b hbmem hbs (by rwa [hbc]) (by rwa [hbh]) hmark' hcenter htail
    simpa only [push,DFA.run_cons,←hbout] using h

/-- Any actual original Link from the selected compact/head source
    language containing coefficient3, literal terminal slot4, has the
    SAME higher-rank H output cell, regardless of other letters. -/
theorem h3_original_target {u v : Word} (hl : Link u v)
    (hc : compact.run compact.start u.pairs=3)
    (hh : fullHead29.run fullHead29.start u.pairs=12)
    (hm : 3∈u.pairs) (hz : u.center=slotCenter 4) :
    fullProfile.run fullProfile.start v.pairs=188 ∧ v.center=slotCenter 7 := by
  have halphabet := link_source_alphabet hl
  obtain ⟨g,hg,hw⟩ := (link_iff _ _).1 hl
  have hg' : initial g∈sourceViews 0 := by
    have h : g=0 ∨ g=1 := by omega
    rcases h with rfl|rfl <;> simp [sourceViews]
  exact h3_walk_end hw ⟨0,0,0,0,false⟩ h3_initial hg' hc hh (Or.inr hm) hz halphabet

#print axioms h3_step_all
#print axioms h3_walk_end
#print axioms h3_original_target
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
