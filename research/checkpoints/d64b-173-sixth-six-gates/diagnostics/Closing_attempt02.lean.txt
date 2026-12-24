import P196.N228ClosingPrefix173SixthSix.Middle

namespace N228ClosingPrefix173SixthSix
open N152CarrySeparation NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N228ClosingPrefix N228ClosingPrefix173 N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

/-- Necessary sixth-cell relation from the two actual closing edges. -/
theorem literal_closing_prefix1736_sixth (P Z T : List Nat) (w x y : Nat)
    (hw : w=0 ∨ w=1 ∨ w=2 ∨ w=10 ∨ w=11)
    (h74 : Accept closingEven P Z)
    (h75 : Accept closingOdd Z (17::3::6::w::x::y::T))
    (hwidth : 7≤(17::3::6::w::x::y::T).length) :
    Allowed w x y := by
  have hlen := accepted_length closingOdd Z
    (17::3::6::w::x::y::T) (by decide) h75
  obtain ⟨D,rfl,bD,hcarry,wD⟩ :=
    literal_closing_prefix1736_cut P Z (w::x::y::T) h74 h75
  have hDlen : 3≤D.length := by
    simp only [List.length_cons] at hlen hwidth
    omega
  cases D with
  | nil => simp at hDlen
  | cons v E =>
    cases E with
    | nil => simp at hDlen
    | cons s F =>
      cases F with
      | nil => simp at hDlen
      | cons t G =>
        have bv : v≤18 := bD v (by simp)
        have bE : bounded (s::t::G) := fun z hz => bD z (by simp [hz])
        have bG : bounded G := fun z hz => bD z (by simp [hz])
        have hE : exitCarry (s::t::G).reverse 0≤1 :=
          exit_bound _ 0 (by decide) (by intro z hz; exact bE z (List.mem_reverse.mp hz))
        have hG : exitCarry G.reverse 0≤1 :=
          exit_bound _ 0 (by decide) (by intro z hz; exact bG z (List.mem_reverse.mp hz))
        rw [N152CarrySeparation.TerminalPrefixProduct.high_cons] at hcarry
        rw [aligned_cons] at wD
        simp only [List.cons_append,List.cons.injEq] at wD
        have hports := sixth_fourth_ports v
          (exitCarry (s::t::G).reverse 0) bv hE hcarry
        dsimp only at hports
        rw [←wD.1] at hports
        have hlow : (v+1)/10=1 := by
          rcases hw with rfl|rfl|rfl|rfl|rfl
          · have hv := (hports.1 rfl).1; omega
          · have hv := (hports.2.1 rfl).1; omega
          · have hv := (hports.2.2.1 rfl).1; omega
          · have hv := (hports.2.2.2.1 rfl).1; omega
          · have hv := (hports.2.2.2.2 rfl).1; omega
        have hreverse :
            (s+(t+exitCarry G.reverse 0)/10)/10=reversePort w := by
          rcases hw with rfl|rfl|rfl|rfl|rfl
          · simpa [reversePort,N152CarrySeparation.TerminalPrefixProduct.high_cons]
              using (hports.1 rfl).2
          · simpa [reversePort,N152CarrySeparation.TerminalPrefixProduct.high_cons]
              using (hports.2.1 rfl).2
          · simpa [reversePort,N152CarrySeparation.TerminalPrefixProduct.high_cons]
              using (hports.2.2.1 rfl).2
          · simpa [reversePort,N152CarrySeparation.TerminalPrefixProduct.high_cons]
              using (hports.2.2.2.1 rfl).2
          · simpa [reversePort,N152CarrySeparation.TerminalPrefixProduct.high_cons]
              using (hports.2.2.2.2 rfl).2
        have wE : x::y::T=NeutralRunInverse.aligned (s::t::G) 1 0++
            [4+exitCarry (s::t::G) 1] := by
          simpa only [exitCarry,hlow] using wD.2
        rw [aligned_cons] at wE
        simp only [List.cons_append,List.cons.injEq] at wE
        have hx : x=(s+1)%10+(s+(t+exitCarry G.reverse 0)/10)%10 := by
          simpa only [N152CarrySeparation.TerminalPrefixProduct.high_cons] using wE.1
        have wF : y::T=NeutralRunInverse.aligned (t::G) ((s+1)/10) 0++
            [4+exitCarry (t::G) ((s+1)/10)] := by
          simpa only [exitCarry] using wE.2
        rw [aligned_cons] at wF
        simp only [List.cons_append,List.cons.injEq] at wF
        have hy : y=(t+(s+1)/10)%10+(t+exitCarry G.reverse 0)%10 := wF.1
        obtain ⟨e,l,f,g,k,he,hl,hf,hg,hk,hpre,hs,ht⟩ :=
          phase74_seven_cell_middle_preimage P G v s t h74
        have heRules :
            (w=0 → e=1 ∨ e=10) ∧ (w=1 → e=2 ∨ e=11) ∧
            (w=2 → e=2 ∨ e=11) ∧ (w=10 → e=6 ∨ e=15) ∧
            (w=11 → e=7 ∨ e=16) :=
          ⟨fun h => hpre.1 (hports.1 h).1,
           fun h => hpre.2.1 (hports.2.1 h).1,
           fun h => hpre.2.1 (hports.2.2.1 h).1,
           fun h => hpre.2.2.1 (hports.2.2.2.1 h).1,
           fun h => hpre.2.2.2 (hports.2.2.2.2 h).1⟩
        have hc := sixth_six_relaxation w e l f g k (exitCarry G.reverse 0)
          hw heRules hl hf hg hk hG
        dsimp only at hc
        rw [←hs,←ht] at hc
        rw [hx,hy]
        exact hc hreverse

#print axioms literal_closing_prefix1736_sixth
end N228ClosingPrefix173SixthSix
