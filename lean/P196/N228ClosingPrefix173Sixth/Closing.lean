import P196.N228ClosingPrefix173Sixth.Middle

namespace N228ClosingPrefix173Sixth
open N152CarrySeparation NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N228ClosingPrefix N228ClosingPrefix173 N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

private theorem odd_tail_outputs (e f g w x y : Nat) (F T : List Nat)
    (bD : bounded (e::f::g::F))
    (hcarry : exitCarry (e::f::g::F).reverse 0=0)
    (wD : w::x::y::T=NeutralRunInverse.aligned (e::f::g::F) 1 0++
      [4+exitCarry (e::f::g::F) 1])
    (hw : w=13 ∨ w=15) (hx : 5≤x) :
    ∃ h, h≤1 ∧ (w=13 → e=6) ∧ (w=15 → e=7) ∧
      2≤f ∧ f≤9 ∧ (f+(g+h)/10)/10=0 ∧
      x=f%10+(f+(g+h)/10)%10 ∧
      y=g%10+(g+h)%10 := by
  have be : e≤18 := bD e (by simp)
  have bf : f≤18 := bD f (by simp)
  have bg : g≤18 := bD g (by simp)
  have bE : bounded (f::g::F) := fun z hz => bD z (by simp [hz])
  have bF : bounded F := fun z hz => bD z (by simp [hz])
  have hE := exit_bound (f::g::F).reverse 0 (by decide)
    (by intro z hz; exact bE z (List.mem_reverse.mp hz))
  have hF := exit_bound F.reverse 0 (by decide)
    (by intro z hz; exact bF z (List.mem_reverse.mp hz))
  rw [N152CarrySeparation.TerminalPrefixProduct.high_cons] at hcarry
  rw [aligned_cons] at wD
  simp only [List.cons_append,List.cons.injEq] at wD
  have hp := fourth_ports_checked ⟨e,by omega⟩
    ⟨exitCarry (f::g::F).reverse 0,by omega⟩ hcarry
  dsimp only at hp
  rw [←wD.1] at hp
  have he : (e=6 ∨ e=7) ∧ exitCarry (f::g::F).reverse 0=0 := by
    rcases hw with hw|hw
    · obtain ⟨he,hport⟩ := hp.1 hw
      exact ⟨Or.inl he,hport⟩
    · obtain ⟨he,hport⟩ := hp.2 hw
      exact ⟨Or.inr he,hport⟩
  have hlow : (e+1)/10=0 := by rcases he.1 with he|he <;> omega
  have wE : x::y::T=NeutralRunInverse.aligned (f::g::F) 0 0++
      [4+exitCarry (f::g::F) 0] := by
    simpa only [exitCarry,hlow] using wD.2
  have hc := he.2
  rw [N152CarrySeparation.TerminalPrefixProduct.high_cons,
    N152CarrySeparation.TerminalPrefixProduct.high_cons] at hc
  have hf9 : f≤9 := by omega
  have hlf : f/10=0 := by omega
  rw [aligned_cons] at wE
  simp only [List.cons_append,List.cons.injEq] at wE
  have hxform : x=f%10+(f+(g+exitCarry F.reverse 0)/10)%10 := by
    simpa only [N152CarrySeparation.TerminalPrefixProduct.high_cons,
      Nat.add_zero] using wE.1
  have wF : y::T=NeutralRunInverse.aligned (g::F) 0 0++
      [4+exitCarry (g::F) 0] := by
    simpa only [exitCarry,Nat.add_zero,hlf] using wE.2
  rw [aligned_cons] at wF
  simp only [List.cons_append,List.cons.injEq] at wF
  have hyform : y=g%10+(g+exitCarry F.reverse 0)%10 := by
    simpa only [Nat.add_zero] using wF.1
  have hf2 : 2≤f := by omega
  exact ⟨exitCarry F.reverse 0,hF,fun h => (hp.1 h).1,
    fun h => (hp.2 h).1,hf2,hf9,hc,hxform,hyform⟩

/-- Correlated sixth-cell restrictions from the same two actual incoming
    edges. Width at least7 is explicit; the arbitrary suffix is retained. -/
theorem literal_closing_prefix1731_sixth (P Z T : List Nat) (w x y : Nat)
    (h74 : Accept closingEven P Z)
    (h75 : Accept closingOdd Z (17::3::1::w::x::y::T))
    (hlen : 7≤Z.length) (hw : w=13 ∨ w=15) (hx : 5≤x) :
    (w=13 → (x%2=0 → x≤y+2) ∧ (x%2=1 → y≤x ∨ y=9)) ∧
    (w=15 → (x%2=0 → x≤y+4) ∧ (x%2=1 → y+2≤x ∨ y=9)) := by
  obtain ⟨D,rfl,bD,hcarry,wD⟩ :=
    literal_closing_prefix1731_cut P Z (w::x::y::T) h74 h75
  cases D with
  | nil => simp at hlen
  | cons e E =>
    cases E with
    | nil => simp at hlen
    | cons f F =>
      cases F with
      | nil => simp at hlen
      | cons g G =>
        have bf : f≤18 := bD f (by simp)
        have bg : g≤18 := bD g (by simp)
        obtain ⟨h,hh,he13,he15,hf2,hf9,hc,hxform,hyform⟩ :=
          odd_tail_outputs e f g w x y G T bD hcarry wD hw hx
        have hmiddle := phase74_prefix681110_middle_bounds P G e f g h74 hf2 hf9
        have hout := output_checked ⟨f,by omega⟩ ⟨g,by omega⟩
          ⟨h,by omega⟩ hf2 hf9 hc
        dsimp only at hout
        rw [←hxform,←hyform] at hout
        exact ⟨fun hw13 => hout.1 (hmiddle.1 (he13 hw13)),
          fun hw15 => hout.2 (hmiddle.2 (he15 hw15))⟩

#print axioms literal_closing_prefix1731_sixth
end N228ClosingPrefix173Sixth
