import Head12Layer3
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedTransducer Agent107.FoldedDFA.Encoding NativeVendor FinitePrefixCertificate
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 8000000

def accessWords : Array (List Nat) := #[[],[0],[1],[7],[12],[1, 10],[1, 12],[7, 9],[7, 11],[7, 14],[7, 16],[12, 1],[1, 12, 4],[1, 12, 6],[7, 11, 12],[7, 11, 17],[7, 16, 2],[7, 16, 7],[7, 16, 9],[12, 1, 8],[12, 1, 17],[1, 12, 4, 4],[1, 12, 4, 7],[1, 12, 6, 17],[7, 11, 12, 11],[7, 11, 12, 15],[7, 11, 17, 1],[7, 11, 17, 5],[7, 16, 2, 9],[7, 16, 7, 1],[7, 16, 7, 6],[12, 1, 8, 6],[12, 1, 8, 15],[1, 12, 4, 4, 14],[1, 12, 4, 4, 17],[1, 12, 4, 7, 7],[1, 12, 6, 17, 1],[7, 11, 17, 1, 3],[7, 11, 17, 1, 7],[7, 11, 17, 5, 13],[7, 11, 17, 5, 17],[12, 1, 8, 6, 8],[1, 12, 4, 4, 14, 14],[1, 12, 4, 4, 14, 16],[1, 12, 4, 4, 17, 6],[1, 12, 4, 7, 7, 2],[1, 12, 4, 7, 7, 4],[12, 1, 8, 6, 8, 1],[12, 1, 8, 6, 8, 10],[1, 12, 4, 4, 14, 16, 16],[1, 12, 4, 4, 17, 6, 12],[1, 12, 4, 4, 17, 6, 14],[1, 12, 4, 7, 7, 2, 2],[12, 1, 8, 6, 8, 1, 3],[1, 12, 4, 4, 14, 16, 16, 11]]
/-- Seventeen explicitly selected empty/one-letter probes suffice. -/
def shortTests : List (Option Nat × Nat) := [(none,0),(some 9,6),(some 4,10),(none,7),(some 8,0),(some 1,8),(some 17,2),(some 4,1),(some 14,1),(none,9),(none,4),(some 10,0),(some 14,5),(some 4,5),(some 9,10),(some 1,10),(some 12,0)]
def probeBit (a : Fin 55) (p : Option Nat × Nat) : Bool :=
  match p.1 with
  | none => min3.final a (slotCenter p.2)
  | some q => min3.final (min3.step a q) (slotCenter p.2)
def shortSignature (a : Fin 55) : List Bool := shortTests.map (probeBit a)
def shortCode (a : Fin 55) : Nat :=
  (shortSignature a).foldl (fun x b => 2*x + if b then 1 else 0) 0
def codeTable : Array Nat := #[122879,131071,122847,98139,96217,0,112061,88650,1297,23114,112053,4096,20480,1024,75153,114167,42261,114623,107957,103556,70784,4,46517,130559,112573,1025,63421,272,42421,33044,47037,37892,5120,1040,112117,129021,34197,131007,9489,114687,74881,131039,4104,1152,9621,63485,98271,55261,22489,74897,129023,98011,62901,128989,9617]
theorem min3_reachable (a : Fin 55) : min3.run min3.start accessWords[a.val]! = a := by
  have H : ∀ i : Fin 55, min3.run min3.start accessWords[i.val]! = i := by decide +kernel
  exact H a
theorem code_chunk0 : ∀ a : Fin 8,
    let i : Fin 55 := ⟨a.val+0,by have := a.isLt; omega⟩
    shortCode i = codeTable[i.val]! := by decide +kernel
theorem code_chunk8 : ∀ a : Fin 8,
    let i : Fin 55 := ⟨a.val+8,by have := a.isLt; omega⟩
    shortCode i = codeTable[i.val]! := by decide +kernel
theorem code_chunk16 : ∀ a : Fin 8,
    let i : Fin 55 := ⟨a.val+16,by have := a.isLt; omega⟩
    shortCode i = codeTable[i.val]! := by decide +kernel
theorem code_chunk24 : ∀ a : Fin 8,
    let i : Fin 55 := ⟨a.val+24,by have := a.isLt; omega⟩
    shortCode i = codeTable[i.val]! := by decide +kernel
theorem code_chunk32 : ∀ a : Fin 8,
    let i : Fin 55 := ⟨a.val+32,by have := a.isLt; omega⟩
    shortCode i = codeTable[i.val]! := by decide +kernel
theorem code_chunk40 : ∀ a : Fin 8,
    let i : Fin 55 := ⟨a.val+40,by have := a.isLt; omega⟩
    shortCode i = codeTable[i.val]! := by decide +kernel
theorem code_chunk48 : ∀ a : Fin 7,
    let i : Fin 55 := ⟨a.val+48,by have := a.isLt; omega⟩
    shortCode i = codeTable[i.val]! := by decide +kernel
theorem shortCode_exact (a : Fin 55) : shortCode a = codeTable[a.val]! := by
  have ha := a.isLt
  by_cases h0 : a.val<8
  · have hh : a.val-0<8 := by omega
    have he : (⟨a.val-0+0,by omega⟩ : Fin 55) = a := Fin.ext (by change a.val-0+0=a.val; omega)
    simpa only [he] using code_chunk0 ⟨a.val-0,hh⟩
  ·
    by_cases h8 : a.val<16
    · have hh : a.val-8<8 := by omega
      have he : (⟨a.val-8+8,by omega⟩ : Fin 55) = a := Fin.ext (by change a.val-8+8=a.val; omega)
      have hv : a.val-8+8=a.val := by omega
      simpa only [he,hv] using code_chunk8 ⟨a.val-8,hh⟩
    ·
      by_cases h16 : a.val<24
      · have hh : a.val-16<8 := by omega
        have he : (⟨a.val-16+16,by omega⟩ : Fin 55) = a := Fin.ext (by change a.val-16+16=a.val; omega)
        have hv : a.val-16+16=a.val := by omega
        simpa only [he,hv] using code_chunk16 ⟨a.val-16,hh⟩
      ·
        by_cases h24 : a.val<32
        · have hh : a.val-24<8 := by omega
          have he : (⟨a.val-24+24,by omega⟩ : Fin 55) = a := Fin.ext (by change a.val-24+24=a.val; omega)
          have hv : a.val-24+24=a.val := by omega
          simpa only [he,hv] using code_chunk24 ⟨a.val-24,hh⟩
        ·
          by_cases h32 : a.val<40
          · have hh : a.val-32<8 := by omega
            have he : (⟨a.val-32+32,by omega⟩ : Fin 55) = a := Fin.ext (by change a.val-32+32=a.val; omega)
            have hv : a.val-32+32=a.val := by omega
            simpa only [he,hv] using code_chunk32 ⟨a.val-32,hh⟩
          ·
            by_cases h40 : a.val<48
            · have hh : a.val-40<8 := by omega
              have he : (⟨a.val-40+40,by omega⟩ : Fin 55) = a := Fin.ext (by change a.val-40+40=a.val; omega)
              have hv : a.val-40+40=a.val := by omega
              simpa only [he,hv] using code_chunk40 ⟨a.val-40,hh⟩
            ·
              have hh : a.val-48<7 := by omega
              have he : (⟨a.val-48+48,by omega⟩ : Fin 55) = a := Fin.ext (by change a.val-48+48=a.val; omega)
              have hv : a.val-48+48=a.val := by omega
              simpa only [he,hv] using code_chunk48 ⟨a.val-48,hh⟩
theorem codeTable_injective : ∀ a b : Fin 55, codeTable[a.val]! = codeTable[b.val]! → a=b := by decide +kernel
theorem shortCode_injective (a b : Fin 55) (h : shortCode a = shortCode b) : a=b := by
  rw [shortCode_exact,shortCode_exact] at h
  exact codeTable_injective a b h
theorem min3_short_residual_injective (a b : Fin 55)
    (h0 : ∀ c, min3.final a c = min3.final b c)
    (h1 : ∀ q c, min3.final (min3.step a q) c = min3.final (min3.step b q) c) : a=b := by
  apply shortCode_injective
  have hf : probeBit a = probeBit b := by
    funext p
    rcases p with ⟨q,z⟩
    cases q with
    | none => exact h0 _
    | some q => exact h1 q _
  unfold shortCode shortSignature
  rw [hf]
/-- Minimal state count of this exact selector language, not of a 196 certificate. -/
theorem min3_state_minimal {N : Nat} (M : DFA N)
    (H : ∀ w, M.accepts w ↔ min3.accepts w) : 55 ≤ N := by
  let f : Fin 55 → Fin N := fun a => M.run M.start accessWords[a.val]!
  apply fin_injective_le 55 N f
  intro a b he
  have hf (a : Fin 55) (tail : List Nat) (c : Option Nat) :
      min3.accepts ⟨accessWords[a.val]! ++ tail,c⟩ ↔
      min3.final (min3.run a tail) c = true := by
    unfold DFA.accepts
    change min3.final (min3.run min3.start (accessWords[a.val]!++tail)) c = true ↔ _
    rw [DFA.run_append,min3_reachable]
  have hm (a : Fin 55) (tail : List Nat) (c : Option Nat) :
      M.accepts ⟨accessWords[a.val]! ++ tail,c⟩ ↔ M.final (M.run (f a) tail) c = true := by
    unfold DFA.accepts
    change M.final (M.run M.start (accessWords[a.val]!++tail)) c = true ↔ _
    rw [DFA.run_append]
  have hrun (tail : List Nat) (c : Option Nat) :
      min3.final (min3.run a tail) c = min3.final (min3.run b tail) c := by
    apply Bool.eq_iff_iff.mpr
    rw [←hf a tail c,←hf b tail c,←H ⟨accessWords[a.val]!++tail,c⟩,←H ⟨accessWords[b.val]!++tail,c⟩,hm a tail c,hm b tail c,he]
  apply min3_short_residual_injective
  · intro c
    exact hrun [] c
  · intro q c
    exact hrun [q] c
#print axioms min3_state_minimal
#print axioms min3_reachable
#print axioms shortCode_exact
#print axioms codeTable_injective
#print axioms shortCode_injective
#print axioms min3_short_residual_injective
#print axioms code_chunk0
#print axioms code_chunk8
#print axioms code_chunk16
#print axioms code_chunk24
#print axioms code_chunk32
#print axioms code_chunk40
#print axioms code_chunk48
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
