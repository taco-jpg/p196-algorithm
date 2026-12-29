import CoarseSelectorData
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage
open Agent107.FoldedDFA Agent107.FoldedTransducer FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
def compactRows : Array (Fin 54 × Fin 9) := #[(0,0),(1,1),(2,1),(3,2),(4,2),(4,1),(5,3),(6,4),(7,1),(8,1),(9,1),(10,1),(11,1),(12,1),(13,1),(14,1),(15,1),(16,1),(17,1),(4,5),(18,1),(19,1),(20,5),(21,5),(22,5),(23,5),(24,5),(25,5),(26,5),(27,5),(28,5),(29,1),(30,1),(31,1),(32,1),(33,1),(34,1),(35,1),(36,1),(37,6),(38,1),(6,1),(13,7),(39,1),(27,1),(28,1),(40,1),(26,1),(41,1),(25,1),(42,1),(24,1),(43,1),(23,1),(44,1),(22,1),(45,1),(21,1),(46,1),(20,1),(47,1),(48,1),(17,5),(49,1),(50,5),(46,5),(45,5),(44,5),(43,5),(42,5),(41,5),(40,5),(39,5),(51,5),(37,1),(52,1),(53,1),(30,8),(53,5),(50,1),(51,1),(3,1)]
def compactTr : Array (Array Nat) := #[
#[1,2,2,2,2,3,4,5,5,6,7,8,9,10,11,12,13,14,15],
#[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],
#[2,2,2,2,2,5,5,5,5,16,17,17,17,17,17,18,18,18,18],
#[19,19,19,19,19,19,19,19,19,4,20,18,18,18,18,21,18,18,18],
#[19,19,19,19,19,19,19,19,19,4,18,18,18,18,18,18,18,18,18],
#[5,5,5,5,5,5,5,5,5,5,18,18,18,18,18,18,18,18,18],
#[5,5,5,5,5,5,5,5,5,6,22,23,24,25,26,27,28,29,30],
#[31,32,33,34,35,36,37,38,39,40,41,8,9,10,11,12,13,42,30],
#[31,32,33,34,35,36,37,38,43,40,41,8,9,10,11,12,13,44,45],
#[31,32,33,34,35,36,37,46,43,40,41,8,9,10,11,12,47,44,45],
#[31,32,33,34,35,36,48,46,43,40,41,8,9,10,11,49,47,44,45],
#[31,32,33,34,35,50,48,46,43,40,41,8,9,10,51,49,47,44,45],
#[31,32,33,34,52,50,48,46,43,40,41,8,9,53,51,49,47,44,45],
#[31,32,33,54,52,50,48,46,43,40,41,8,55,53,51,49,47,44,45],
#[31,32,56,54,52,50,48,46,43,40,41,57,55,53,51,49,47,44,45],
#[31,58,56,54,52,50,48,46,43,40,59,57,55,53,51,49,47,44,45],
#[5,5,5,5,5,5,5,5,5,16,17,17,17,17,17,18,18,18,18],
#[2,2,2,2,60,5,5,5,5,17,17,17,17,17,61,18,18,18,18],
#[5,5,5,5,5,5,5,5,5,18,18,18,18,18,18,18,18,18,18],
#[19,19,19,19,19,19,19,19,19,19,62,62,62,62,62,62,62,62,62],
#[5,5,5,5,5,63,5,5,5,18,18,18,18,18,18,18,18,18,18],
#[5,5,5,5,5,5,5,5,5,21,18,18,18,18,18,20,18,18,18],
#[64,65,66,67,68,69,70,71,72,73,22,23,24,25,26,27,28,29,30],
#[64,65,66,67,68,69,70,71,72,73,22,23,24,25,26,27,28,29,30],
#[64,65,66,67,68,69,70,71,72,73,22,23,24,25,26,27,28,29,30],
#[64,65,66,67,68,69,70,71,72,73,22,23,24,25,26,27,28,29,30],
#[64,65,66,67,68,69,70,71,72,73,22,23,24,25,26,27,28,29,30],
#[64,65,66,67,68,69,70,71,72,73,22,23,24,25,26,27,28,29,30],
#[64,65,66,67,68,69,70,71,72,73,22,23,24,25,26,27,28,29,30],
#[64,65,66,67,68,69,70,71,72,73,22,23,24,25,26,27,28,29,30],
#[64,65,66,67,68,69,70,71,72,73,22,23,24,25,26,27,28,29,30],
#[31,32,33,34,35,36,37,38,74,75,41,8,9,10,11,12,13,14,15],
#[31,32,33,34,35,36,37,38,74,76,41,8,9,10,11,12,13,14,45],
#[31,32,33,34,35,36,37,38,43,76,41,8,9,10,11,12,13,44,45],
#[31,32,33,34,35,36,37,46,43,76,41,8,9,10,11,12,47,44,45],
#[31,32,33,34,35,36,48,46,43,76,41,8,9,10,11,49,47,44,45],
#[31,32,33,34,35,50,48,46,43,76,41,8,9,10,51,49,47,44,45],
#[31,32,33,34,52,50,48,46,43,76,41,8,9,53,51,49,47,44,45],
#[31,32,33,54,52,50,48,46,43,76,41,8,55,53,51,49,47,44,45],
#[31,77,66,67,68,69,70,71,72,78,7,23,24,25,26,27,28,29,30],
#[79,58,56,54,52,50,48,46,43,40,41,8,9,10,11,12,13,14,15],
#[31,32,33,34,35,36,37,38,74,40,41,8,9,10,11,12,13,14,45],
#[31,77,66,67,68,69,70,71,72,40,7,23,24,25,26,27,28,29,30],
#[79,58,56,54,52,50,48,46,43,76,59,57,55,53,51,49,47,44,45],
#[79,58,56,54,52,50,48,46,43,80,59,57,55,53,51,49,47,44,45],
#[79,58,56,54,52,50,48,46,43,80,59,57,55,53,51,49,47,44,45],
#[79,58,56,54,52,50,48,46,43,76,59,57,55,53,51,49,47,44,45],
#[79,58,56,54,52,50,48,46,43,80,59,57,55,53,51,49,47,44,45],
#[79,58,56,54,52,50,48,46,43,76,59,57,55,53,51,49,47,44,45],
#[79,58,56,54,52,50,48,46,43,80,59,57,55,53,51,49,47,44,45],
#[79,58,56,54,52,50,48,46,43,76,59,57,55,53,51,49,47,44,45],
#[79,58,56,54,52,50,48,46,43,80,59,57,55,53,51,49,47,44,45],
#[79,58,56,54,52,50,48,46,43,76,59,57,55,53,51,49,47,44,45],
#[79,58,56,54,52,50,48,46,43,80,59,57,55,53,51,49,47,44,45],
#[79,58,56,54,52,50,48,46,43,76,59,57,55,53,51,49,47,44,45],
#[79,58,56,54,52,50,48,46,43,80,59,57,55,53,51,49,47,44,45],
#[79,58,56,54,52,50,48,46,43,76,59,57,55,53,51,49,47,44,45],
#[79,58,56,54,52,50,48,46,43,80,59,57,55,53,51,49,47,44,45],
#[79,58,56,54,52,50,48,46,43,76,59,57,55,53,51,49,47,44,45],
#[79,58,56,54,52,50,48,46,43,80,59,57,55,53,51,49,47,44,45],
#[2,2,2,2,2,5,5,5,5,5,18,18,18,18,18,18,18,18,18],
#[2,2,2,2,60,5,5,5,5,61,18,18,18,18,18,18,18,18,18],
#[19,19,19,19,19,19,19,19,19,62,62,62,62,62,62,62,62,62,62],
#[63,5,5,5,5,81,5,5,5,5,18,18,18,18,18,18,18,18,18],
#[64,65,66,67,68,69,70,71,72,78,22,23,24,25,26,27,28,29,30],
#[64,65,66,67,68,69,70,71,72,78,22,23,24,25,26,27,28,29,30],
#[64,65,66,67,68,69,70,71,72,78,22,23,24,25,26,27,28,29,30],
#[64,65,66,67,68,69,70,71,72,78,22,23,24,25,26,27,28,29,30],
#[64,65,66,67,68,69,70,71,72,78,22,23,24,25,26,27,28,29,30],
#[64,65,66,67,68,69,70,71,72,78,22,23,24,25,26,27,28,29,30],
#[64,65,66,67,68,69,70,71,72,78,22,23,24,25,26,27,28,29,30],
#[64,65,66,67,68,69,70,71,72,78,22,23,24,25,26,27,28,29,30],
#[64,65,66,67,68,69,70,71,72,78,22,23,24,25,26,27,28,29,30],
#[64,65,66,67,68,69,70,71,72,73,22,23,24,25,26,27,28,29,30],
#[31,32,56,54,52,50,48,46,43,76,41,57,55,53,51,49,47,44,45],
#[31,58,56,54,52,50,48,46,43,76,59,57,55,53,51,49,47,44,45],
#[79,58,56,54,52,50,48,46,43,76,59,57,55,53,51,49,47,44,45],
#[31,32,33,34,35,36,37,38,39,78,41,8,9,10,11,12,13,42,30],
#[64,65,66,67,68,69,70,71,72,78,22,23,24,25,26,27,28,29,30],
#[79,58,56,54,52,50,48,46,43,76,59,57,55,53,51,49,47,44,45],
#[79,58,56,54,52,50,48,46,43,80,59,57,55,53,51,49,47,44,45],
#[5,5,5,5,5,5,5,5,5,5,20,18,18,18,18,21,18,18,18]
]
def decodeCompact (a : Fin 82) : Fin 54 × Fin 9 := compactRows[a.val]!
def compact82 : DFA 82 where
  positive := by decide
  step := arrStep (by decide) compactTr 1
  final a c := learner54.final (decodeCompact a).1 c
theorem compact_init : decodeCompact compact82.start = (learner54.start,min2.start) := by decide +kernel
theorem compact_empty : decodeCompact 1 = (1,1) := by decide +kernel
theorem compact_chunk0 : ∀ (a : Fin 10) (q : Fin 19),
    let i : Fin 82 := ⟨a.val+0,by have := a.isLt; omega⟩
    decodeCompact (compact82.step i q.val) =
      (learner54.step (decodeCompact i).1 q.val,min2.step (decodeCompact i).2 q.val) := by decide +kernel
theorem compact_chunk10 : ∀ (a : Fin 10) (q : Fin 19),
    let i : Fin 82 := ⟨a.val+10,by have := a.isLt; omega⟩
    decodeCompact (compact82.step i q.val) =
      (learner54.step (decodeCompact i).1 q.val,min2.step (decodeCompact i).2 q.val) := by decide +kernel
theorem compact_chunk20 : ∀ (a : Fin 10) (q : Fin 19),
    let i : Fin 82 := ⟨a.val+20,by have := a.isLt; omega⟩
    decodeCompact (compact82.step i q.val) =
      (learner54.step (decodeCompact i).1 q.val,min2.step (decodeCompact i).2 q.val) := by decide +kernel
theorem compact_chunk30 : ∀ (a : Fin 10) (q : Fin 19),
    let i : Fin 82 := ⟨a.val+30,by have := a.isLt; omega⟩
    decodeCompact (compact82.step i q.val) =
      (learner54.step (decodeCompact i).1 q.val,min2.step (decodeCompact i).2 q.val) := by decide +kernel
theorem compact_chunk40 : ∀ (a : Fin 10) (q : Fin 19),
    let i : Fin 82 := ⟨a.val+40,by have := a.isLt; omega⟩
    decodeCompact (compact82.step i q.val) =
      (learner54.step (decodeCompact i).1 q.val,min2.step (decodeCompact i).2 q.val) := by decide +kernel
theorem compact_chunk50 : ∀ (a : Fin 10) (q : Fin 19),
    let i : Fin 82 := ⟨a.val+50,by have := a.isLt; omega⟩
    decodeCompact (compact82.step i q.val) =
      (learner54.step (decodeCompact i).1 q.val,min2.step (decodeCompact i).2 q.val) := by decide +kernel
theorem compact_chunk60 : ∀ (a : Fin 10) (q : Fin 19),
    let i : Fin 82 := ⟨a.val+60,by have := a.isLt; omega⟩
    decodeCompact (compact82.step i q.val) =
      (learner54.step (decodeCompact i).1 q.val,min2.step (decodeCompact i).2 q.val) := by decide +kernel
theorem compact_chunk70 : ∀ (a : Fin 10) (q : Fin 19),
    let i : Fin 82 := ⟨a.val+70,by have := a.isLt; omega⟩
    decodeCompact (compact82.step i q.val) =
      (learner54.step (decodeCompact i).1 q.val,min2.step (decodeCompact i).2 q.val) := by decide +kernel
theorem compact_chunk80 : ∀ (a : Fin 2) (q : Fin 19),
    let i : Fin 82 := ⟨a.val+80,by have := a.isLt; omega⟩
    decodeCompact (compact82.step i q.val) =
      (learner54.step (decodeCompact i).1 q.val,min2.step (decodeCompact i).2 q.val) := by decide +kernel
theorem compact_step_small : ∀ (a : Fin 82) (q : Fin 19),
    decodeCompact (compact82.step a q.val) =
      (learner54.step (decodeCompact a).1 q.val,min2.step (decodeCompact a).2 q.val) := by
  intro a q
  have hbound := a.isLt
  by_cases h0 : a.val<10
  · have hh : a.val-0<10 := by omega
    have he : (⟨(a.val-0)+0,by omega⟩ : Fin 82) = a := Fin.ext (by change a.val-0+0=a.val; omega)
    simpa only [he] using (compact_chunk0 ⟨a.val-0,hh⟩ q)
  ·
    by_cases h10 : a.val<20
    · have hh : a.val-10<10 := by omega
      have he : (⟨(a.val-10)+10,by omega⟩ : Fin 82) = a := Fin.ext (by change a.val-10+10=a.val; omega)
      simpa only [he] using (compact_chunk10 ⟨a.val-10,hh⟩ q)
    ·
      by_cases h20 : a.val<30
      · have hh : a.val-20<10 := by omega
        have he : (⟨(a.val-20)+20,by omega⟩ : Fin 82) = a := Fin.ext (by change a.val-20+20=a.val; omega)
        simpa only [he] using (compact_chunk20 ⟨a.val-20,hh⟩ q)
      ·
        by_cases h30 : a.val<40
        · have hh : a.val-30<10 := by omega
          have he : (⟨(a.val-30)+30,by omega⟩ : Fin 82) = a := Fin.ext (by change a.val-30+30=a.val; omega)
          simpa only [he] using (compact_chunk30 ⟨a.val-30,hh⟩ q)
        ·
          by_cases h40 : a.val<50
          · have hh : a.val-40<10 := by omega
            have he : (⟨(a.val-40)+40,by omega⟩ : Fin 82) = a := Fin.ext (by change a.val-40+40=a.val; omega)
            simpa only [he] using (compact_chunk40 ⟨a.val-40,hh⟩ q)
          ·
            by_cases h50 : a.val<60
            · have hh : a.val-50<10 := by omega
              have he : (⟨(a.val-50)+50,by omega⟩ : Fin 82) = a := Fin.ext (by change a.val-50+50=a.val; omega)
              simpa only [he] using (compact_chunk50 ⟨a.val-50,hh⟩ q)
            ·
              by_cases h60 : a.val<70
              · have hh : a.val-60<10 := by omega
                have he : (⟨(a.val-60)+60,by omega⟩ : Fin 82) = a := Fin.ext (by change a.val-60+60=a.val; omega)
                simpa only [he] using (compact_chunk60 ⟨a.val-60,hh⟩ q)
              ·
                by_cases h70 : a.val<80
                · have hh : a.val-70<10 := by omega
                  have he : (⟨(a.val-70)+70,by omega⟩ : Fin 82) = a := Fin.ext (by change a.val-70+70=a.val; omega)
                  simpa only [he] using (compact_chunk70 ⟨a.val-70,hh⟩ q)
                ·
                  have hh : a.val-80<2 := by omega
                  have he : (⟨(a.val-80)+80,by omega⟩ : Fin 82) = a := Fin.ext (by change a.val-80+80=a.val; omega)
                  simpa only [he] using (compact_chunk80 ⟨a.val-80,hh⟩ q)
theorem compact_step_all (a : Fin 82) (q : Nat) :
    decodeCompact (compact82.step a q) =
      (learner54.step (decodeCompact a).1 q,min2.step (decodeCompact a).2 q) := by
  by_cases h : q<19
  · exact compact_step_small a ⟨q,h⟩
  · change decodeCompact (arrStep (by decide : 0<82) compactTr 1 a q) =
      (step54 (decodeCompact a).1 q,arrStep (by decide : 0<9) minTr2 1 (decodeCompact a).2 q)
    simp [arrStep,step54,h,compact_empty]
def compact_base_quotient : SelectorQuotient compact82 learner54 where
  map a := (decodeCompact a).1
  initial := congrArg Prod.fst compact_init
  step a q := congrArg Prod.fst (compact_step_all a q)
  final _ _ := rfl
theorem compact_language (w : Word) : compact82.accepts w ↔ learner54.accepts w :=
  quotient_accepts compact82 learner54 compact_base_quotient w
#print axioms compact_init
#print axioms compact_empty
#print axioms compact_chunk0
#print axioms compact_chunk10
#print axioms compact_chunk20
#print axioms compact_chunk30
#print axioms compact_chunk40
#print axioms compact_chunk50
#print axioms compact_chunk60
#print axioms compact_chunk70
#print axioms compact_chunk80
#print axioms compact_step_small
#print axioms compact_step_all
#print axioms compact_language
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage
