import ProfileSpecialNodes
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedTransducer Agent107.FoldedDFA.Encoding
open NativeVendor NativeEncodingCompleteness Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
def profileCellData : Array (FinalCell (223*4)) := #[(37,0),(37,1),(37,2),(37,3),(37,4),(37,5),(37,6),(37,7),(37,8),(37,9),(41,0),(41,1),(41,2),(41,3),(41,4),(41,6),(41,7),(41,8),(41,9),(65,1),(73,8),(77,0),(85,0),(165,10),(169,5),(173,0),(173,1),(173,3),(173,7),(173,9),(201,7),(201,9),(201,10),(205,0),(217,5),(221,5),(249,0),(26,9),(26,10),(25,0),(25,1),(25,2),(25,3),(25,4),(25,5),(25,6),(25,7),(25,8),(25,9),(25,10),(61,0),(89,0),(89,1),(89,2),(89,3),(89,4),(89,5),(89,6),(89,7),(89,8),(89,9),(89,10),(27,0),(27,1),(27,2),(27,3),(27,4),(27,5),(27,6),(27,7),(27,8),(27,9),(27,10),(113,0),(161,0),(161,1),(161,3),(161,7),(201,1),(201,3),(91,0),(91,1),(91,2),(91,3),(91,4),(91,5),(91,6),(91,7),(91,8),(91,9),(91,10),(26,0),(26,1),(26,2),(26,4),(26,6),(26,7),(161,5),(161,9),(201,5),(26,3),(26,5),(26,8)]
def profileEdgeData : Array (Fin ProfileCells × Fin ProfileNodes × Option Nat × Fin 11) := #[(0,0,none,0),(0,0,none,0),(0,0,none,0),(0,0,none,0),(0,0,none,0),(0,0,none,0),(0,0,none,0),(0,0,none,0),(0,0,none,0),(0,0,none,0),(0,0,none,0),(0,0,none,0),(0,0,none,0),(0,0,none,0),(0,0,none,0),(0,0,none,0),(0,0,none,0),(0,0,none,0),(0,0,none,0),(0,0,none,0),(0,0,none,0),(0,0,none,0),(0,0,none,0),(0,0,none,0),(0,0,none,0),(0,0,none,0),(0,0,none,0),(0,0,none,0),(0,0,none,0),(0,0,none,0),(0,0,none,0),(0,0,none,0),(0,0,none,0),(0,0,none,0),(0,0,none,0),(0,0,none,0),(0,0,none,0),(30,17,none,7),(31,17,none,9),(0,12,none,0),(1,12,none,1),(3,12,none,3),(5,12,none,5),(7,12,none,7),(9,12,none,9),(19,6,none,1),(13,18,none,3),(24,19,none,5),(16,18,none,7),(18,18,none,9),(20,36,none,8),(10,32,none,0),(2,24,none,2),(4,24,none,4),(6,24,none,6),(8,24,none,8),(23,25,none,10),(12,32,none,2),(14,32,none,4),(15,32,none,6),(17,32,none,8),(32,33,none,10),(25,13,none,0),(26,13,none,1),(27,13,none,3),(34,14,none,5),(28,13,none,7),(29,13,none,9),(11,20,none,1),(13,20,none,3),(35,22,none,5),(16,20,none,7),(18,20,none,9),(36,34,none,0),(32,54,none,10),(21,30,some 9,0),(21,30,some 13,0),(33,54,some 12,0),(22,31,some 10,0),(22,31,some 14,0),(10,47,none,0),(2,44,none,2),(4,44,none,4),(6,44,none,6),(8,44,none,8),(23,45,none,10),(12,47,none,2),(14,47,none,4),(15,47,none,6),(17,47,none,8),(32,48,none,10),(74,11,none,0),(75,11,none,1),(76,11,none,3),(77,11,none,7),(78,17,none,1),(79,17,none,3),(73,30,some 17,0),(50,54,some 16,0),(51,31,some 18,0),(97,11,none,5),(98,11,none,9),(99,17,none,5)]
def profileCell (i : Fin ProfileCells) := profileCellData[i.val]!
def profileEdge (i : Fin ProfileCells) := profileEdgeData[i.val]!
def profileNext (i : Fin ProfileCells) := (profileEdge i).1
def profileTermNode (i : Fin ProfileCells) := (profileEdge i).2.1
def profileExtra (i : Fin ProfileCells) := (profileEdge i).2.2.1
def profileSlot (i : Fin ProfileCells) := (profileEdge i).2.2.2
def profilePathCheck (i : Fin ProfileCells) : Prop := allowed profile226 (profileCell i)=false ∨
  ((profileNext i).val<i.val ∧ profileMarked (profileTermNode i)=true ∧
    (profileNode (profileTermNode i)).2.1=(profileCell i).1 ∧
    FinishRow.mk (profileExtra i) (profileSlot i).val ∈ finishRows (profileNode (profileTermNode i)).1.val (profileCell i).2.val ∧
    (profile226.run (profileNode (profileTermNode i)).2.2 (profileExtra i).toList,profileSlot i)=profileCell (profileNext i))
instance decProfilePathCheck (i : Fin ProfileCells) : Decidable (profilePathCheck i) := inferInstanceAs (Decidable (allowed profile226 (profileCell i)=false ∨
  ((profileNext i).val<i.val ∧ profileMarked (profileTermNode i)=true ∧
    (profileNode (profileTermNode i)).2.1=(profileCell i).1 ∧
    FinishRow.mk (profileExtra i) (profileSlot i).val ∈ finishRows (profileNode (profileTermNode i)).1.val (profileCell i).2.val ∧
    (profile226.run (profileNode (profileTermNode i)).2.2 (profileExtra i).toList,profileSlot i)=profileCell (profileNext i))))
theorem profile_path_cert_chunk0 : ∀ (a : Fin 15) , let i : Fin 103 := ⟨a.val+0,by have := a.isLt; omega⟩; profilePathCheck i := by decide +kernel
#print axioms profile_path_cert_chunk0
theorem profile_path_cert_chunk15 : ∀ (a : Fin 15) , let i : Fin 103 := ⟨a.val+15,by have := a.isLt; omega⟩; profilePathCheck i := by decide +kernel
#print axioms profile_path_cert_chunk15
theorem profile_path_cert_chunk30 : ∀ (a : Fin 15) , let i : Fin 103 := ⟨a.val+30,by have := a.isLt; omega⟩; profilePathCheck i := by decide +kernel
#print axioms profile_path_cert_chunk30
theorem profile_path_cert_chunk45 : ∀ (a : Fin 15) , let i : Fin 103 := ⟨a.val+45,by have := a.isLt; omega⟩; profilePathCheck i := by decide +kernel
#print axioms profile_path_cert_chunk45
theorem profile_path_cert_chunk60 : ∀ (a : Fin 15) , let i : Fin 103 := ⟨a.val+60,by have := a.isLt; omega⟩; profilePathCheck i := by decide +kernel
#print axioms profile_path_cert_chunk60
theorem profile_path_cert_chunk75 : ∀ (a : Fin 15) , let i : Fin 103 := ⟨a.val+75,by have := a.isLt; omega⟩; profilePathCheck i := by decide +kernel
#print axioms profile_path_cert_chunk75
theorem profile_path_cert_chunk90 : ∀ (a : Fin 13) , let i : Fin 103 := ⟨a.val+90,by have := a.isLt; omega⟩; profilePathCheck i := by decide +kernel
#print axioms profile_path_cert_chunk90
theorem profile_path_cert : ∀ (i : Fin 103) , profilePathCheck i := by
  intro i 
  have hbound := i.isLt
  by_cases hh0 : i.val<15
  · have hh : i.val-0<15 := by omega
    have he : (⟨(i.val-0)+0,by omega⟩ : Fin 103)=i := Fin.ext (by change i.val-0+0=i.val; omega)
    simpa only [he] using (profile_path_cert_chunk0 ⟨i.val-0,hh⟩ )
  ·
    by_cases hh15 : i.val<30
    · have hh : i.val-15<15 := by omega
      have he : (⟨(i.val-15)+15,by omega⟩ : Fin 103)=i := Fin.ext (by change i.val-15+15=i.val; omega)
      simpa only [he] using (profile_path_cert_chunk15 ⟨i.val-15,hh⟩ )
    ·
      by_cases hh30 : i.val<45
      · have hh : i.val-30<15 := by omega
        have he : (⟨(i.val-30)+30,by omega⟩ : Fin 103)=i := Fin.ext (by change i.val-30+30=i.val; omega)
        simpa only [he] using (profile_path_cert_chunk30 ⟨i.val-30,hh⟩ )
      ·
        by_cases hh45 : i.val<60
        · have hh : i.val-45<15 := by omega
          have he : (⟨(i.val-45)+45,by omega⟩ : Fin 103)=i := Fin.ext (by change i.val-45+45=i.val; omega)
          simpa only [he] using (profile_path_cert_chunk45 ⟨i.val-45,hh⟩ )
        ·
          by_cases hh60 : i.val<75
          · have hh : i.val-60<15 := by omega
            have he : (⟨(i.val-60)+60,by omega⟩ : Fin 103)=i := Fin.ext (by change i.val-60+60=i.val; omega)
            simpa only [he] using (profile_path_cert_chunk60 ⟨i.val-60,hh⟩ )
          ·
            by_cases hh75 : i.val<90
            · have hh : i.val-75<15 := by omega
              have he : (⟨(i.val-75)+75,by omega⟩ : Fin 103)=i := Fin.ext (by change i.val-75+75=i.val; omega)
              simpa only [he] using (profile_path_cert_chunk75 ⟨i.val-75,hh⟩ )
            ·
              have hh : i.val-90<13 := by omega
              have he : (⟨(i.val-90)+90,by omega⟩ : Fin 103)=i := Fin.ext (by change i.val-90+90=i.val; omega)
              simpa only [he] using (profile_path_cert_chunk90 ⟨i.val-90,hh⟩ )
#print axioms profile_path_cert
theorem profile_path_bad (i : Fin ProfileCells) : CofinalBad profile226 (profileCell i) := by
  have H : ∀ n : Nat, ∀ a : Fin ProfileCells, a.val=n → CofinalBad profile226 (profileCell a) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro a he
      rcases profile_path_cert a with hb|⟨hl,hm,hin,hfin,hout⟩
      · exact CofinalBad.denied hb
      · have hco := cofinal_terminal profile226 (profileNode (profileTermNode a))
          (profile_node_cofinal (profileTermNode a) hm) (profileCell a).2
          ⟨profileExtra a,(profileSlot a).val⟩ hfin (profileSlot a).isLt
        change CofinalLink profile226 ((profileNode (profileTermNode a)).2.1,(profileCell a).2)
          (profile226.run (profileNode (profileTermNode a)).2.2 (profileExtra a).toList,profileSlot a) at hco
        rw [hin,hout] at hco
        exact CofinalBad.prior hco (ih _ (by omega) _ rfl)
  exact H i.val i rfl
#print axioms profile_path_bad
def profileSpecial25 : Array (Fin ProfileCells) := #[39,40,41,42,43,44,45,46,47,48,49]
theorem profile_special25_cell (z : Fin 11) : profileCell profileSpecial25[z.val]! = (25,z) := by revert z; decide +kernel
#print axioms profile_special25_cell
theorem profile_special25_bad (z : Fin 11) : CofinalBad profile226 (25,z) := by rw [←profile_special25_cell z]; exact profile_path_bad _
#print axioms profile_special25_bad
def profileSpecial26 : Array (Fin ProfileCells) := #[91,92,93,100,94,101,95,96,102,37,38]
theorem profile_special26_cell (z : Fin 11) : profileCell profileSpecial26[z.val]! = (26,z) := by revert z; decide +kernel
#print axioms profile_special26_cell
theorem profile_special26_bad (z : Fin 11) : CofinalBad profile226 (26,z) := by rw [←profile_special26_cell z]; exact profile_path_bad _
#print axioms profile_special26_bad
def profileSpecial27 : Array (Fin ProfileCells) := #[62,63,64,65,66,67,68,69,70,71,72]
theorem profile_special27_cell (z : Fin 11) : profileCell profileSpecial27[z.val]! = (27,z) := by revert z; decide +kernel
#print axioms profile_special27_cell
theorem profile_special27_bad (z : Fin 11) : CofinalBad profile226 (27,z) := by rw [←profile_special27_cell z]; exact profile_path_bad _
#print axioms profile_special27_bad
def profileSpecial89 : Array (Fin ProfileCells) := #[51,52,53,54,55,56,57,58,59,60,61]
theorem profile_special89_cell (z : Fin 11) : profileCell profileSpecial89[z.val]! = (89,z) := by revert z; decide +kernel
#print axioms profile_special89_cell
theorem profile_special89_bad (z : Fin 11) : CofinalBad profile226 (89,z) := by rw [←profile_special89_cell z]; exact profile_path_bad _
#print axioms profile_special89_bad
def profileSpecial91 : Array (Fin ProfileCells) := #[80,81,82,83,84,85,86,87,88,89,90]
theorem profile_special91_cell (z : Fin 11) : profileCell profileSpecial91[z.val]! = (91,z) := by revert z; decide +kernel
#print axioms profile_special91_cell
theorem profile_special91_bad (z : Fin 11) : CofinalBad profile226 (91,z) := by rw [←profile_special91_cell z]; exact profile_path_bad _
#print axioms profile_special91_bad
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
