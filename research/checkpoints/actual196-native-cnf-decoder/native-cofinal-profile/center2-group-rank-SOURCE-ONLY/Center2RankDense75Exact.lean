import Center2RankDense75Part1
import Center2RankDense75Part2
import Center2RankDense75Part3
import Center2RankDense75Part4
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
theorem center2_group_rank_chunk75 : ∀ (a : Fin 1) (z : Fin 11), let i : Fin 223 := ⟨a.val+75,by have := a.isLt; omega⟩; center2GroupCheck i z := by
  intro a z
  have ha : a=0 := Fin.ext (by have := a.isLt; omega)
  subst a
  change center2GroupCheck 75 z
  have hbound := z.isLt
  by_cases hh0 : z.val<3
  · have hh : z.val-0<3 := by omega
    have he : (⟨(z.val-0)+0,by omega⟩ : Fin 11)=z := Fin.ext (by change z.val-0+0=z.val; omega)
    simpa only [he] using (center2_group_rank_chunk75_center0 ⟨z.val-0,hh⟩)
  ·
    by_cases hh3 : z.val<6
    · have hh : z.val-3<3 := by omega
      have he : (⟨(z.val-3)+3,by omega⟩ : Fin 11)=z := Fin.ext (by change z.val-3+3=z.val; omega)
      simpa only [he] using (center2_group_rank_chunk75_center3 ⟨z.val-3,hh⟩)
    ·
      by_cases hh6 : z.val<9
      · have hh : z.val-6<3 := by omega
        have he : (⟨(z.val-6)+6,by omega⟩ : Fin 11)=z := Fin.ext (by change z.val-6+6=z.val; omega)
        simpa only [he] using (center2_group_rank_chunk75_center6 ⟨z.val-6,hh⟩)
      ·
        have hh : z.val-9<2 := by omega
        have he : (⟨(z.val-9)+9,by omega⟩ : Fin 11)=z := Fin.ext (by change z.val-9+9=z.val; omega)
        simpa only [he] using (center2_group_rank_chunk75_center9 ⟨z.val-9,hh⟩)
#print axioms center2_group_rank_chunk75
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
