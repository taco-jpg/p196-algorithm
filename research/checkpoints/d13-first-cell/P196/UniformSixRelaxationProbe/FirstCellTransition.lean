import P196.N76PhysicalBridge.Transitions

/-! First-J-cell transition when the actual outer growth is one.
The accepted interior formula requires growth ≤ i and therefore excludes i=0.
This boundary formula retains the last coefficient of the actual outer band
and the actual reverse-normalization carry entering that band. -/
namespace UniformSixRelaxationProbe.FirstCellTransition
open Agent120.Neutral MovingWall N76AssemblyMod11 LatticeBand N76PhysicalBridge

set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem raw_first_cell (E : MWEdge)
    (hg : mwGam 10 E.B E.U E.J E.V E.C=1)
    (hU : 0<E.U.length) (hJ : 0<E.J.length) :
    (mwNextJ 10 E.B E.U E.J E.V E.C)[E.U.length]? =
      some (lowDigit E 0+
        (E.U.getD (E.U.length-1) 0+highCarry E 0)%10) := by
  have hYL : (mwYU 10 E.B E.U).length=E.U.length := length_mwYU
  have hX : (mwXUb1 10 E.B E.U E.J E.V E.C).reverse.length=E.U.length := by
    simp only [mwXUb1,List.length_reverse,norm_length]
  have hA : ((mwYUb 10 E.B E.U E.J E.V E.C).take 1).reverse.length=1 := by
    simp only [List.length_reverse,List.length_take,length_mwYUb]
    omega
  have hlast : (mwXUb1 10 E.B E.U E.J E.V E.C).reverse[E.U.length-1]? =
      some ((E.U.getD (E.U.length-1) 0+highCarry E 0)%10) := by
    have hr := reverse_norm_digit_option E.U (mweJb 10 E.B E.U E.J E.V E.C)
      (E.U.length-1) (by omega)
    have hi : E.U.length-1+1=E.U.length := by omega
    simp only [hi,List.drop_length,List.reverse_nil,norm_nil] at hr
    simpa only [mwXUb1,highCarry,List.drop_zero,mweJb] using hr
  have hlo : (mwYU 10 E.B E.U++mwMlo 10 E.B E.U E.J E.V)[E.U.length]? =
      some (lowDigit E 0) := by
    unfold mwMlo
    rw [List.getElem?_append_right (by omega),hYL,Nat.sub_self]
    rw [List.getElem?_append_left (by simp only [mwDJ,norm_length]; exact hJ)]
    exact lowDigit_option E 0 hJ

  have hhi : (((mwYUb 10 E.B E.U E.J E.V E.C).take 1).reverse++
      ((mwMhi 10 E.B E.U E.J E.V E.C).reverse++
       ((mwYVb 10 E.B E.U E.J E.V E.C).drop 1).reverse))[E.U.length]? =
      some ((E.U.getD (E.U.length-1) 0+highCarry E 0)%10) := by
    unfold mwMhi
    rw [List.reverse_append,List.append_assoc]
    rw [List.getElem?_append_right (by omega),hA]
    rw [List.getElem?_append_left (by rw [hX]; omega)]
    exact hlast
  unfold mwNextJ
  rw [hg,List.getElem?_zipWith,hlo,hhi]

theorem checked_first_cell {E : MWEdge} (h : mwedgeOK 10 E=true)
    (hg : mwGam 10 E.B E.U E.J E.V E.C=1)
    (hp : E.pJL=1) (hU : E.U2.length=E.U.length)
    (hJ : 0<E.J.length) (hJ2 : 0<E.J2.length) :
    E.J2.getD 0 0 = lowDigit E 0+
      (E.U.getD (E.U.length-1) 0+highCarry E 0)%10 := by
  have hpos : 0<E.U.length := List.length_pos_iff.mpr (mwedgeOK_sound h).1.neU
  have hr := raw_first_cell E hg hpos hJ
  have he := (mwedgeOK_sound h).2.2.2.2.2.1
  rw [he,hp] at hr
  simp only [rp,List.append_nil] at hr
  rw [List.getElem?_append_right (by omega),hU,Nat.sub_self] at hr
  rw [List.getElem?_append_left hJ2] at hr
  exact congrArg (fun z => z.getD 0) hr

#print axioms raw_first_cell
#print axioms checked_first_cell
end UniformSixRelaxationProbe.FirstCellTransition
