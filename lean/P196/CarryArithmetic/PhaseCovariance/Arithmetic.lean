import P196.BulkCarryArithmetic.LinearCharges.Congruence

/-! Exact elimination of the seven source equations for phase-dependent
scalar carry corrections. The modulus is arbitrary; no coprimality or
finite modulus cap is assumed. -/

namespace PaperPhaseCarryCovariance

open PaperBulkLinearCharges

private theorem congr_normalize {M x y z w : Int} (h : Cong M x y)
    (hx : x = z) (hy : y = w) : Cong M z w := by
  rwa [←hx, ←hy]

theorem seven_equations_modulus_divides99 (M b0 b1 b2 b3 b4 a : Int)
    (h0 : Cong M b0 1)
    (h01 : Cong M (11 * (b1-b0)) 0)
    (h12 : Cong M (2 * (b2-b1)) 0)
    (h23 : Cong M (11 * (b3-b2)) 0)
    (h34 : Cong M (2 * (b4-b3)) 0)
    (hperiod : Cong M ((10^47+1)*b1 - 11*10^47*b0) 0)
    (ha : Cong M (11*10^5*(b3-b2) + 10^4*a) 0)
    (hlast : Cong M (-79*10^4*b4 - 2*10^5*b3 - 2*10^4*a) 0) : M ∣ 99 := by
  have hp4 : (10 : Int)^4 = 10000 := by decide +kernel
  have hp5 : (10 : Int)^5 = 100000 := by decide +kernel
  have hp47 : (10 : Int)^47 = 100000000000000000000000000000000000000000000000 := by
    decide +kernel
  rw [hp4, hp5] at ha hlast
  rw [hp47] at hperiod
  have hcarry : Cong M (10000*a) 0 :=
    congr_normalize (ha.sub (h23.mul_left 100000)) (by omega) (by omega)
  have hsmall3 : Cong M (1980000*b3) 0 :=
    congr_normalize (((hlast.add (hcarry.mul_left 2)).mul_left (-2)).sub
      (h34.mul_left 790000)) (by omega) (by omega)
  have hchain : Cong M (22*(b3-b0)) 0 :=
    congr_normalize (((h01.mul_left 2).add (h12.mul_left 11)).add
      (h23.mul_left 2)) (by omega) (by omega)
  have hsmall0 : Cong M (1980000*b0) 0 :=
    congr_normalize (hsmall3.sub (hchain.mul_left 90000)) (by omega) (by omega)
  have hsmall : Cong M 1980000 0 :=
    congr_normalize ((h0.mul_left 1980000).symm.trans hsmall0) (by omega) rfl
  have hlarge0 : Cong M (10999999999999999999999999999999999999999999999989*b0) 0 :=
    congr_normalize ((h01.mul_left 100000000000000000000000000000000000000000000001).sub
      (hperiod.mul_left 11)) (by omega) (by omega)
  have hlarge : Cong M 10999999999999999999999999999999999999999999999989 0 :=
    congr_normalize ((h0.mul_left 10999999999999999999999999999999999999999999999989).symm.trans
      hlarge0) (by omega) rfl
  have h99 : Cong M 99 0 :=
    congr_normalize ((hsmall.mul_left 50000000000000000000000000000000000000000000).add
      (hlarge.mul_left (-9))) (by decide +kernel) (by decide +kernel)
  exact (cong_zero_iff M 99).mp h99

end PaperPhaseCarryCovariance
