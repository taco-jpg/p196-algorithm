import P196.CarryArithmetic.PhysicalModulo101.Clock
import P196.CarryArithmetic.PhysicalModulo101.Repeated

/-! Two consecutive physical rooted epochs. The second checksum uses
the actual shifted orbit, including its derived thirty-column growth. -/

namespace PaperPhysical101

open Agent120.Neutral PaperBulkLinearCharges

theorem orbitValue_shift (n s t : Nat) :
    orbitValue (orbit 10 n s) t=orbitValue n (s+t) :=
  congrArg (fun N=>value 10 (pairword N)) (orbit_add 10 n s t).symm

theorem rooted_clock_shift (n : Nat) (hc : RootedClock n 240) :
    RootedClock (orbit 10 n 120) 120 := by
  intro t ht
  have hh:=hc (120+t) (by omega)
  have hm : (120+t)%4=t%4 := by omega
  simpa only [orbit_add,hm] using hh

theorem epoch_240_width (n : Nat) (hn : 0<n) (hc : RootedClock n 240) :
    orbitWidth n 240=width n+60 := by
  have h0:=(epoch_120 n hn (fun t ht=>hc t (by omega))).1
  have h1:=(epoch_120 (orbit 10 n 120) (positive_orbit n hn 120) (rooted_clock_shift n hc)).1
  change width (orbit 10 (orbit 10 n 120) 120)=orbitWidth n 120+30 at h1
  rw [←orbit_add,h0] at h1
  simpa only [Nat.add_assoc] using h1

private theorem neg_difference (p a b : Int) : -p*(a-b)=p*(b-a) := by
  rw [Int.neg_mul,←Int.mul_neg]
  congr 1
  omega

private theorem epoch_difference (p a b c : Int) :
    p*(84*b-c)-p*(b-84*a)=p*(83*b+84*a-c) := by
  rw [←Int.mul_sub]
  congr 1
  omega

theorem two_epoch_checksum (n : Nat) (hn : 0<n) (hc : RootedClock n 240) :
    Eq101 (weightedPackets (orbit 10 n 120) 30-weightedPackets n 30)
      ((39*(-10)^(width n))*(83*orbitValue n 120+84*orbitValue n 0-orbitValue n 240)) := by
  have hc0 : RootedClock n 120 := fun t ht=>hc t (by omega)
  have hlen:=(epoch_120 n hn hc0).1
  have h0:=epoch_checksum n hn hc0
  have h1:=epoch_checksum (orbit 10 n 120) (positive_orbit n hn 120) (rooted_clock_shift n hc)
  have hs0 : orbitValue (orbit 10 n 120) 0=orbitValue n 120 := orbitValue_shift n 120 0
  have hs1 : orbitValue (orbit 10 n 120) 120=orbitValue n 240 := orbitValue_shift n 120 120
  have hl : width (orbit 10 n 120)=width n+30 := hlen
  rw [hs0,hs1,hl] at h1
  have hp : Eq101 (39*(-10)^(width n+30)) (-(39*(-10)^(width n))) := by
    simpa only [Int.mul_neg] using (power_shift_thirty (width n)).mul_left 39
  have h1':=h1.trans (hp.mul_right (orbitValue n 240-84*orbitValue n 120))
  have he : -(39*(-10)^(width n))*(orbitValue n 240-84*orbitValue n 120)=
      (39*(-10)^(width n))*(84*orbitValue n 120-orbitValue n 240) := by
    exact neg_difference _ _ _
  rw [he] at h1'
  have hh:=h1'.sub h0
  exact hh.trans (cong_of_eq (epoch_difference _ _ _ _))

theorem checksum_unique (S T u v : Int) (n : Nat)
    (hu : Eq101 T (84*S+57*10^n*u))
    (hv : Eq101 T (84*S+57*10^n*v)) : Eq101 u v := by
  have h:=(hu.symm.trans hv).sub (Cong.refl 101 (84*S))
  have he1 : (84*S+57*10^n*u)-84*S=(57*10^n)*u := by omega
  have he2 : (84*S+57*10^n*v)-84*S=(57*10^n)*v := by omega
  rw [he1,he2] at h
  have hh:=h.mul_left (39*(-10)^n)
  have hU:=(denominator_unit n).mul_right u
  have hV:=(denominator_unit n).mul_right v
  simp only [Int.mul_assoc,Int.one_mul] at hU hV hh
  exact hU.symm.trans (hh.trans hV)

end PaperPhysical101
