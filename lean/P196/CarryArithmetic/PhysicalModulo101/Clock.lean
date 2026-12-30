import P196.CarryArithmetic.PhysicalModulo101.Carry

/-! The rooted1000 clock is imposed on the actual ordinary overflows.
All coefficient, width and source recurrences are derived from those
ordinary steps before the120-step packet formula is composed. -/

namespace PaperPhysical101

open Agent120.Neutral PaperBulkLinearCharges MovingCorridorFlux

def orbitValue (n t : Nat) : Int := value 10 (pairword (orbit 10 n t))
def orbitSource (n t : Nat) : Int := physicalSource (orbit 10 n t)
def orbitWidth (n t : Nat) : Nat := width (orbit 10 n t)
def RootedClock (n N : Nat) : Prop :=
  ∀ t,t<N → gamma (orbit 10 n t)=(if t%4=0 then 1 else 0)

theorem orbit_width_step (n : Nat) (hn : 0<n) (t : Nat) :
    orbitWidth n (t+1)=orbitWidth n t+gamma (orbit 10 n t) :=
  ordinary_length _ (positive_orbit n hn t)

theorem orbit_value_step (n : Nat) (hn : 0<n) (t : Nat) :
    Eq101 (orbitValue n (t+1))
      ((2+9*(gamma (orbit 10 n t):Int))*orbitValue n t+
        2*10^(orbitWidth n t+gamma (orbit 10 n t)-1)*orbitSource n t) :=
  ordinary_one_step _ (positive_orbit n hn t)

private theorem packet_algebra (s p a b c d : Int) :
    2*(2*(2*(11*s+2*p*a)+2*p*b)+2*p*c)+2*p*d=
      88*s+2*p*(8*a+4*b+2*c+d) := by
  simp only [Int.mul_add,Int.mul_assoc]
  rw [Int.mul_left_comm p 8 a,Int.mul_left_comm p 4 b,Int.mul_left_comm p 2 c]
  omega

theorem actual_packet (n : Nat) (hn : 0<n) (t : Nat)
    (hg0 : gamma (orbit 10 n t)=1)
    (hg1 : gamma (orbit 10 n (t+1))=0)
    (hg2 : gamma (orbit 10 n (t+2))=0)
    (hg3 : gamma (orbit 10 n (t+3))=0) :
    orbitWidth n (t+4)=orbitWidth n t+1 ∧
    Eq101 (orbitValue n (t+4))
      (88*orbitValue n t+2*10^(orbitWidth n t)*
        (8*orbitSource n t+4*orbitSource n (t+1)+2*orbitSource n (t+2)+orbitSource n (t+3))) := by
  have hl1 := orbit_width_step n hn t
  rw [hg0] at hl1
  have hl2 : orbitWidth n (t+2)=orbitWidth n t+1 := by
    simpa only [hg1,Nat.add_zero,Nat.add_assoc,hl1] using orbit_width_step n hn (t+1)
  have hl3 : orbitWidth n (t+3)=orbitWidth n t+1 := by
    simpa only [hg2,Nat.add_zero,Nat.add_assoc,hl2] using orbit_width_step n hn (t+2)
  have hl4 : orbitWidth n (t+4)=orbitWidth n t+1 := by
    simpa only [hg3,Nat.add_zero,Nat.add_assoc,hl3] using orbit_width_step n hn (t+3)
  have h0 := orbit_value_step n hn t
  have h1 := orbit_value_step n hn (t+1)
  have h2 := orbit_value_step n hn (t+2)
  have h3 := orbit_value_step n hn (t+3)
  simp only [hg0,Nat.add_sub_cancel,Int.natCast_one] at h0
  simp only [hg1,hl1,Nat.add_zero,Nat.add_sub_cancel,Int.natCast_zero,
    Int.mul_zero,Int.add_zero,Nat.add_assoc] at h1
  simp only [hg2,hl2,Nat.add_zero,Nat.add_sub_cancel,Int.natCast_zero,
    Int.mul_zero,Int.add_zero,Nat.add_assoc] at h2
  simp only [hg3,hl3,Nat.add_zero,Nat.add_sub_cancel,Int.natCast_zero,
    Int.mul_zero,Int.add_zero,Nat.add_assoc] at h3
  have hh1 := h1.trans ((h0.mul_left 2).add
    (Cong.refl 101 (2*10^(orbitWidth n t)*orbitSource n (t+1))))
  have hh2 := h2.trans ((hh1.mul_left 2).add
    (Cong.refl 101 (2*10^(orbitWidth n t)*orbitSource n (t+2))))
  have hh3 := h3.trans ((hh2.mul_left 2).add
    (Cong.refl 101 (2*10^(orbitWidth n t)*orbitSource n (t+3))))
  exact ⟨hl4,hh3.trans (cong_of_eq (packet_algebra _ _ _ _ _ _))⟩

def packetSource (n r : Nat) : Int :=
  8*orbitSource n (4*r)+4*orbitSource n (4*r+1)+2*orbitSource n (4*r+2)+orbitSource n (4*r+3)

def weightedPackets (n r : Nat) : Int :=
  prefixSum (fun j=>(7:Int)^j*packetSource n j) r

theorem packet_scaling (r : Nat) : Eq101 ((88:Int)^(r+1)*62*7^r) (2*10^r) := by
  have h0 : Eq101 ((88:Int)*62) 2 := by decide
  have h1 : Eq101 ((88:Int)*7) 10 := by decide
  have h := cong_mul h0 (h1.pow r)
  have he : (88*62)*((88*7)^r)=(88:Int)^(r+1)*62*7^r := by
    rw [int_mul_pow,Int.pow_succ]
    ac_rfl
  rwa [he] at h

theorem rooted_packets (n : Nat) (hn : 0<n) (r : Nat) (hc : RootedClock n (4*r)) :
    orbitWidth n (4*r)=width n+r ∧
    Eq101 (orbitValue n (4*r))
      (88^r*(orbitValue n 0+62*10^(width n)*weightedPackets n r)) := by
  induction r with
  | zero =>
    constructor
    · rfl
    · simpa [weightedPackets,prefixSum] using Cong.refl 101 (orbitValue n 0)
  | succ r ih =>
    have hp := ih (fun t ht=>hc t (by omega))
    have h0 : gamma (orbit 10 n (4*r))=1 := by
      simpa only [show (4*r)%4=0 by omega,if_true] using hc (4*r) (by omega)
    have h1 : gamma (orbit 10 n (4*r+1))=0 := by
      simpa only [show (4*r+1)%4≠0 by omega,if_false] using hc (4*r+1) (by omega)
    have h2 : gamma (orbit 10 n (4*r+2))=0 := by
      simpa only [show (4*r+2)%4≠0 by omega,if_false] using hc (4*r+2) (by omega)
    have h3 : gamma (orbit 10 n (4*r+3))=0 := by
      simpa only [show (4*r+3)%4≠0 by omega,if_false] using hc (4*r+3) (by omega)
    have hb := actual_packet n hn (4*r) h0 h1 h2 h3
    constructor
    · rw [Nat.mul_succ,hb.1,hp.1]
      omega
    · rw [Nat.mul_succ]
      change Eq101 (orbitValue n (4*r+4))
        (88^(r+1)*(orbitValue n 0+62*10^(width n)*weightedPackets n (r+1)))
      have hb2 := hb.2
      change Eq101 (orbitValue n (4*r+4))
        (88*orbitValue n (4*r)+2*10^(orbitWidth n (4*r))*packetSource n r) at hb2
      rw [hp.1,int_pow_add] at hb2
      have hs := (packet_scaling r).mul_right (10^(width n)*packetSource n r)
      have heS : (88^(r+1)*62*7^r)*(10^(width n)*packetSource n r)=
          88^(r+1)*(62*10^(width n)*(7^r*packetSource n r)) := by ac_rfl
      have heT : (2*10^r)*(10^(width n)*packetSource n r)=
          2*(10^(width n)*10^r)*packetSource n r := by ac_rfl
      rw [heS,heT] at hs
      have hh := hb2.trans ((hp.2.mul_left 88).add hs.symm)
      apply hh.trans
      apply cong_of_eq
      simp only [weightedPackets,prefixSum,Int.mul_add,Int.pow_succ,Int.mul_assoc]
      ac_rfl

theorem epoch_120 (n : Nat) (hn : 0<n) (hc : RootedClock n 120) :
    orbitWidth n 120=width n+30 ∧
    Eq101 (orbitValue n 120)
      (84*orbitValue n 0+57*10^(width n)*weightedPackets n 30) := by
  have hp := rooted_packets n hn 30 hc
  refine ⟨hp.1,?_⟩
  have ha : Eq101 ((88:Int)^30) 84 := by decide +kernel
  have hb : Eq101 ((84:Int)*62) 57 := by decide
  have hh := hp.2.trans (ha.mul_right (orbitValue n 0+62*10^(width n)*weightedPackets n 30))
  have hc' := (Cong.refl 101 (84*orbitValue n 0)).add
    (hb.mul_right (10^(width n)*weightedPackets n 30))
  have he : 84*(orbitValue n 0+62*10^(width n)*weightedPackets n 30)=
      84*orbitValue n 0+(84*62)*(10^(width n)*weightedPackets n 30) := by
    rw [Int.mul_add]
    ac_rfl
  rw [he] at hh
  exact (hh.trans hc').trans (cong_of_eq (by ac_rfl))

theorem epoch_checksum (n : Nat) (hn : 0<n) (hc : RootedClock n 120) :
    Eq101 (weightedPackets n 30)
      ((39*(-10)^(width n))*(orbitValue n 120-84*orbitValue n 0)) := by
  have h := (epoch_120 n hn hc).2.sub (Cong.refl 101 (84*orbitValue n 0))
  have he : (84*orbitValue n 0+57*10^(width n)*weightedPackets n 30)-84*orbitValue n 0=
      (57*10^(width n))*weightedPackets n 30 := by omega
  rw [he] at h
  have hh := h.mul_left (39*(-10)^(width n))
  have hu := (denominator_unit (width n)).mul_right (weightedPackets n 30)
  rw [Int.mul_assoc] at hu
  exact (hh.trans (by simpa only [Int.one_mul] using hu)).symm

end PaperPhysical101
