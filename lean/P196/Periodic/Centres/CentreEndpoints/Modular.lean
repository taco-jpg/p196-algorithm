import P196.Periodic.Centres.CentreEndpoints.Cycles
import P196.Dynamics.Residues.ExactModulo99Periods.Main

/-! Every-state mod11 gates and the six-phase gain gate, derived from actual cycles. -/
namespace PaperCentreEndpoints
open Lychrel196 X07GuardBridge

theorem ten_power_mod11 (k : Nat) : 10^k%11=if k%2=0 then 1 else 10 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.pow_succ,Nat.mul_mod,ih]
    by_cases hk : k%2=0
    · have hk' : (k+1)%2≠0 := by omega
      simp [hk,hk']
    · have hk' : (k+1)%2=0 := by omega
      simp [hk,hk']

theorem runValue_mod11 (d k : Nat) (hd : d≤9) :
    runValue d k%11=if k%2=0 then 0 else d := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [runValue_succ,Nat.add_mod,Nat.mul_mod,ih]
    by_cases hk : k%2=0
    · have hk' : (k+1)%2≠0 := by omega
      simp only [if_pos hk,if_neg hk',Nat.mul_zero,Nat.zero_mod,Nat.add_zero,Nat.mod_mod]
      omega
    · have hk' : (k+1)%2=0 := by omega
      simp only [if_neg hk,if_pos hk']
      omega

theorem number_mod11_even (K : Nat) (s : State) (k : Nat)
    (hd : s.digit≤9) (hk : k%2=0) :
    number K s k%11=(s.low+(10^K%11)*s.high)%11 := by
  simp only [number,Nat.add_mod,Nat.mul_mod,runValue_mod11 s.digit k hd,
    ten_power_mod11 k,if_pos hk,Nat.zero_add,Nat.one_mul,Nat.mod_mod]

theorem number_mod11_odd (K : Nat) (s : State) (k : Nat)
    (hd : s.digit≤9) (hk : k%2≠0) :
    number K s k%11=(s.low+(10^K%11)*(s.digit+10*s.high))%11 := by
  simp only [number,Nat.add_mod,Nat.mul_mod,runValue_mod11 s.digit k hd,
    ten_power_mod11 k,if_neg hk,Nat.mod_mod]

/-- The natural-residue form of 2A=d and B=-(-1)^K A modulo11. -/
def EndpointGates (K : Nat) (s : State) : Prop :=
  (2*s.high)%11=s.digit%11 ∧ (s.low+(10^K%11)*s.high)%11=0

theorem consecutive_zero_gates (K : Nat) (s : State) (k : Nat) (hd : s.digit≤9)
    (h0 : number K s k%11=0) (h1 : number K s (k+1)%11=0) : EndpointGates K s := by
  have hev : (s.low+(10^K%11)*s.high)%11=0 := by
    by_cases hk : k%2=0
    · rwa [number_mod11_even K s k hd hk] at h0
    · rw [number_mod11_even K s (k+1) hd (by omega)] at h1
      exact h1
  have hod : (s.low+(10^K%11)*(s.digit+10*s.high))%11=0 := by
    by_cases hk : k%2=0
    · rwa [number_mod11_odd K s (k+1) hd (by omega)] at h1
    · rwa [number_mod11_odd K s k hd hk] at h0
  refine ⟨?_,hev⟩
  rw [ten_power_mod11] at hev hod
  by_cases hK : K%2=0
  · simp only [if_pos hK,Nat.one_mul] at hev hod
    omega
  · simp only [if_neg hK] at hev hod
    omega

/-- Every vertex of an actual endpoint graph cycle satisfies the paper's two mod11 gates. -/
theorem every_cycle_state_gates (K p : Nat) (s : Nat→State)
    (hK : 1≤K) (hc : Cycle K p s) (i : Nat) (hi : i<p) : EndpointGates K (s i) := by
  let T:=6*p+i
  have hp : phase p s T=s i := by
    simp [phase,T,Nat.add_mod,Nat.mod_eq_of_lt hi]
  have htime : 6≤T := by dsimp [T]; have :=hc.1; omega
  have hz (k : Nat) : number K (s i) (k+growth K p s T)%11=0 := by
    have hn:=number_positive K (s 0) k hK (hc.2 0 hc.1).1
    have hh:=AstraModular.orbit_mod11_eq_zero_of_six_le (number K (s 0) k) T hn htime
    rw [cycle_actual_orbit K p s k T hK hc,hp] at hh
    exact hh
  apply consecutive_zero_gates K (s i) (2+growth K p s T) (hc.2 i hi).1.2.2.1
  · exact hz 2
  · rw [show (2+growth K p s T)+1=3+growth K p s T by omega]
    exact hz 3

theorem runValue_mod9 (d k : Nat) : runValue d k%9=(k*d)%9 := by
  induction k with
  | zero => simp [runValue,DecimalDigits.value]
  | succ k ih =>
    rw [runValue_succ]
    calc
      (d+10*runValue d k)%9=(d+runValue d k)%9 := by omega
      _=(d+k*d)%9 := by omega
      _=((k+1)*d)%9 := by rw [Nat.add_mul,Nat.one_mul,Nat.add_comm]

theorem number_mod9 (K : Nat) (s : State) (k : Nat) :
    number K s k%9=(s.low+s.high+k*s.digit)%9 := by
  simp only [number,Nat.add_mod,Nat.mul_mod,ten_pow_mod9,Nat.one_mul,Nat.mod_mod,runValue_mod9]
  simp only [←Nat.add_mod]
  congr 1
  omega

theorem six_divisible_orbit_mod9 (n p : Nat) (hp : 6∣p) : orbit n p%9=n%9 := by
  have hh:=ExactLengthResidues.pow_mod_reduce_period 2 9 6 p (by decide)
  rw [Nat.mod_eq_zero_of_dvd hp] at hh
  have hpow : 2^p%9=1 := hh
  rw [Agent7.ResiduePeriods.orbit_mod9_pow,Nat.mul_mod,hpow,Nat.one_mul,Nat.mod_mod]

/-- The gain congruence uses an ordinary return derived from the finite graph. -/
theorem six_phase_gain_divisible (K p : Nat) (s : Nat→State)
    (hK : 1≤K) (hc : Cycle K p s) (hd : SixPhase (s 0).digit) :
    6∣p ∧ 9∣growth K p s p := by
  have hp:=cycle_six_divides K p s hc hd
  refine ⟨hp,?_⟩
  have hr:=six_divisible_orbit_mod9 (number K (s 0) 2) p hp
  rw [cycle_actual_return K p s 2 hK hc,number_mod9,number_mod9,Nat.add_mul] at hr
  apply six_phase_unit (s 0).digit _ hd
  omega

end PaperCentreEndpoints
