import AlignedPulseRank
import AlignedPulseFiveClocks

namespace AlignedPulseSourceLink
open Lychrel196 X07GuardBridge PaperX07Rigidity
open AlignedPulseRank
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 500000

private theorem geo_eq (x n:Nat): Fusion196.AlignedPulseFiveClocks.geo x n=geo x n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Fusion196.AlignedPulseFiveClocks.geo,geo,ih]

private theorem signed_balance (n k z x o e : Nat)
    (h:n+k*(z*o)=132*x^24+22+k*(z*x*e)) :
    (n:Int)=132*(x:Int)^24+22+(k:Int)*(z:Int)*((x:Int)*(e:Int)-(o:Int)) := by
  have hi : (n:Int)+(k:Int)*((z:Int)*(o:Int))=132*(x:Int)^24+22+(k:Int)*((z:Int)*(x:Int)*(e:Int)) := by exact_mod_cast h
  rw [Int.mul_sub]
  have hE:(k:Int)*(z:Int)*((x:Int)*(e:Int))=(k:Int)*((z:Int)*(x:Int)*(e:Int)):=by ac_rfl
  have hO:(k:Int)*(z:Int)*(o:Int)=(k:Int)*((z:Int)*(o:Int)):=by ac_rfl
  rw [hE,hO]
  omega

theorem source_link (r : Nat) (hr:4≤r) (he:r%2=0) :
    orbit (Fusion196.AlignedPulseFiveClocks.numeral r 0) 5=Y r:=by
  have hv:=Fusion196.AlignedPulseFiveClocks.orbit_five r hr
  have hc:=Fusion196.AlignedPulseFiveClocks.val5_closed r hr he
  have hX : Fusion196.AlignedPulseFiveClocks.X r=X r := (X_old_pow r).symm
  have hZ : Fusion196.AlignedPulseFiveClocks.Z r=Z r := (Z_old_pow r).symm
  have hK : Fusion196.AlignedPulseFiveClocks.K r=K r := rfl
  rw [hX,hZ,hK,geo_eq,geo_eq] at hc
  have hk:=K_bound r hr
  have hn:=num_balance r (K r) (K r) hr (Nat.lt_of_lt_of_le hk.2 (H_le_X r hr)) hk.1
  change Y r+K r*(Z r*geo (X r) 12)=132*X r^24+22+K r*(Z r*X r*geo (X r) 11) at hn
  have hy:=signed_balance _ _ _ _ _ _ hn
  exact Int.ofNat.inj (hv.trans (hc.trans hy.symm))

theorem source_positive (r:Nat) (hr:4≤r) : 0<Fusion196.AlignedPulseFiveClocks.numeral r 0:=by
  have h:= (Fusion196.AlignedPulseFiveClocks.phase_width r ⟨0,by decide⟩ hr).1
  exact Nat.lt_of_lt_of_le (Nat.pow_pos (by decide : 0<10)) h

theorem safe_through_six (r:Nat) (hr:4≤r) (he:r%2=0) (i:Nat) (hi:i≤6) :
    ¬Palindrome (orbit (Fusion196.AlignedPulseFiveClocks.numeral r 0) i):=by
  have h0:=Fusion196.AlignedPulseFiveClocks.step_phase r ⟨0,by decide⟩ hr
  have h1:=Fusion196.AlignedPulseFiveClocks.step_phase r ⟨1,by decide⟩ hr
  have h2:=Fusion196.AlignedPulseFiveClocks.step_phase r ⟨2,by decide⟩ hr
  have h3:=Fusion196.AlignedPulseFiveClocks.step_phase r ⟨3,by decide⟩ hr
  change step (Fusion196.AlignedPulseFiveClocks.numeral r 0)=Fusion196.AlignedPulseFiveClocks.numeral r 1 at h0
  change step (Fusion196.AlignedPulseFiveClocks.numeral r 1)=Fusion196.AlignedPulseFiveClocks.numeral r 2 at h1
  change step (Fusion196.AlignedPulseFiveClocks.numeral r 2)=Fusion196.AlignedPulseFiveClocks.numeral r 3 at h2
  change step (Fusion196.AlignedPulseFiveClocks.numeral r 3)=Fusion196.AlignedPulseFiveClocks.numeral r 4 at h3
  have hs:=source_link r hr he
  have hcase:i=0∨i=1∨i=2∨i=3∨i=4∨i=5∨i=6:=by omega
  rcases hcase with h|h|h|h|h|h|h <;> subst i
  · exact Fusion196.AlignedPulseFiveClocks.phase_safe r ⟨0,by decide⟩ hr
  · simp only [orbit,h0];exact Fusion196.AlignedPulseFiveClocks.phase_safe r ⟨1,by decide⟩ hr
  · simp only [orbit,h0,h1];exact Fusion196.AlignedPulseFiveClocks.phase_safe r ⟨2,by decide⟩ hr
  · simp only [orbit,h0,h1,h2];exact Fusion196.AlignedPulseFiveClocks.phase_safe r ⟨3,by decide⟩ hr
  · simp only [orbit,h0,h1,h2,h3];exact Fusion196.AlignedPulseFiveClocks.phase_safe r ⟨4,by decide⟩ hr
  · rw [hs]
    have hk:=K_bound r hr
    exact word_safe r (K r) (K r) hr hk.1 hk.2 hk.1 hk.2
  · change ¬Palindrome (step (orbit (Fusion196.AlignedPulseFiveClocks.numeral r 0) 5))
    rw [hs]
    exact next_safe r hr

theorem safe_alias (r:Nat) (hr:4≤r) : ¬Palindrome (Yalias r):=by
  have ha:=a_bounds r hr
  exact word_safe r (aneg r) (apos r) hr ha.1.1 ha.1.2 ha.2.1 ha.2.2

theorem full_rank_migration (r:Nat) (hr:4≤r) (he:r%2=0) :
    let n:=Fusion196.AlignedPulseFiveClocks.numeral r 0
    0<n ∧ (∀ i:Nat,i≤6 → ¬Palindrome (orbit n i)) ∧
    orbit n 5%(R r-1)=0 ∧
    step (orbit n 5)=step (Yalias r) ∧ ¬Palindrome (Yalias r) ∧
    Yalias r%(R r-1)=2079 ∧ 11*(Rp r-1)∣Yalias r :=by
  dsimp only
  refine ⟨source_positive r hr,safe_through_six r hr he,?_,?_,safe_alias r hr,release r hr,new_rank r hr⟩
  · rw [source_link r hr he];exact old_rank r hr
  · rw [source_link r hr he];exact common_next r hr

#print axioms source_link
#print axioms safe_through_six
#print axioms full_rank_migration
end AlignedPulseSourceLink
