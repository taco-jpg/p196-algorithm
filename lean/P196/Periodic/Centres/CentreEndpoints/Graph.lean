import P196.Periodic.Centres.CentreEndpoints.Words

/-! The source's explicit partial deterministic graph and sufficient transition. -/
namespace PaperCentreEndpoints
open DecimalDigits X07GuardBridge Lychrel196

def lowerSum (K : Nat) (s : State) : Nat := s.low+paddedReverse K s.high
def upperSum (K : Nat) (s : State) : Nat := s.high+paddedReverse K s.low+middleCarry s.digit
def Enabled (K : Nat) (s : State) : Prop :=
  middleCarry s.digit*10^K≤lowerSum K s ∧
  lowerSum K s<(middleCarry s.digit+1)*10^K ∧
  (upperSum K s<10^K ∨ upperSum K s%10=digitNext s.digit)
instance (K : Nat) (s : State) : Decidable (Enabled K s) := by unfold Enabled; infer_instance

def gain (K : Nat) (s : State) : Nat := if upperSum K s<10^K then 0 else 1
def next (K : Nat) (s : State) : State :=
  ⟨if upperSum K s<10^K then upperSum K s else upperSum K s/10,
    digitNext s.digit,lowerSum K s-middleCarry s.digit*10^K⟩
def Edge (K : Nat) (s t : State) : Prop := Valid K s ∧ Enabled K s ∧ t=next K s
instance (K : Nat) (s t : State) : Decidable (Edge K s t) := by unfold Edge; infer_instance

theorem gain_bounded (K : Nat) (s : State) : gain K s≤1 := by unfold gain; split <;> omega

theorem lowerSum_bound (K : Nat) (s : State) (hs : Valid K s) : lowerSum K s<2*10^K := by
  have hr:=paddedReverse_lt K s.high
  have hb:=hs.2.2.2
  unfold lowerSum
  omega

theorem upperSum_bounds (K : Nat) (s : State) (hs : Valid K s) :
    10^(K-1)≤upperSum K s ∧ upperSum K s<2*10^K := by
  have hr:=paddedReverse_lt K s.low
  have hh:=hs.2.1
  have hl:=hs.1
  have hc:=(digit_bounds s.digit hs.2.2.1).1
  unfold upperSum
  omega

theorem low_band_iff (K : Nat) (s : State) :
    (middleCarry s.digit*10^K≤lowerSum K s ∧ lowerSum K s<(middleCarry s.digit+1)*10^K) ↔
      lowerSum K s/10^K=middleCarry s.digit := by
  have hp : 0<10^K := Nat.pow_pos (by decide)
  constructor
  · intro ⟨ha,hb⟩
    apply Nat.le_antisymm
    · have hh := (Nat.div_lt_iff_lt_mul hp).mpr hb
      omega
    · exact (Nat.le_div_iff_mul_le hp).mpr ha
  · intro he
    have h:=Nat.mod_add_div (lowerSum K s) (10^K)
    have hb:=Nat.mod_lt (lowerSum K s) hp
    rw [he] at h
    rw [Nat.add_mul,Nat.one_mul]
    rw [Nat.mul_comm (middleCarry s.digit) (10^K)]
    omega

theorem next_valid (K : Nat) (s : State) (hK : 1≤K) (hs : Valid K s) (he : Enabled K s) :
    Valid K (next K s) := by
  obtain ⟨hl,hu⟩:=upperSum_bounds K s hs
  have hp:=width_power K hK
  have hg:=(digit_bounds s.digit hs.2.2.1).2
  have hb:=he.2.1
  have ha:=he.1
  rw [Nat.add_mul,Nat.one_mul] at hb
  dsimp [Valid,next]
  by_cases ho : upperSum K s<10^K
  · rw [if_pos ho]
    exact ⟨hl,ho,hg,by omega⟩
  · rw [if_neg ho]
    exact ⟨by omega,by omega,hg,by omega⟩

theorem edge_deterministic (K : Nat) (s t u : State) (ht : Edge K s t) (hu : Edge K s u) : t=u :=
  ht.2.2.trans hu.2.2.symm

theorem central_run_identity (d k : Nat) (hd : d≤9) :
    2*runValue d k+middleCarry d=runValue (digitNext d) k+middleCarry d*10^k := by
  have hcol : 2*d+middleCarry d=digitNext d+10*middleCarry d := by
    simp only [digitNext,middleCarry]
    omega
  induction k with
  | zero => simp [runValue,value]
  | succ k ih =>
    rw [runValue_succ,runValue_succ,Nat.pow_succ]
    have hm:=congrArg (fun x=>10*x) ih
    simp only [Nat.mul_add] at hm
    have hh : middleCarry d*(10^k*10)=10*(middleCarry d*10^k) := by ac_rfl
    rw [hh,Nat.mul_add]
    omega

theorem normalized_value (K : Nat) (s : State) (k : Nat) (hK : 1≤K) (hs : Valid K s)
    (hc : lowerSum K s/10^K=middleCarry s.digit) :
    step (number K s k)=(next K s).low+10^K*
      (runValue (digitNext s.digit) k+10^k*upperSum K s) := by
  have hband:=(low_band_iff K s).mpr hc
  have he : lowerSum K s=(next K s).low+middleCarry s.digit*10^K := by
    change lowerSum K s=lowerSum K s-middleCarry s.digit*10^K+middleCarry s.digit*10^K
    omega
  have hrun:=congrArg (fun x=>10^K*x) (central_run_identity s.digit k hs.2.2.1)
  simp only [Nat.mul_add] at hrun
  rw [number_step K s k hK hs]
  change lowerSum K s+10^K*(2*runValue s.digit k+10^k*(s.high+paddedReverse K s.low))=_
  rw [he]
  unfold upperSum
  simp only [Nat.mul_add,Nat.mul_assoc] at hrun ⊢
  have hm : middleCarry s.digit*10^K=10^K*middleCarry s.digit := Nat.mul_comm _ _
  have hm' : 10^K*(10^k*middleCarry s.digit)=10^K*(middleCarry s.digit*10^k) := by ac_rfl
  rw [hm,hm']
  omega

theorem enabled_step (K : Nat) (s : State) (k : Nat) (hK : 1≤K) (hs : Valid K s)
    (he : Enabled K s) : step (number K s k)=number K (next K s) (k+gain K s) := by
  rw [normalized_value K s k hK hs ((low_band_iff K s).mp ⟨he.1,he.2.1⟩)]
  by_cases ho : upperSum K s<10^K
  · simp only [number,next,gain,if_pos ho,Nat.add_zero]
  · have hu:=he.2.2.resolve_left ho
    have hdiv:=Nat.mod_add_div (upperSum K s) 10
    rw [hu] at hdiv
    simp only [number,next,gain,if_neg ho]
    have hrun : runValue (digitNext s.digit) (k+1)=
        runValue (digitNext s.digit) k+digitNext s.digit*10^k := rfl
    have hquot : (digitNext s.digit+10*(upperSum K s/10))/10=upperSum K s/10 := by
      have :=(digit_bounds s.digit hs.2.2.1).2
      omega
    rw [hrun,Nat.pow_succ,←hdiv,hquot]
    simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc]
    ac_rfl

theorem edge_step (K : Nat) (s t : State) (k : Nat) (hK : 1≤K) (he : Edge K s t) :
    step (number K s k)=number K t (k+gain K s) := by
  rw [he.2.2]
  exact enabled_step K s k hK he.1 he.2.1

end PaperCentreEndpoints
