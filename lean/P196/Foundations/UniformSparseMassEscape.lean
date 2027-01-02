import P196.Foundations.LychrelDigitSums

namespace Fusion196.UniformSparseMassEscape
open DecimalMass DecimalDigits Lychrel196
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0

def dig (n i : Nat) : Nat := (n / 10^i) % 10

theorem dig_succ (n i : Nat) : dig n (i+1)=dig (n/10) i := by
  unfold dig
  rw [Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm (10^i) 10]

theorem dig_zero (n : Nat) : dig n 0=n%10 := by simp [dig]

theorem sum_split (n k : Nat) :
    digitSum n=wordSum (dig n) k+digitSum (n/10^k) := by
  induction k generalizing n with
  | zero => simp [wordSum]
  | succ k ih =>
    rw [wordSum_shift, digitSum_mod_div n, ih (n/10)]
    have hw : wordSum (fun i => dig n (i+1)) k=wordSum (dig (n/10)) k :=
      wordSum_congr _ _ _ (fun i _ => dig_succ n i)
    rw [hw,dig_zero,Nat.div_div_eq_div_mul,Nat.pow_succ,Nat.mul_comm (10^k) 10]
    omega

theorem dig_mod (n i k : Nat) (h : i<k) : dig (n%10^k) i=dig n i := by
  unfold dig
  have he : 10^k = 10^i*10^(k-i) := by
    rw [←Nat.pow_add]
    congr 1
    omega
  rw [he]
  rw [Nat.mod_mul_right_div_self]
  apply Nat.mod_mod_of_dvd
  have hd: 10^1 ∣ (10:Nat)^(k-i) := Nat.pow_dvd_pow 10 (by omega)
  simpa using hd

theorem digitSum_mod (n k : Nat) :
    digitSum (n%10^k)=wordSum (dig n) k := by
  have hp : 0 < (10:Nat)^k := Nat.pow_pos (by decide)
  have hz : n%10^k/10^k=0 := Nat.div_eq_of_lt (Nat.mod_lt _ hp)
  rw [sum_split (n%10^k) k,hz,digitSum_zero,Nat.add_zero]
  exact wordSum_congr _ _ _ (fun i hi => dig_mod n i k hi)

theorem digitSum_mod_le (n k : Nat) :
    digitSum (n%10^k)≤digitSum n := by
  rw [digitSum_mod,sum_split n k]
  omega

theorem digitSum_mod_lt (n k : Nat) (h : 10^k≤n) :
    digitSum (n%10^k)<digitSum n := by
  have hd : 0<n/10^k := Nat.div_pos h (Nat.pow_pos (by decide))
  have hs := digitSum_positive _ hd
  rw [digitSum_mod,sum_split n k]
  omega

theorem empty_column_residue (n k : Nat) (h : dig n k=0) :
    n%10^(k+1)<10^k := by
  have hd : n%10^(k+1)/10^k=0 := by
    rw [Nat.pow_succ,Nat.mod_mul_right_div_self]
    exact h
  exact Nat.lt_of_div_eq_zero (Nat.pow_pos (by decide)) hd

def cols (x y : Nat→Nat) : Nat→Nat→Nat
  | 0, i => dig (x 0) i
  | L+1,i => cols x y L i+dig (x (L+1)) i+dig (y L) i

theorem cols_zero (x y : Nat→Nat)(L i : Nat)(h:cols x y L i=0) :
    (∀t,t≤L→dig (x t) i=0) ∧ (∀t,t<L→dig (y t) i=0) := by
  induction L with
  | zero =>
    simp only [cols] at h
    constructor
    · intro t ht
      have he:t=0:=by omega
      simpa [he] using h
    · intro t ht
      omega
  | succ L ih =>
    simp only [cols] at h
    obtain ⟨hx,hy⟩:=ih (by omega)
    constructor
    · intro t ht
      by_cases he:t=L+1
      · rw [he];omega
      · exact hx t (by omega)
    · intro t ht
      by_cases he:t=L
      · rw [he];omega
      · exact hy t (by omega)

theorem cols_sum_le (x y : Nat→Nat)(L B M K : Nat)
    (hx:∀t,t≤L→digitSum (x t)≤M)(hy:∀t,t<L→digitSum (y t)≤K) :
    wordSum (cols x y L) B≤(L+1)*M+L*K := by
  induction L with
  | zero =>
    simpa [cols,digitSum_mod] using Nat.le_trans (digitSum_mod_le (x 0) B) (hx 0 (by omega))
  | succ L ih =>
    have hp:=ih (fun t ht=>hx t (by omega)) (fun t ht=>hy t (by omega))
    have ha := Nat.le_trans (digitSum_mod_le (x (L+1)) B) (hx (L+1) (by omega))
    have hb := Nat.le_trans (digitSum_mod_le (y L) B) (hy L (by omega))
    rw [digitSum_mod] at ha hb
    change wordSum (fun i=>cols x y L i+dig (x (L+1)) i+dig (y L) i) B ≤ _
    rw [wordSum_add,wordSum_add]
    simp only [Nat.succ_eq_add_one,Nat.add_mul,Nat.one_mul] at hp ⊢
    omega

theorem wordSum_positive_lower (f:Nat→Nat)(B:Nat)
    (h:∀i,i<B→0<f i):B≤wordSum f B:=by
  induction B with
  | zero => simp [wordSum]
  | succ B ih =>
    have ha:=ih (fun i hi=>h i (by omega))
    have hb:=h B (by omega)
    simp only [wordSum]
    omega

theorem empty_column (x y : Nat→Nat)(L M K:Nat)
    (hx:∀t,t≤L→digitSum (x t)≤M)(hy:∀t,t<L→digitSum (y t)≤K):
    ∃k,k<(L+1)*M+L*K+1 ∧
      (∀t,t≤L→dig (x t) k=0) ∧ (∀t,t<L→dig (y t) k=0) := by
  let B := (L+1)*M+L*K+1
  have hm := cols_sum_le x y L B M K hx hy
  have hz : ∃k,k<B ∧ cols x y L k=0 := by
    apply Classical.byContradiction
    intro hn
    have hh : ∀i,i<B→0<cols x y L i := by
      intro i hi
      by_cases he:cols x y L i=0
      · exact False.elim (hn ⟨i,hi,he⟩)
      · omega
    have hl:=wordSum_positive_lower _ B hh
    dsimp [B] at hl hm
    omega
  obtain ⟨k,hk,hc⟩:=hz
  exact ⟨k,hk,cols_zero x y L k hc⟩

def horizon (K : Nat) : Nat→Nat
  | 0=>1
  | M+1 => 10^((horizon K M+1)*(M+1)+horizon K M*K+1)+horizon K M

theorem horizon_pos (K M:Nat) : 0<horizon K M:=by
  cases M with
  | zero => simp [horizon]
  | succ M =>
    simp only [horizon]
    have hp:0<(10:Nat)^((horizon K M+1)*(M+1)+horizon K M*K+1):=Nat.pow_pos (by decide)
    omega

theorem increasing_lower (x y : Nat→Nat)(N:Nat)
    (hstep:∀t,t<N→x (t+1)=x t+y t)
    (hu:∀t,t<N→0<y t%10):
    ∀t,t≤N→t≤x t:=by
  intro t
  induction t with
  | zero => omega
  | succ t ih =>
    intro ht
    have hx:=ih (by omega)
    have hs:=hstep t (by omega)
    have hy:=hu t (by omega)
    have hp:0<y t:=by
      by_cases he:y t=0
      · simp [he] at hy
      · omega
    omega

theorem no_bounded_additive_interval (K M:Nat)(x y:Nat→Nat)
    (hstep:∀t,t<horizon K M→x (t+1)=x t+y t)
    (hu:∀t,t<horizon K M→0<y t%10)
    (hx:∀t,t≤horizon K M→digitSum (x t)≤M)
    (hy:∀t,t<horizon K M→digitSum (y t)≤K):False:=by
  induction M generalizing x y with
  | zero =>
    have h1:=hstep 0 (by simp [horizon])
    simp only [Nat.zero_add] at h1
    have h2:=hu 0 (by simp [horizon])
    have h3:=hx 1 (by simp [horizon])
    have hp:0<x 1:=by
      have hy:0<y 0:=by omega
      omega
    have hs:=digitSum_positive _ hp
    omega
  | succ M ih =>
    let L:=horizon K M
    let B:=(L+1)*(M+1)+L*K+1
    let s:Nat:=10^B
    have hH:horizon K (M+1)=s+L:=rfl
    rw [hH] at hstep hu hx hy
    let X:=fun i:Nat=>x (s+i)
    let Y:=fun i:Nat=>y (s+i)
    have hX:∀i,i≤L→digitSum (X i)≤M+1:=by
      intro i hi
      exact hx _ (by omega)
    have hY:∀i,i<L→digitSum (Y i)≤K:=by
      intro i hi
      exact hy _ (by omega)
    obtain ⟨k,hk,hxz,hyz⟩:=empty_column X Y L (M+1) K hX hY
    have hkB:k<B:=hk
    let P:Nat:=10^(k+1)
    have hPL:P≤s:=Nat.pow_le_pow_right (by decide) (by omega)
    have hPpos:0<P:=Nat.pow_pos (by decide)
    have hPdiv:10∣P:=by
      dsimp [P]
      have hh:10^1∣(10:Nat)^(k+1):=Nat.pow_dvd_pow 10 (by omega)
      simpa using hh
    have hlow:∀i,i≤L→P≤X i:=by
      intro i hi
      have hbase:=increasing_lower x y (s+L) hstep hu (s+i) (by omega)
      dsimp [X]
      omega
    let X':=fun i:Nat=>X i%P
    let Y':=fun i:Nat=>Y i%P
    have hnewX : ∀i,i≤L→digitSum (X' i)≤M:=by
      intro i hi
      have hdrop:=digitSum_mod_lt (X i) (k+1) (hlow i hi)
      change digitSum (X' i)<digitSum (X i) at hdrop
      have hm:=hX i hi
      exact Nat.le_of_lt_succ (by omega : digitSum (X' i)<M+1)
    have hnewY : ∀i,i<L→digitSum (Y' i)≤K:=by
      intro i hi
      exact Nat.le_trans (digitSum_mod_le (Y i) (k+1)) (hY i hi)
    have hnewU : ∀i,i<L→0<Y' i%10:=by
      intro i hi
      dsimp [Y',Y]
      rw [Nat.mod_mod_of_dvd _ hPdiv]
      exact hu _ (by omega)
    have hnewStep : ∀i,i<L→X' (i+1)=X' i+Y' i:=by
      intro i hi
      have hs:X (i+1)=X i+Y i:=by
        dsimp [X,Y]
        rw [←Nat.add_assoc]
        exact hstep _ (by omega)
      have ha: X' i<10^k:=empty_column_residue (X i) k (hxz i (by omega))
      have hb: Y' i<10^k:=empty_column_residue (Y i) k (hyz i hi)
      have hsum:X' i+Y' i<P:=by
        dsimp [P]
        rw [Nat.pow_succ]
        omega
      change X (i+1)%P=X i%P+Y i%P
      rw [hs,Nat.add_mod]
      exact Nat.mod_eq_of_lt hsum
    exact ih X' Y' hnewStep hnewU hnewX hnewY

theorem reverse_unit_positive (n:Nat)(hn:0<n) : 0<reverse10 n%10:=by
  obtain ⟨d,L,hL,hd,hlead,hv⟩:=canonical_exists n hn
  rw [←hv,reverse10_value d L hd (Or.inr hlead)]
  obtain ⟨j,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega : L≠0)
  rw [value_shift]
  have h0:reflected d (j+1) 0=d j:=by simp [reflected]
  rw [h0]
  have hh:=hd j (by omega)
  have hh2:0<d j:=by simpa using hlead
  omega

theorem reverse_mass (n:Nat)(hn:0<n):digitSum (reverse10 n)=digitSum n:=by
  obtain ⟨d,L,hL,hd,hlead,hv⟩:=canonical_exists n hn
  rw [←hv,reverse10_value d L hd (Or.inr hlead),digitSum_value d L hd]
  rw [digitSum_value (reflected d L) L]
  · exact wordSum_reflected _ _
  · intro i hi
    exact hd _ (by omega)

theorem uniform_digitSum_escape (n M:Nat)(hn:0<n) :
    ∃t,t≤horizon M M ∧ M<digitSum (orbit n t):=by
  apply Classical.byContradiction
  intro h
  have hh:∀t,t≤horizon M M→digitSum (orbit n t)≤M:=by
    intro t ht
    by_cases hgt:M<digitSum (orbit n t)
    · exact False.elim (h ⟨t,ht,hgt⟩)
    · omega
  apply no_bounded_additive_interval M M (orbit n) (fun t=>reverse10 (orbit n t))
  · intro t _
    rfl
  · intro t _
    exact reverse_unit_positive _ (orbit_positive n hn t)
  · exact hh
  · intro t ht
    rw [reverse_mass _ (orbit_positive n hn t)]
    exact hh t (by omega)

#print axioms no_bounded_additive_interval
#print axioms uniform_digitSum_escape

theorem wordSum_digit_bound (d:Nat→Nat)(L:Nat)(hd:∀i,i<L→d i≤9):
    wordSum d L≤9*L:=by
  induction L with
  | zero => simp [wordSum]
  | succ L ih =>
    have hp:=ih (fun i hi=>hd i (by omega))
    have hn:=hd L (by omega)
    simp only [wordSum]
    omega

theorem carryCount_unbounded (n B:Nat)(hn:0<n):
    ∃t d L,Canonical (orbit n t) d L ∧ B<carryCount (columnSum d L) L:=by
  apply Classical.byContradiction
  intro h
  have hC:∀t d L,Canonical (orbit n t) d L→carryCount (columnSum d L) L≤B:=by
    intro t d L hc
    by_cases hg:B<carryCount (columnSum d L) L
    · exact False.elim (h ⟨t,d,L,hc,hg⟩)
    · omega
  let S:=fun t=>digitSum (orbit n t)
  have hnext:∀t,2*S t≤S (t+1)+9*B:=by
    intro t
    obtain ⟨d,L,hcan⟩:=canonical_exists (orbit n t) (orbit_positive n hn t)
    have hb:=hC t d L hcan
    obtain ⟨hL,hd,hlead,hv⟩:=hcan
    have he:=digitSum_step_balance d L hd (Or.inr hlead)
    rw [hv] at he
    change digitSum (orbit n (t+1))+9*carryCount (columnSum d L) L=2*digitSum (orbit n t) at he
    change 2*digitSum (orbit n t)≤digitSum (orbit n (t+1))+9*B
    omega
  obtain ⟨t,_,hg⟩:=uniform_digitSum_escape n (9*B) hn
  have hg':9*B<S t:=hg
  have a0:=hnext t
  have a1:=hnext (t+1)
  have a2:=hnext (t+2)
  have a3:=hnext (t+3)
  rw [show t+1+1=t+2 by omega] at a1
  rw [show t+2+1=t+3 by omega] at a2
  rw [show t+3+1=t+4 by omega] at a3
  have hstart:9*B+16≤S (t+4):=by omega
  have hlin:∀k,9*B+16+16*k≤S (t+4+k):=by
    intro k
    induction k with
    | zero => simpa using hstart
    | succ k ih =>
      have hh:=hnext (t+4+k)
      have he:t+4+(k+1)=t+4+k+1:=by omega
      rw [he]
      omega
  obtain ⟨d,L,hc⟩:=canonical_exists n hn
  let k:=9*(2*L+t+7)+1
  obtain ⟨e,W,hcan,_,hw⟩:=DecimalWidthGrowth.numeric_width_bounds n d L (t+4+k) hc
  obtain ⟨hW,hd,hlead,hv⟩:=hcan
  have hs:=wordSum_digit_bound e W hd
  have hmass: S (t+4+k)≤9*W:=by
    dsimp [S]
    rw [←hv,digitSum_value e W hd]
    exact hs
  have hlow:=hlin k
  dsimp [k] at hw hmass hlow
  omega

#print axioms carryCount_unbounded

end Fusion196.UniformSparseMassEscape
