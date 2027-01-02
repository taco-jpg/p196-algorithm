import NegativeDerivativeRegulator

namespace Fusion196.NegativePal8Relay
open Lychrel196 X07GuardBridge PaperX07Rigidity Fusion196.CompressedRankBridge
open Fusion196.RunDerivativeOracle (Run Good length Phi mask mask_cons maskWord)
open Fusion196.DerivativeNumericAdapter (rank bits9 connected_of_same_next)
open Fusion196.NegativeDerivativeOracle
open Fusion196.NegativeDerivativeRegulator (step_pal_mask Phi_append)
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem pow_pos (n : Nat) : 0<10^n := Nat.pow_pos (by decide)
private theorem pow_le (a b : Nat) (h:a≤b) : 10^a≤10^b :=
  Nat.pow_le_pow_right (by decide :0<10) h

def M (j h : Nat) := 2*j+h+1
def Z (j h : Nat) := 10^j*(10^h-1)
def R (k : Nat) := 10^(2*k-2)
def T0 (k : Nat) := 10^k
def V (k j h A B C : Nat) := A*R k*10^(M j h)-B-C*T0 k*Z j h

private theorem mask_id (j h:Nat) : bits9 j h (j+1) []=Z j h := by
  simp [bits9,Z,mask_cons,mask,maskWord,num]
private theorem rank_id (j h:Nat) : rank j h (j+1) []=M j h:=by
  simp [rank,length,M];omega
private theorem Z_bound (j h : Nat) : Z j h<10^(M j h-1):=by
  unfold Z M
  rw [show 2*j+h+1-1=j+(j+h) by omega,Nat.pow_add]
  have hh:10^h-1<10^(j+h):=by
    have hp:=pow_pos h
    have hm:=pow_le h (j+h) (by omega)
    omega
  exact Nat.mul_lt_mul_of_pos_left hh (pow_pos j)
private theorem Z_pal (j h:Nat) : paddedReverse (M j h-1) (Z j h)=Z j h:=by
  have hb:10^h-1<10^(h+j):=by
    have hp:=pow_pos h
    have he:=pow_le h (h+j) (by omega)
    omega
  have hrev:=reverse_low_zeros j (h+j) (10^h-1) hb
  have hrev':=reverse_high_zeros h j (10^h-1) (by have hp:=pow_pos h;omega)
  rw [reverse_nines] at hrev'
  rw [hrev'] at hrev
  unfold M Z
  rw [show 2*j+h+1-1=j+(h+j) by omega,hrev]

/-- One literal separated scaled-cap clock. p=5 or6 in the actual
relay (all coefficient widths below are checked directly), not
a formal coefficient orbit. -/
theorem scaled_step (k j h p b d A B C : Nat)
    (hk:2≤k) (hb:0<b) (hbp:b≤p) (hd:0<d) (hdp:d+1≤p)
    (hAlo:10^(p-1)<A) (hAhi:A<10^p) (hB:0<B) (hBhi:B<10^b)
    (hC:0<C) (hChi:C<10^d)
    (hj:b≤j) (hsep:d+k≤h) (hsep':d+k≤j+1) :
    step (V k j h A B C)=
      V k j h (A+10^(p-b)*Phi b B) (B+Phi p A) (C+10^(p-d-1)*Phi d C) := by
  let s:=2*k-2
  let a:=p+s
  let c:=d+k
  let AA:=A*R k
  let CC:=C*T0 k
  let n:=NN a AA B CC j h (j+1) []
  have hApos:0<A:=by have h:=pow_pos (p-1);omega
  have hAA:0<AA:=Nat.mul_pos hApos (pow_pos _)
  have hCC:0<CC:=Nat.mul_pos hC (pow_pos _)
  have hAAhi:AA<10^a:=by unfold AA a R s;rw [Nat.pow_add];exact Nat.mul_lt_mul_of_pos_right hAhi (pow_pos _)
  have hCChi:CC<10^c:=by unfold CC c T0;rw [Nat.pow_add];exact Nat.mul_lt_mul_of_pos_right hChi (pow_pos _)
  have hAAlo:10^(a-1)≤AA-1:=by
    have h1:10^(a-1)=10^(p-1)*R k:=by unfold a s R;rw [←Nat.pow_add];congr 1;omega
    rw [h1];have h2:=Nat.mul_lt_mul_of_pos_right hAlo (pow_pos s)
    change 10^(p-1)*10^s≤A*10^s-1
    omega
  have hr:Good c [(h,j+1)]:=⟨hsep,hsep',True.intro⟩
  have hZ:bits9 j h (j+1) []<10^(rank j h (j+1) []-1):=by rw [rank_id,mask_id];exact Z_bound j h
  have hpal:paddedReverse (rank j h (j+1) []-1) (bits9 j h (j+1) [])=bits9 j h (j+1) []:=by rw [rank_id,mask_id];exact Z_pal j h
  have hn:=whole_num a AA b B c CC j h (j+1) hAA hB hBhi hj hCC hCChi [] hr
  rw [rank_id,mask_id] at hn
  change n+B+CC*Z j h=AA*10^(M j h) at hn
  have he:=step_pal_mask a AA b B c CC j h (j+1) (by unfold a;omega)
    hAAlo hAAhi hB hBhi (by unfold a;omega) hj hCC hCChi (by unfold a c s;omega)
    [] hr hZ hpal
  rw [rank_id,mask_id] at he
  change step n+(B+Phi a AA)+(CC+10^(a+1-c)*Phi c CC)*Z j h=
    (AA+10^(a-b)*Phi b B)*10^(M j h) at he
  have hpA:Phi a AA=Phi p A:=by unfold a AA R s;exact Phi_append p (2*k-2) A hApos hAhi
  have hpC:Phi c CC=Phi d C:=by unfold c CC T0;exact Phi_append d k C hC hChi
  rw [hpA,hpC,show a+1-c=(p-d-1)+k by unfold a c s;omega,
    show a-b=p-b+s by unfold a;omega,Nat.pow_add,Nat.pow_add] at he
  have hAeq:AA+10^(p-b)*10^s*Phi b B=(A+10^(p-b)*Phi b B)*R k:=by
    unfold AA R s;rw [Nat.add_mul];ac_rfl
  have hCeq:CC+10^(p-d-1)*10^k*Phi d C=(C+10^(p-d-1)*Phi d C)*T0 k:=by unfold CC T0;rw [Nat.add_mul];ac_rfl
  rw [hAeq,hCeq] at he
  have hv:n=V k j h A B C:=by
    unfold V
    unfold AA CC at hn
    omega
  rw [←hv]
  unfold V
  omega

/-- The explicit five actual clocks from common negative source,
where the fifth is used only for same-next comparison. -/
def y0 (k j h:Nat):=V k j h 12100 10989 1199
def y1 (k j h:Nat):=V k j h 23199 11968 2288
def y2 (k j h:Nat):=V k j h 46288 22836 4466
def y3 (k j h:Nat):=V k j h 92466 44572 8822
def y4 (k j h:Nat):=V k j h 174922 88143 17534
def y5 (k j h:Nat):=V k j h 933042 958672 83963

theorem five_steps (k j h:Nat) (hk:2≤k) (hj:2*k+3≤j) (hh:k+5≤h) :
    step (y0 k j h)=y1 k j h ∧ step (y1 k j h)=y2 k j h ∧
    step (y2 k j h)=y3 k j h ∧ step (y3 k j h)=y4 k j h ∧ step (y4 k j h)=y5 k j h := by
  have h0:=scaled_step k j h 5 5 4 12100 10989 1199 hk (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
  have h1:=scaled_step k j h 5 5 4 23199 11968 2288 hk (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
  have h2:=scaled_step k j h 5 5 4 46288 22836 4466 hk (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
  have h3:=scaled_step k j h 5 5 4 92466 44572 8822 hk (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
  have h4:=scaled_step k j h 6 5 5 174922 88143 17534 hk (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
  rw [show 12100+10^(5-5)*Phi 5 10989=23199 by decide +kernel,
      show 10989+Phi 5 12100=11968 by decide +kernel,
      show 1199+10^(5-4-1)*Phi 4 1199=2288 by decide +kernel] at h0
  rw [show 23199+10^(5-5)*Phi 5 11968=46288 by decide +kernel,
      show 11968+Phi 5 23199=22836 by decide +kernel,
      show 2288+10^(5-4-1)*Phi 4 2288=4466 by decide +kernel] at h1
  rw [show 46288+10^(5-5)*Phi 5 22836=92466 by decide +kernel,
      show 22836+Phi 5 46288=44572 by decide +kernel,
      show 4466+10^(5-4-1)*Phi 4 4466=8822 by decide +kernel] at h2
  rw [show 92466+10^(5-5)*Phi 5 44572=174922 by decide +kernel,
      show 44572+Phi 5 92466=88143 by decide +kernel,
      show 8822+10^(5-4-1)*Phi 4 8822=17534 by decide +kernel] at h3
  rw [show 174922+10^(6-5)*Phi 5 88143=933042 by decide +kernel,
      show 88143+Phi 6 174922=958672 by decide +kernel,
      show 17534+10^(6-5-1)*Phi 5 17534=83963 by decide +kernel] at h4
  exact ⟨h0,h1,h2,h3,h4⟩

/-- Polynomial-looking numerical bounds proved with actual
decimal mask magnitudes; both inequalities apply to the full
positive literal numeral. -/
private theorem value_bounds (k j h A B C : Nat)
    (hk:2≤k) (hj:2*k+3≤j) (hA:0<A) (hBpos:0<B) (hB:B<1000000) (hC:C<100000) :
    (A*R k-1)*10^(M j h)≤V k j h A B C ∧
      V k j h A B C<A*R k*10^(M j h) := by
  have hM:6≤M j h:=by unfold M;omega
  have hBpow:1000000≤10^(M j h):=pow_le 6 _ hM
  have hCT:C*T0 k<10^(k+5):=by
    unfold T0
    rw [Nat.pow_add,show (10:Nat)^5=100000 by decide,Nat.mul_comm (10^k) 100000]
    exact Nat.mul_lt_mul_of_pos_right hC (pow_pos _)
  have hZhi:Z j h<10^(j+h):=by
    unfold Z
    rw [Nat.pow_add]
    exact Nat.mul_lt_mul_of_pos_left (by have hp:=pow_pos h;omega) (pow_pos j)
  have hCZ:C*T0 k*Z j h<10^(M j h-1):=by
    have ht:=Nat.mul_lt_mul_of_lt_of_le hCT (Nat.le_of_lt hZhi) (pow_pos _)
    rw [←Nat.pow_add] at ht
    exact Nat.lt_of_lt_of_le ht (pow_le _ _ (by unfold M;omega))
  have hBhi:B<10^(M j h-1):=by
    have hp:1000000≤10^(M j h-1):=pow_le 6 _ (by unfold M;omega)
    omega
  have hYpow:10^(M j h)=10^(M j h-1)*10:=by
    calc
      _=10^(M j h-1+1):=by congr 1 <;> omega
      _=_:=by rw [Nat.pow_succ]
  have hdiv:B+C*T0 k*Z j h<10^(M j h):=by rw [hYpow];omega
  have hAR:0<A*R k:=Nat.mul_pos hA (pow_pos _)
  have hp:=congrArg (fun x=>x*10^(M j h)) (Nat.sub_add_cancel (show 1≤A*R k by omega))
  simp only [Nat.add_mul,Nat.one_mul] at hp
  unfold V
  omega


def nS (k j h:Nat):=V k j h 2101 1001 201
def nL (k j h:Nat):=V k j h 11110 1100 99

theorem entry_steps (k j h:Nat) (hk:2≤k) (hj:2*k+3≤j) (hh:k+5≤h) :
    step (nS k j h)=y0 k j h ∧ step (nL k j h)=y0 k j h := by
  have h0:=scaled_step k j h 4 4 3 2101 1001 201 hk
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
  have h1:=scaled_step k j h 5 5 2 11110 1100 99 hk
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
  rw [show 2101+10^(4-4)*Phi 4 1001=12100 by decide +kernel,
      show 1001+Phi 4 2101=10989 by decide +kernel,
      show 201+10^(4-3-1)*Phi 3 201=1199 by decide +kernel] at h0
  rw [show 11110+10^(5-5)*Phi 5 1100=12100 by decide +kernel,
      show 1100+Phi 5 11110=10989 by decide +kernel,
      show 99+10^(5-2-1)*Phi 2 99=1199 by decide +kernel] at h1
  exact ⟨h0,h1⟩

/-- Each intermediate remains in the actual safe orbit. These
inequalities use the exact numerical next, not raw-head intuition. -/
theorem safe_relay (k j h:Nat) (hk:2≤k) (hj:2*k+3≤j) (hh:k+5≤h) :
    ¬Palindrome (nS k j h) ∧ ¬Palindrome (nL k j h) ∧
    ¬Palindrome (y0 k j h) ∧ ¬Palindrome (y1 k j h) ∧ ¬Palindrome (y2 k j h) ∧
    ¬Palindrome (y3 k j h) ∧ ¬Palindrome (y4 k j h) := by
  have h0:=value_bounds k j h 2101 1001 201 hk hj (by decide) (by decide) (by decide) (by decide)
  have h1:=value_bounds k j h 11110 1100 99 hk hj (by decide) (by decide) (by decide) (by decide)
  have h2:=value_bounds k j h 12100 10989 1199 hk hj (by decide) (by decide) (by decide) (by decide)
  have h3:=value_bounds k j h 23199 11968 2288 hk hj (by decide) (by decide) (by decide) (by decide)
  have h4:=value_bounds k j h 46288 22836 4466 hk hj (by decide) (by decide) (by decide) (by decide)
  have h5:=value_bounds k j h 92466 44572 8822 hk hj (by decide) (by decide) (by decide) (by decide)
  have h6:=value_bounds k j h 174922 88143 17534 hk hj (by decide) (by decide) (by decide) (by decide)
  have h7:=value_bounds k j h 933042 958672 83963 hk hj (by decide) (by decide) (by decide) (by decide)
  obtain ⟨eS,eL⟩:=entry_steps k j h hk hj hh
  obtain ⟨e0,e1,e2,e3,e4⟩:=five_steps k j h hk hj hh
  -- Group the same physical high power in all inequalities.
  let W:=R k*10^(M j h)
  have hW:0<W:=Nat.mul_pos (pow_pos _) (pow_pos _)
  have hR:1≤R k:=pow_pos _
  have hRM:10^(M j h)≤W:=by
    have he:=Nat.mul_le_mul_right (10^(M j h)) hR
    simpa [W] using he
  have lower (A n : Nat) (hAp:0<A)
      (he:(A*R k-1)*10^(M j h)≤n) : A*W≤n+10^(M j h):=by
    have hAR:0<A*R k:=Nat.mul_pos hAp (pow_pos _)
    have hb:=congrArg (fun t=>t*10^(M j h))
      (Nat.sub_add_cancel (show 1≤A*R k by omega))
    simp only [Nat.add_mul,Nat.one_mul,Nat.mul_assoc] at hb
    unfold W
    omega
  have e0l:=lower 2101 (nS k j h) (by decide) h0.1
  have e1l:=lower 11110 (nL k j h) (by decide) h1.1
  have e2l:=lower 12100 (y0 k j h) (by decide) h2.1
  have e3l:=lower 23199 (y1 k j h) (by decide) h3.1
  have e4l:=lower 46288 (y2 k j h) (by decide) h4.1
  have e5l:=lower 92466 (y3 k j h) (by decide) h5.1
  have e6l:=lower 174922 (y4 k j h) (by decide) h6.1
  have e7l:=lower 933042 (y5 k j h) (by decide) h7.1
  have u0:nS k j h<2101*W:=by simpa [W,Nat.mul_assoc,nS] using h0.2
  have u1:nL k j h<11110*W:=by simpa [W,Nat.mul_assoc,nL] using h1.2
  have u2:y0 k j h<12100*W:=by simpa [W,Nat.mul_assoc,y0] using h2.2
  have u3:y1 k j h<23199*W:=by simpa [W,Nat.mul_assoc,y1] using h3.2
  have u4:y2 k j h<46288*W:=by simpa [W,Nat.mul_assoc,y2] using h4.2
  have u5:y3 k j h<92466*W:=by simpa [W,Nat.mul_assoc,y3] using h5.2
  have u6:y4 k j h<174922*W:=by simpa [W,Nat.mul_assoc,y4] using h6.2
  have safe (n m:Nat) (he:step n=m) (hn:m≠n+n) : ¬Palindrome n:=by
    intro hp;unfold Palindrome at hp;unfold step at he;rw [hp] at he;exact hn he.symm
  exact ⟨safe _ _ eS (by omega),safe _ _ eL (by omega),safe _ _ e0 (by omega),
    safe _ _ e1 (by omega),safe _ _ e2 (by omega),safe _ _ e3 (by omega),safe _ _ e4 (by omega)⟩

#print axioms entry_steps
#print axioms safe_relay
#print axioms scaled_step
#print axioms five_steps
end Fusion196.NegativePal8Relay
