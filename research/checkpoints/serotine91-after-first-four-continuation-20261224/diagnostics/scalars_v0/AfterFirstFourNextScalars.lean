import P196.Foundations.LychrelDigitSums
namespace P196.LocalDiagnostics.AfterFirstFourNextScalars
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem next_four_scalar
    (v t r q eta theta phi ul tl rl : Nat)
    (_heta : eta≤1) (_htheta : theta≤1) (_hphi : phi≤1)
    (_hv : v≤18) (_ht : t≤18) (_hr : r≤18)
    (_hUB : 1=(v+eta)/10) (_hTB : 1=(t+theta)/10) (_hRB : 1=(r+phi)/10)
    (_hUL : ul=v/10) (_hTL : tl=t/10) (_hRL : rl=r/10)
    (_hUT : t+10*(ul+1)=2*v+eta)
    (_hTR : r+10*(tl+1)=2*t+theta)
    (_hRQ : q+10*(rl+1)=2*r+phi)
    (hQ : q=0 ∨ q=1 ∨ q=2 ∨ q=4 ∨ q=9) :
    (v=9 ∨ v=14 ∨ v=17 ∨ v=18) ∧
    ((v=9 ∧ t=9 ∧ r=9 ∧ q=9 ∧ eta=1 ∧ theta=1 ∧ phi=1 ∧ ul=0 ∧ tl=0 ∧ rl=0) ∨
     (v=14 ∧ t=9 ∧ r=9 ∧ q=9 ∧ eta=1 ∧ theta=1 ∧ phi=1 ∧ ul=1 ∧ tl=0 ∧ rl=0) ∨
     (v=17 ∧ t=14 ∧ r=9 ∧ q=9 ∧ eta=0 ∧ theta=1 ∧ phi=1 ∧ ul=1 ∧ tl=1 ∧ rl=0) ∨
     (v=17 ∧ t=15 ∧ r=10 ∧ q=0 ∧ eta=1 ∧ theta=0 ∧ phi=0 ∧ ul=1 ∧ tl=1 ∧ rl=1) ∨
     (v=17 ∧ t=15 ∧ r=10 ∧ q=1 ∧ eta=1 ∧ theta=0 ∧ phi=1 ∧ ul=1 ∧ tl=1 ∧ rl=1) ∨
     (v=17 ∧ t=15 ∧ r=11 ∧ q=2 ∧ eta=1 ∧ theta=1 ∧ phi=0 ∧ ul=1 ∧ tl=1 ∧ rl=1) ∨
     (v=18 ∧ t=16 ∧ r=12 ∧ q=4 ∧ eta=0 ∧ theta=0 ∧ phi=0 ∧ ul=1 ∧ tl=1 ∧ rl=1) ∨
     (v=18 ∧ t=17 ∧ r=14 ∧ q=9 ∧ eta=1 ∧ theta=0 ∧ phi=1 ∧ ul=1 ∧ tl=1 ∧ rl=1)) := by
  by_cases hv9 : v≤9
  ·
    have h_v : v=9 := by omega
    have h_t : t=9 := by omega
    have h_r : r=9 := by omega
    have h_q : q=9 := by omega
    have h_eta : eta=1 := by omega
    have h_theta : theta=1 := by omega
    have h_phi : phi=1 := by omega
    have h_ul : ul=0 := by omega
    have h_tl : tl=0 := by omega
    have h_rl : rl=0 := by omega
    exact ⟨Or.inl (h_v),Or.inl (⟨h_v,h_t,h_r,h_q,h_eta,h_theta,h_phi,h_ul,h_tl,h_rl⟩)⟩
  · have hul1 : ul=1 := by omega
    by_cases ht9 : t≤9
    ·
      have h_v : v=14 := by omega
      have h_t : t=9 := by omega
      have h_r : r=9 := by omega
      have h_q : q=9 := by omega
      have h_eta : eta=1 := by omega
      have h_theta : theta=1 := by omega
      have h_phi : phi=1 := by omega
      have h_ul : ul=1 := by omega
      have h_tl : tl=0 := by omega
      have h_rl : rl=0 := by omega
      exact ⟨Or.inr (Or.inl (h_v)),Or.inr (Or.inl (⟨h_v,h_t,h_r,h_q,h_eta,h_theta,h_phi,h_ul,h_tl,h_rl⟩))⟩
    · have htl1 : tl=1 := by omega
      by_cases hr9 : r≤9
      ·
        have h_v : v=17 := by omega
        have h_t : t=14 := by omega
        have h_r : r=9 := by omega
        have h_q : q=9 := by omega
        have h_eta : eta=0 := by omega
        have h_theta : theta=1 := by omega
        have h_phi : phi=1 := by omega
        have h_ul : ul=1 := by omega
        have h_tl : tl=1 := by omega
        have h_rl : rl=0 := by omega
        exact ⟨Or.inr (Or.inr (Or.inl (h_v))),Or.inr (Or.inr (Or.inl (⟨h_v,h_t,h_r,h_q,h_eta,h_theta,h_phi,h_ul,h_tl,h_rl⟩)))⟩
      · have hrl1 : rl=1 := by omega
        rcases hQ with hq0 | hq1 | hq2 | hq4 | hq9
        ·
          have h_v : v=17 := by omega
          have h_t : t=15 := by omega
          have h_r : r=10 := by omega
          have h_q : q=0 := by omega
          have h_eta : eta=1 := by omega
          have h_theta : theta=0 := by omega
          have h_phi : phi=0 := by omega
          have h_ul : ul=1 := by omega
          have h_tl : tl=1 := by omega
          have h_rl : rl=1 := by omega
          exact ⟨Or.inr (Or.inr (Or.inl (h_v))),Or.inr (Or.inr (Or.inr (Or.inl (⟨h_v,h_t,h_r,h_q,h_eta,h_theta,h_phi,h_ul,h_tl,h_rl⟩))))⟩
        ·
          have h_v : v=17 := by omega
          have h_t : t=15 := by omega
          have h_r : r=10 := by omega
          have h_q : q=1 := by omega
          have h_eta : eta=1 := by omega
          have h_theta : theta=0 := by omega
          have h_phi : phi=1 := by omega
          have h_ul : ul=1 := by omega
          have h_tl : tl=1 := by omega
          have h_rl : rl=1 := by omega
          exact ⟨Or.inr (Or.inr (Or.inl (h_v))),Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨h_v,h_t,h_r,h_q,h_eta,h_theta,h_phi,h_ul,h_tl,h_rl⟩)))))⟩
        ·
          have h_v : v=17 := by omega
          have h_t : t=15 := by omega
          have h_r : r=11 := by omega
          have h_q : q=2 := by omega
          have h_eta : eta=1 := by omega
          have h_theta : theta=1 := by omega
          have h_phi : phi=0 := by omega
          have h_ul : ul=1 := by omega
          have h_tl : tl=1 := by omega
          have h_rl : rl=1 := by omega
          exact ⟨Or.inr (Or.inr (Or.inl (h_v))),Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨h_v,h_t,h_r,h_q,h_eta,h_theta,h_phi,h_ul,h_tl,h_rl⟩))))))⟩
        ·
          have h_v : v=18 := by omega
          have h_t : t=16 := by omega
          have h_r : r=12 := by omega
          have h_q : q=4 := by omega
          have h_eta : eta=0 := by omega
          have h_theta : theta=0 := by omega
          have h_phi : phi=0 := by omega
          have h_ul : ul=1 := by omega
          have h_tl : tl=1 := by omega
          have h_rl : rl=1 := by omega
          exact ⟨Or.inr (Or.inr (Or.inr (h_v))),Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨h_v,h_t,h_r,h_q,h_eta,h_theta,h_phi,h_ul,h_tl,h_rl⟩)))))))⟩
        ·
          have h_v : v=18 := by omega
          have h_t : t=17 := by omega
          have h_r : r=14 := by omega
          have h_q : q=9 := by omega
          have h_eta : eta=1 := by omega
          have h_theta : theta=0 := by omega
          have h_phi : phi=1 := by omega
          have h_ul : ul=1 := by omega
          have h_tl : tl=1 := by omega
          have h_rl : rl=1 := by omega
          exact ⟨Or.inr (Or.inr (Or.inr (h_v))),Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨h_v,h_t,h_r,h_q,h_eta,h_theta,h_phi,h_ul,h_tl,h_rl⟩)))))))⟩

private theorem next_seven_scalar
    (v t r q eta theta phi ul tl rl : Nat)
    (_heta : eta≤1) (_htheta : theta≤1) (_hphi : phi≤1)
    (_hv : v≤18) (_ht : t≤18) (_hr : r≤18)
    (_hUB : 0=(v+eta)/10) (_hTB : 1=(t+theta)/10) (_hRB : 1=(r+phi)/10)
    (_hUL : ul=v/10) (_hTL : tl=(t+1)/10) (_hRL : rl=r/10)
    (_hUT : t+10*ul=2*v+eta)
    (_hTR : r+10*(tl+1)=2*t+1+theta)
    (_hRQ : q+10*(rl+1)=2*r+phi)
    (hQ : q=0 ∨ q=1 ∨ q=2 ∨ q=4 ∨ q=9) :
    (v=7 ∨ v=8) ∧
    ((v=7 ∧ t=14 ∧ r=9 ∧ q=9 ∧ eta=0 ∧ theta=0 ∧ phi=1 ∧ ul=0 ∧ tl=1 ∧ rl=0) ∨
     (v=7 ∧ t=14 ∧ r=10 ∧ q=0 ∧ eta=0 ∧ theta=1 ∧ phi=0 ∧ ul=0 ∧ tl=1 ∧ rl=1) ∨
     (v=7 ∧ t=14 ∧ r=10 ∧ q=1 ∧ eta=0 ∧ theta=1 ∧ phi=1 ∧ ul=0 ∧ tl=1 ∧ rl=1) ∨
     (v=7 ∧ t=15 ∧ r=11 ∧ q=2 ∧ eta=1 ∧ theta=0 ∧ phi=0 ∧ ul=0 ∧ tl=1 ∧ rl=1) ∨
     (v=7 ∧ t=15 ∧ r=12 ∧ q=4 ∧ eta=1 ∧ theta=1 ∧ phi=0 ∧ ul=0 ∧ tl=1 ∧ rl=1) ∨
     (v=8 ∧ t=16 ∧ r=14 ∧ q=9 ∧ eta=0 ∧ theta=1 ∧ phi=1 ∧ ul=0 ∧ tl=1 ∧ rl=1)) := by
  have hv9 : v≤9 := by omega
  have hul0 : ul=0 := by omega
  have ht10 : 10≤t := by
    by_cases ht9 : t≤9
    · have htEq : t=9 := by omega
      have htl1 : tl=1 := by omega
      have hr0 : r=0 := by omega
      omega
    · omega
  have htl1 : tl=1 := by omega
  by_cases hr9 : r≤9
  ·
    have h_v : v=7 := by omega
    have h_t : t=14 := by omega
    have h_r : r=9 := by omega
    have h_q : q=9 := by omega
    have h_eta : eta=0 := by omega
    have h_theta : theta=0 := by omega
    have h_phi : phi=1 := by omega
    have h_ul : ul=0 := by omega
    have h_tl : tl=1 := by omega
    have h_rl : rl=0 := by omega
    exact ⟨Or.inl (h_v),Or.inl (⟨h_v,h_t,h_r,h_q,h_eta,h_theta,h_phi,h_ul,h_tl,h_rl⟩)⟩
  · have hrl1 : rl=1 := by omega
    rcases hQ with hq0 | hq1 | hq2 | hq4 | hq9
    ·
      have h_v : v=7 := by omega
      have h_t : t=14 := by omega
      have h_r : r=10 := by omega
      have h_q : q=0 := by omega
      have h_eta : eta=0 := by omega
      have h_theta : theta=1 := by omega
      have h_phi : phi=0 := by omega
      have h_ul : ul=0 := by omega
      have h_tl : tl=1 := by omega
      have h_rl : rl=1 := by omega
      exact ⟨Or.inl (h_v),Or.inr (Or.inl (⟨h_v,h_t,h_r,h_q,h_eta,h_theta,h_phi,h_ul,h_tl,h_rl⟩))⟩
    ·
      have h_v : v=7 := by omega
      have h_t : t=14 := by omega
      have h_r : r=10 := by omega
      have h_q : q=1 := by omega
      have h_eta : eta=0 := by omega
      have h_theta : theta=1 := by omega
      have h_phi : phi=1 := by omega
      have h_ul : ul=0 := by omega
      have h_tl : tl=1 := by omega
      have h_rl : rl=1 := by omega
      exact ⟨Or.inl (h_v),Or.inr (Or.inr (Or.inl (⟨h_v,h_t,h_r,h_q,h_eta,h_theta,h_phi,h_ul,h_tl,h_rl⟩)))⟩
    ·
      have h_v : v=7 := by omega
      have h_t : t=15 := by omega
      have h_r : r=11 := by omega
      have h_q : q=2 := by omega
      have h_eta : eta=1 := by omega
      have h_theta : theta=0 := by omega
      have h_phi : phi=0 := by omega
      have h_ul : ul=0 := by omega
      have h_tl : tl=1 := by omega
      have h_rl : rl=1 := by omega
      exact ⟨Or.inl (h_v),Or.inr (Or.inr (Or.inr (Or.inl (⟨h_v,h_t,h_r,h_q,h_eta,h_theta,h_phi,h_ul,h_tl,h_rl⟩))))⟩
    ·
      have h_v : v=7 := by omega
      have h_t : t=15 := by omega
      have h_r : r=12 := by omega
      have h_q : q=4 := by omega
      have h_eta : eta=1 := by omega
      have h_theta : theta=1 := by omega
      have h_phi : phi=0 := by omega
      have h_ul : ul=0 := by omega
      have h_tl : tl=1 := by omega
      have h_rl : rl=1 := by omega
      exact ⟨Or.inl (h_v),Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨h_v,h_t,h_r,h_q,h_eta,h_theta,h_phi,h_ul,h_tl,h_rl⟩)))))⟩
    ·
      have h_v : v=8 := by omega
      have h_t : t=16 := by omega
      have h_r : r=14 := by omega
      have h_q : q=9 := by omega
      have h_eta : eta=0 := by omega
      have h_theta : theta=1 := by omega
      have h_phi : phi=1 := by omega
      have h_ul : ul=0 := by omega
      have h_tl : tl=1 := by omega
      have h_rl : rl=1 := by omega
      exact ⟨Or.inr (h_v),Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨h_v,h_t,h_r,h_q,h_eta,h_theta,h_phi,h_ul,h_tl,h_rl⟩)))))⟩

private theorem next_eight_scalar
    (v t r q eta theta phi ul tl rl : Nat)
    (_heta : eta≤1) (_htheta : theta≤1) (_hphi : phi≤1)
    (_hv : v≤18) (_ht : t≤18) (_hr : r≤18)
    (_hv13 : v≤13)
    (_hUB : 1=(v+eta)/10) (_hTB : 0=(t+theta)/10) (_hRB : 1=(r+phi)/10)
    (_hUL : ul=v/10) (_hTL : tl=(t+1)/10) (_hRL : rl=(r+1)/10)
    (_hUT : t+10*(ul+1)=2*v+eta)
    (_hTR : r+10*tl=2*t+1+theta)
    (_hRQ : q+10*(rl+1)=2*r+1+phi)
    (hQ : q=0 ∨ q=1 ∨ q=2 ∨ q=4 ∨ q=9) :
    (v=9 ∨ v=12 ∨ v=13) ∧
    ((v=9 ∧ t=9 ∧ r=9 ∧ q=0 ∧ eta=1 ∧ theta=0 ∧ phi=1 ∧ ul=0 ∧ tl=1 ∧ rl=1) ∨
     (v=12 ∧ t=4 ∧ r=9 ∧ q=0 ∧ eta=0 ∧ theta=0 ∧ phi=1 ∧ ul=1 ∧ tl=0 ∧ rl=1) ∨
     (v=12 ∧ t=4 ∧ r=10 ∧ q=1 ∧ eta=0 ∧ theta=1 ∧ phi=0 ∧ ul=1 ∧ tl=0 ∧ rl=1) ∨
     (v=12 ∧ t=4 ∧ r=10 ∧ q=2 ∧ eta=0 ∧ theta=1 ∧ phi=1 ∧ ul=1 ∧ tl=0 ∧ rl=1) ∨
     (v=12 ∧ t=5 ∧ r=11 ∧ q=4 ∧ eta=1 ∧ theta=0 ∧ phi=1 ∧ ul=1 ∧ tl=0 ∧ rl=1) ∨
     (v=13 ∧ t=6 ∧ r=14 ∧ q=9 ∧ eta=0 ∧ theta=1 ∧ phi=0 ∧ ul=1 ∧ tl=0 ∧ rl=1)) := by
  by_cases hv9 : v≤9
  ·
    have h_v : v=9 := by omega
    have h_t : t=9 := by omega
    have h_r : r=9 := by omega
    have h_q : q=0 := by omega
    have h_eta : eta=1 := by omega
    have h_theta : theta=0 := by omega
    have h_phi : phi=1 := by omega
    have h_ul : ul=0 := by omega
    have h_tl : tl=1 := by omega
    have h_rl : rl=1 := by omega
    exact ⟨Or.inl (h_v),Or.inl (⟨h_v,h_t,h_r,h_q,h_eta,h_theta,h_phi,h_ul,h_tl,h_rl⟩)⟩
  · have hul1 : ul=1 := by omega
    have ht7 : t≤7 := by omega
    have htl0 : tl=0 := by omega
    have hrl1 : rl=1 := by omega
    rcases hQ with hq0 | hq1 | hq2 | hq4 | hq9
    ·
      have h_v : v=12 := by omega
      have h_t : t=4 := by omega
      have h_r : r=9 := by omega
      have h_q : q=0 := by omega
      have h_eta : eta=0 := by omega
      have h_theta : theta=0 := by omega
      have h_phi : phi=1 := by omega
      have h_ul : ul=1 := by omega
      have h_tl : tl=0 := by omega
      have h_rl : rl=1 := by omega
      exact ⟨Or.inr (Or.inl (h_v)),Or.inr (Or.inl (⟨h_v,h_t,h_r,h_q,h_eta,h_theta,h_phi,h_ul,h_tl,h_rl⟩))⟩
    ·
      have h_v : v=12 := by omega
      have h_t : t=4 := by omega
      have h_r : r=10 := by omega
      have h_q : q=1 := by omega
      have h_eta : eta=0 := by omega
      have h_theta : theta=1 := by omega
      have h_phi : phi=0 := by omega
      have h_ul : ul=1 := by omega
      have h_tl : tl=0 := by omega
      have h_rl : rl=1 := by omega
      exact ⟨Or.inr (Or.inl (h_v)),Or.inr (Or.inr (Or.inl (⟨h_v,h_t,h_r,h_q,h_eta,h_theta,h_phi,h_ul,h_tl,h_rl⟩)))⟩
    ·
      have h_v : v=12 := by omega
      have h_t : t=4 := by omega
      have h_r : r=10 := by omega
      have h_q : q=2 := by omega
      have h_eta : eta=0 := by omega
      have h_theta : theta=1 := by omega
      have h_phi : phi=1 := by omega
      have h_ul : ul=1 := by omega
      have h_tl : tl=0 := by omega
      have h_rl : rl=1 := by omega
      exact ⟨Or.inr (Or.inl (h_v)),Or.inr (Or.inr (Or.inr (Or.inl (⟨h_v,h_t,h_r,h_q,h_eta,h_theta,h_phi,h_ul,h_tl,h_rl⟩))))⟩
    ·
      have h_v : v=12 := by omega
      have h_t : t=5 := by omega
      have h_r : r=11 := by omega
      have h_q : q=4 := by omega
      have h_eta : eta=1 := by omega
      have h_theta : theta=0 := by omega
      have h_phi : phi=1 := by omega
      have h_ul : ul=1 := by omega
      have h_tl : tl=0 := by omega
      have h_rl : rl=1 := by omega
      exact ⟨Or.inr (Or.inl (h_v)),Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨h_v,h_t,h_r,h_q,h_eta,h_theta,h_phi,h_ul,h_tl,h_rl⟩)))))⟩
    ·
      have h_v : v=13 := by omega
      have h_t : t=6 := by omega
      have h_r : r=14 := by omega
      have h_q : q=9 := by omega
      have h_eta : eta=0 := by omega
      have h_theta : theta=1 := by omega
      have h_phi : phi=0 := by omega
      have h_ul : ul=1 := by omega
      have h_tl : tl=0 := by omega
      have h_rl : rl=1 := by omega
      exact ⟨Or.inr (Or.inr (h_v)),Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨h_v,h_t,h_r,h_q,h_eta,h_theta,h_phi,h_ul,h_tl,h_rl⟩)))))⟩

private theorem incoming_offset_scalar
    (a e al b bn c : Nat)
    (_hb : b≤1) (_hbn : bn≤1) (_hal : al≤1)
    (_hBack : b=(a+bn)/10)
    (_hBalance : e+10*al=a+c+b)
    (_hLower : c≤e) (_hUpper : e≤c+9) :
    a+c=e+9*b ∧ al=b := by
  by_cases hb0 : b=0
  · have hal0 : al=0 := by omega
    exact ⟨by omega,by omega⟩
  · have hb1 : b=1 := by omega
    have hal1 : al=1 := by omega
    exact ⟨by omega,by omega⟩

private theorem next_four_e_scalar
    (v e el ebn : Nat)
    (_hel : el≤1) (_hebn : ebn≤1)
    (_hBack : 0=(e+ebn)/10) (_hBalance : v+10*el=e+10)
    (hV : v=9 ∨ v=14 ∨ v=17 ∨ v=18) :
    (v=9 ∧ e=9 ∧ el=1 ∧ ebn=0) ∨
    (v=14 ∧ e=4 ∧ el=0) ∨
    (v=17 ∧ e=7 ∧ el=0) ∨
    (v=18 ∧ e=8 ∧ el=0) := by
  rcases hV with h9 | h14 | h17 | h18
  · exact Or.inl ⟨h9,by omega,by omega,by omega⟩
  · exact Or.inr (Or.inl ⟨h14,by omega,by omega⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h17,by omega,by omega⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨h18,by omega,by omega⟩))

private theorem next_four_phase_four_a_scalar
    (v e a al abn : Nat)
    (_ha : a≤18) (_habn : abn≤1) (_hBack : 1=(a+abn)/10)
    (_hLow : al=a/10) (_hBalance : e+10*al=a)
    (hPair : (v=9 ∧ e=9) ∨ (v=14 ∧ e=4) ∨
      (v=17 ∧ e=7) ∨ (v=18 ∧ e=8)) :
    a=v ∧ al=v/10 ∧ (v=9 → abn=1) := by
  rcases hPair with ⟨h9,he9⟩ | ⟨h14,he4⟩ | ⟨h17,he7⟩ | ⟨h18,he8⟩
  · exact ⟨by omega,by omega,by intro _; omega⟩
  · exact ⟨by omega,by omega,by intro h; omega⟩
  · exact ⟨by omega,by omega,by intro h; omega⟩
  · exact ⟨by omega,by omega,by intro h; omega⟩

private theorem next_seven_e_scalar
    (v e el eb ebn : Nat)
    (_he13 : e≤13) (heb : eb≤1) (hebn : ebn≤1) (hel : el≤1)
    (hBack : eb=(e+ebn)/10) (hBalance : v+10*el=e+2+eb)
    (hV : v=7 ∨ v=8) :
    e+2=v ∧ eb=0 ∧ el=0 := by
  have hvLow : 2≤v := by rcases hV with h7 | h8 <;> omega
  have hvHigh : v≤2+9 := by rcases hV with h7 | h8 <;> omega
  obtain ⟨hEq,hLow⟩ := incoming_offset_scalar e v el eb ebn 2
    heb hebn hel hBack hBalance hvLow hvHigh
  have heb0 : eb=0 := by rcases hV with h7 | h8 <;> omega
  exact ⟨by omega,heb0,by omega⟩

private theorem next_eight_e_scalar
    (v e el eb ebn : Nat)
    (_he13 : e≤13) (_heb : eb≤1) (_hebn : ebn≤1) (_hel : el≤1)
    (_hBack : eb=(e+ebn)/10) (_hBalance : v+10*el=e+3+eb)
    (hV : v=9 ∨ v=12 ∨ v=13) :
    (v=9 ∧ e=6 ∧ eb=0 ∧ el=0) ∨
    (v=12 ∧ e=9 ∧ eb=0 ∧ ebn=0 ∧ el=0) ∨
    (v=13 ∧ e=9 ∧ eb=1 ∧ ebn=1 ∧ el=0) := by
  rcases hV with h9 | h12 | h13
  · exact Or.inl ⟨h9,by omega,by omega,by omega⟩
  · exact Or.inr (Or.inl ⟨h12,by omega,by omega,by omega,by omega⟩)
  · exact Or.inr (Or.inr ⟨h13,by omega,by omega,by omega,by omega⟩)

end P196.LocalDiagnostics.AfterFirstFourNextScalars
