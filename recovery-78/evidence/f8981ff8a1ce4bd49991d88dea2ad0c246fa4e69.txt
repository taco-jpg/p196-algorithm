import P196.Dynamics.CommonFutures.ComplementFactors.RankEdge

/-! Finite same-rank repicks in the exact complement-factor component.
   Literal forward steps only; no infinite recurrence is claimed. -/
namespace Fusion196.ComplementFactorRepick
open Lychrel196 DecimalDigits Fusion196.AdjacentBlockAlias
open Fusion196.Pal5ComplementAncestor (geom geom_add geom_power)
open Fusion196.ComplementFactorRankEdge (constant constant_value)
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def ok (e : Nat) : Prop := e=1 ∨ e=2 ∨ e=4
def R (d : Nat) : Nat := 10^(d+2)
def S (d : Nat) : Nat := 10^(d+1)
def G (d : Nat) : Nat := geom 10 d
def J (d : Nat) : Nat := geom 10 (d+1)
def P (d : Nat) : Nat := 10^d

theorem powers (d : Nat) : S d=10*P d ∧ R d=10*S d ∧ J d=10*G d+1 ∧ P d=9*G d+1 := by
  have hg := geom_power 10 d (by decide)
  refine ⟨?_,?_,?_,?_⟩
  · simp [S,P,Nat.pow_succ,Nat.mul_comm]
  · simp [R,S,Nat.pow_succ,Nat.mul_comm]
  · simp [J,G,geom,Nat.add_comm]
  · simpa [P,G] using hg.symm

def low (e d : Nat) : Nat → Nat := cat (constant e) d (blk (89+2*e))
def mid (e d : Nat) : Nat → Nat := cat (constant (9-2*e)) (d+1) (blk (10-2*e))
def high (e _d : Nat) : Nat → Nat := cat (blk (20*e)) 2 (constant e)
def word (e d : Nat) : Nat → Nat :=
  cat (low e d) (d+2) (cat (mid e d) (d+2) (high e d))
def L (d : Nat) : Nat := (d+2)+((d+2)+(d+2))
def Y (e d : Nat) : Nat := value (word e d) (L d)

def lv (e d : Nat) : Nat := e*G d+P d*(89+2*e)
def mv (e d : Nat) : Nat := (9-2*e)*J d+S d*(10-2*e)
def hv (e d : Nat) : Nat := 20*e+100*(e*G d)
def lr (e d : Nat) : Nat := (20*e-1)+100*(e*G d)
def mr (e d : Nat) : Nat := (10-2*e)+10*((9-2*e)*J d)
def hr (e d : Nat) : Nat := e*G d+P d*(2*e)

theorem c_rev (e d : Nat) :
    value (reflected (constant e) d) d=e*geom 10 d :=
  constant_value e d

theorem blocks (e d : Nat) (he : ok e) :
    value (low e d) (d+2)=lv e d ∧
    value (mid e d) (d+2)=mv e d ∧
    value (high e d) (d+2)=hv e d ∧
    value (reflected (low e d) (d+2)) (d+2)=lr e d ∧
    value (reflected (mid e d) (d+2)) (d+2)=mr e d ∧
    value (reflected (high e d) (d+2)) (d+2)=hr e d := by
  have h1 : d+2=(d+1)+1 := by omega
  have h2 : d+2=2+d := by omega
  have a : value (blk (89+2*e)) 2=89+2*e := by
    rcases he with a|a|a <;> rw [a] <;> decide
  have ar : value (reflected (blk (89+2*e)) 2) 2=20*e-1 := by
    rcases he with a|a|a <;> rw [a] <;> decide
  have b : value (blk (10-2*e)) 1=10-2*e := by
    rcases he with a|a|a <;> rw [a] <;> decide
  have br : value (reflected (blk (10-2*e)) 1) 1=10-2*e := by
    rcases he with a|a|a <;> rw [a] <;> decide
  have c : value (blk (20*e)) 2=20*e := by
    rcases he with a|a|a <;> rw [a] <;> decide
  have cr : value (reflected (blk (20*e)) 2) 2=2*e := by
    rcases he with a|a|a <;> rw [a] <;> decide
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · simp [low,lv,valCat,constant_value,G,P,a]
  · rw [h1]
    simp [mid,mv,valCat,constant_value,J,S,b]
  · rw [h2]
    simp [high,hv,valCat,constant_value,G,c]
  · simp [low,lr,revValCat,c_rev,G,ar]
  · rw [h1]
    simp [mid,mr,revValCat,c_rev,J,br]
  · rw [h2]
    simp [high,hr,revValCat,c_rev,G,P,cr]

theorem bounded (e d : Nat) (he : ok e) :
    ∀ i,i<L d → word e d i≤9 := by
  have hc : e≤9 := by rcases he with a|a|a <;> omega
  have hm : 9-2*e≤9 := by omega
  have h1 : d+2=(d+1)+1 := by omega
  have h2 : d+2=2+d := by omega
  unfold L word
  apply catBound
  · exact catBound (by simp [constant,hc]) (blkBound _ _)
  · apply catBound
    · rw [h1]
      exact catBound (by simp [constant,hm]) (blkBound _ _)
    · rw [h2]
      exact catBound (blkBound _ _) (by simp [constant,hc])

theorem leading (e d : Nat) (he : ok e) (hd : 0<d) :
    0<word e d (L d-1) := by
  have hp : 0<e := by rcases he with a|a|a <;> omega
  have h2 : d+2=2+d := by omega
  unfold word L
  apply catLead (by omega)
  apply catLead (by omega)
  rw [h2]
  exact catLead hd (by simp [constant,hp])

theorem yval (e d : Nat) (he : ok e) :
    Y e d=lv e d+R d*(mv e d+R d*hv e d) := by
  have ⟨a,b,c,_,_,_⟩ := blocks e d he
  simp [Y,word,L,valCat,R,a,b,c]

theorem yrev (e d : Nat) (he : ok e) (hd : 0<d) :
    reverse10 (Y e d)=hr e d+R d*(mr e d+R d*lr e d) := by
  have ⟨_,_,_,a,b,c⟩ := blocks e d he
  unfold Y
  rw [reverse10_value _ _ (bounded e d he) (Or.inr (leading e d he hd))]
  simp only [word,L,revValCat,a,b,c,R,Nat.pow_add,Nat.mul_add]
  ac_rfl

theorem block_sums (e d : Nat) (he : e=1 ∨ e=2) :
    lv e d+hr e d=lv (2*e) d ∧
    hv e d+lr e d+1=hv (2*e) d ∧
    mv e d+mr e d=mv (2*e) d+R d := by
  have ⟨a,b,c,p⟩ := powers d
  rcases he with h|h <;> subst e <;>
    constructor
  · simp [lv,hr,Nat.mul_add]
    omega
  · constructor
    · simp [hv,lr]
      omega
    · simp [mv,mr]
      omega
  · simp [lv,hr,Nat.mul_add]
    omega
  · constructor
    · simp [hv,lr]
      omega
    · simp [mv,mr]
      omega

theorem literal_step (e d : Nat) (he : e=1 ∨ e=2) (hd : 0<d) :
    step (Y e d)=Y (2*e) d := by
  have ha : ok e := by unfold ok; omega
  have hb : ok (2*e) := by unfold ok; omega
  have ⟨l,h,m⟩ := block_sums e d he
  unfold step
  rw [yrev e d ha hd,yval e d ha,yval (2*e) d hb]
  calc
    _ = (lv e d+hr e d)+R d*(mv e d+mr e d)+R d*R d*(hv e d+lr e d) := by
      simp only [Nat.mul_add]
      ac_rfl
    _ = lv (2*e) d+R d*mv (2*e) d+R d*R d*((hv e d+lr e d)+1) := by
      rw [l,m]
      simp only [Nat.mul_add,Nat.mul_one]
      ac_rfl
    _ = _ := by
      rw [h]
      simp only [Nat.mul_add]
      ac_rfl

theorem safe (e d : Nat) (he : ok e) (hd : 0<d) : ¬Palindrome (Y e d) := by
  intro hp
  have hi : d<L d := by simp [L]; omega
  have h := (palindrome_value_iff (word e d) (L d) (bounded e d he)
    (Or.inr (leading e d he hd))).mp hp _ hi
  have hl : word e d d=2*e-1 := by
    have h1 : d<d+2 := by omega
    simp [word,low,cat,h1,blk]
    rcases he with a|a|a <;> rw [a] <;> decide
  have hr : word e d (L d-1-d)=2*e := by
    have h0 : L d-1-d=(d+2)+(d+2)+1 := by simp [L]; omega
    rw [h0]
    have h1 : ¬(d+2)+(d+2)+1<d+2 := by omega
    have h2 : (d+2)+(d+2)+1-(d+2)=d+2+1 := by omega
    have h3 : ¬d+2+1<d+2 := by omega
    have h4 : d+2+1-(d+2)=1 := by omega
    simp [word,high,cat,h1,h2,h3,h4,blk]
    rcases he with a|a|a <;> rw [a] <;> decide
  rw [hl,hr] at h
  unfold ok at he
  omega

theorem two_safe_steps (d : Nat) (hd : 0<d) :
    step (Y 1 d)=Y 2 d ∧ step (Y 2 d)=Y 4 d ∧
    ¬Palindrome (Y 1 d) ∧ ¬Palindrome (Y 2 d) ∧ ¬Palindrome (Y 4 d) := by
  exact ⟨literal_step 1 d (by omega) hd, literal_step 2 d (by omega) hd,
    safe 1 d (Or.inl rfl) hd,safe 2 d (Or.inr (Or.inl rfl)) hd,
    safe 4 d (Or.inr (Or.inr rfl)) hd⟩

#print axioms literal_step
#print axioms two_safe_steps

def pval (e d : Nat) : Nat := 10*(e*G d)+(2*e-1)
def qval (e d : Nat) : Nat := 10*((9-e)*G d)+(10-2*e)
def prv (e d : Nat) : Nat := (2*e-1)*P d+e*G d
def qrv (e d : Nat) : Nat := (10-2*e)*P d+(9-e)*G d
def hcap (e d : Nat) := pval e d+1
def bcap (e d : Nat) := qrv e d+1

def pword (e _d : Nat) : Nat → Nat := cat (blk (2*e-1)) 1 (constant e)
def qword (e _d : Nat) : Nat → Nat := cat (blk (10-2*e)) 1 (constant (9-e))
def mword (e d : Nat) : Nat → Nat :=
  cat zeroD (d+2) (cat (qword e d) (d+1) (cat (blk 99) 2 (pword e d)))
def ML (d : Nat) : Nat := (d+2)+((d+1)+(2+(d+1)))
def M (e d : Nat) := value (mword e d) (ML d)

theorem pq_blocks (e d : Nat) (he : ok e) :
    value (pword e d) (d+1)=pval e d ∧
    value (qword e d) (d+1)=qval e d ∧
    value (reflected (pword e d) (d+1)) (d+1)=prv e d ∧
    value (reflected (qword e d) (d+1)) (d+1)=qrv e d := by
  have h : d+1=1+d := by omega
  have a : value (blk (2*e-1)) 1=2*e-1 := by
    rcases he with h|h|h <;> rw [h] <;> decide
  have ar : value (reflected (blk (2*e-1)) 1) 1=2*e-1 := by
    rcases he with h|h|h <;> rw [h] <;> decide
  have b : value (blk (10-2*e)) 1=10-2*e := by
    rcases he with h|h|h <;> rw [h] <;> decide
  have br : value (reflected (blk (10-2*e)) 1) 1=10-2*e := by
    rcases he with h|h|h <;> rw [h] <;> decide
  rw [h]
  refine ⟨?_,?_,?_,?_⟩
  · simp only [pword,pval,valCat,constant_value,G,a,Nat.pow_one]
    ac_rfl
  · simp only [qword,qval,valCat,constant_value,G,b,Nat.pow_one]
    ac_rfl
  · simp only [pword,prv,revValCat,c_rev,P,G,ar]
    ac_rfl
  · simp only [qword,qrv,revValCat,c_rev,P,G,br]
    ac_rfl

theorem m_bound (e d : Nat) (he : ok e) :
    ∀ i,i<ML d → mword e d i≤9 := by
  have hc : e≤9 := by unfold ok at he; omega
  have h : d+1=1+d := by omega
  unfold mword ML
  apply catBound (by simp [zeroD])
  apply catBound
  · unfold qword
    rw [h]
    exact catBound (blkBound _ _) (by simp [constant])
  · apply catBound (blkBound _ _)
    unfold pword
    rw [h]
    exact catBound (blkBound _ _) (by simp [constant,hc])

theorem m_lead (e d : Nat) (he : ok e) (hd : 0<d) :
    0<mword e d (ML d-1) := by
  have hp : 0<e := by unfold ok at he; omega
  have h : d+1=1+d := by omega
  unfold mword ML
  apply catLead (by omega)
  apply catLead (by omega)
  apply catLead (by omega)
  unfold pword
  rw [h]
  exact catLead hd (by simp [constant,hp])

theorem mval (e d : Nat) (he : ok e) :
    M e d=R d*(qval e d+S d*(99+100*pval e d)) := by
  have h : value (blk 99) 2=99 := by decide
  have ⟨a,b,_,_⟩:=pq_blocks e d he
  simp [M,mword,ML,valCat,zeroVal,h,a,b,R,S]

theorem mrev (e d : Nat) (he : ok e) (hd : 0<d) :
    reverse10 (M e d)=prv e d+S d*(99+100*qrv e d) := by
  have h : value (reflected (blk 99) 2) 2=99 := by decide
  have ⟨_,_,a,b⟩:=pq_blocks e d he
  unfold M
  rw [reverse10_value _ _ (m_bound e d he) (Or.inr (m_lead e d he hd))]
  simp only [mword,ML,revValCat,zeroRev,Nat.mul_zero,Nat.add_zero,h,a,b,S,Nat.pow_add,Nat.mul_add,Nat.pow_one,show (10:Nat)^2=100 by decide]
  ac_rfl

theorem caps (e d : Nat) (he : ok e) :
    pval e d+qval e d+1=S d ∧ prv e d+qrv e d+1=S d ∧
    hv e d=10*hcap e d ∧ mv e d+hcap e d+1=10*bcap e d ∧
    lv e d+bcap e d=R d := by
  have ⟨a,b,c,p⟩:=powers d
  rcases he with h|h|h <;> subst e <;>
    simp [pval,qval,prv,qrv,hv,hcap,mv,bcap,lv] <;> omega

theorem m_step (e d : Nat) (he : ok e) (hd : 0<d) :
    step (M e d)=Y e d := by
  have ⟨cp,cr,hv_eq,mv_eq,lv_eq⟩:=caps e d he
  have ⟨rs,rt,_,_⟩:=powers d
  have hQ : 100*S d=10*R d := by omega
  have h1 : qval e d+S d*(99+100*pval e d)+hcap e d =
      10*R d*hcap e d := by
    unfold hcap
    calc
      _ = S d+S d*(99+100*pval e d) := by omega
      _ = (100*S d)*(pval e d+1) := by
        simp only [Nat.mul_add,Nat.mul_one]
        have hh : S d*(100*pval e d)=(100*S d)*pval e d := by ac_rfl
        rw [hh]
        omega
      _ = _ := by rw [hQ]
  have h2 : prv e d+S d*(99+100*qrv e d)+bcap e d =
      10*R d*bcap e d := by
    unfold bcap
    calc
      _ = S d+S d*(99+100*qrv e d) := by omega
      _ = (100*S d)*(qrv e d+1) := by
        simp only [Nat.mul_add,Nat.mul_one]
        have hh : S d*(100*qrv e d)=(100*S d)*qrv e d := by ac_rfl
        rw [hh]
        omega
      _ = _ := by rw [hQ]
  have h3 : step (M e d)+(hcap e d*R d+bcap e d)=
      10*R d*(hcap e d*R d+bcap e d) := by
    unfold step
    rw [mrev e d he hd,mval e d he]
    calc
      _ = R d*(qval e d+S d*(99+100*pval e d)+hcap e d)+
          (prv e d+S d*(99+100*qrv e d)+bcap e d) := by simp only [Nat.mul_add]; ac_rfl
      _ = _ := by rw [h1,h2]; simp only [Nat.mul_add]; ac_rfl
  have h4 : Y e d+(hcap e d*R d+bcap e d)=
      10*R d*(hcap e d*R d+bcap e d) := by
    rw [yval e d he]
    calc
      _ = R d*R d*hv e d+R d*(mv e d+hcap e d)+(lv e d+bcap e d) := by simp only [Nat.mul_add]; ac_rfl
      _ = R d*R d*hv e d+R d*(mv e d+hcap e d+1)  := by rw [lv_eq]; simp only [Nat.mul_add,Nat.mul_one]; ac_rfl
      _ = _ := by rw [hv_eq,mv_eq]; simp only [Nat.mul_add]; ac_rfl
  omega

theorem m_safe (e d : Nat) (he : ok e) (hd : 0<d) : ¬Palindrome (M e d) := by
  intro hp
  have hi : 0<ML d := by simp [ML]; omega
  have h := (palindrome_value_iff (mword e d) (ML d) (m_bound e d he)
    (Or.inr (m_lead e d he hd))).mp hp 0 hi
  have h0 : mword e d 0=0 := by simp [mword,cat,zeroD]
  rw [h0] at h
  have hp' := m_lead e d he hd
  simp only [Nat.sub_zero] at h
  omega

theorem repick (e d : Nat) (he : e=1 ∨ e=2) (hd : 0<d) :
    step (step (M e d))=step (M (2*e) d) ∧
    ¬Palindrome (M e d) ∧ ¬Palindrome (step (M e d)) ∧
    ¬Palindrome (M (2*e) d) ∧ ¬Palindrome (step (M (2*e) d)) := by
  have ha : ok e := by unfold ok; omega
  have hb : ok (2*e) := by unfold ok; omega
  rw [m_step e d ha hd,m_step (2*e) d hb hd]
  exact ⟨literal_step e d he hd,m_safe e d ha hd,safe e d ha hd,
    m_safe (2*e) d hb hd,safe (2*e) d hb hd⟩

#print axioms m_step
#print axioms repick

end Fusion196.ComplementFactorRepick
