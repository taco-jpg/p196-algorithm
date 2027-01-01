import P196.FoldedCarryTransducer.Definitions

namespace Fusion196.VirtualPalindromicHalf
open Agent107.FoldedTransducer
set_option autoImplicit false
set_option warningAsError true

def Pal (n : Nat) (q : Nat → Nat) : Prop :=
  ∀ i, i<n → q i=q (n-1-i)
def LD (q l : Nat→Nat) (i : Nat) : Nat := (q i+l i)%10
def HD (q h : Nat→Nat) (i : Nat) : Nat := (q i+h (i+1))%10
def FE (q l h : Nat→Nat) (i : Nat) : Nat := LD q l i + HD q h i

theorem mirror_from (n k : Nat) (q l h : Nat→Nat)
    (hk:k≤n) (hp : Pal n q)
    (hl : ∀ i, i<n → l (i+1)=(q i+l i)/10)
    (hh : ∀ i, i<n-k → h i=(q i+h (i+1))/10)
    (hb:h (n-k)=l k) (j : Nat) (hkj:k≤j) (hjn:j≤n) :
    h (n-j)=l j := by
  induction j with
  | zero =>
      have hk0:k=0:=by omega
      subst k
      exact hb
  | succ j ih =>
      by_cases he:j+1=k
      · simpa only [Nat.succ_eq_add_one,he] using hb
      · have hj:k≤j:=by omega
        have hjn':j<n:=by omega
        change h (n-(j+1))=l (j+1)
        rw [hh _ (by omega),hl _ hjn',
          show n-(j+1)+1=n-j by omega,ih hj (by omega)]
        have heq:n-(j+1)=n-1-j:=by omega
        rw [heq,←hp j hjn']

theorem mirror_mono (n : Nat) (q l h : Nat→Nat)
    (hp : Pal n q)
    (hl : ∀ i, i<n → l (i+1)=(q i+l i)/10)
    (hh : ∀ i, i<n → h i=(q i+h (i+1))/10)
    (hb:l 0≤h n) (j : Nat) (hj:j≤n) : l j≤h (n-j) := by
  induction j with
  | zero => exact hb
  | succ j ih =>
      have hjn:j<n:=by omega
      change l (j+1)≤h (n-(j+1))
      rw [hl _ hjn,hh _ (by omega),
        show n-(j+1)+1=n-j by omega,
        show n-(j+1)=n-1-j by omega,←hp j hjn]
      have hh' := ih (by omega)
      omega

theorem even_flat_pal (n : Nat) (q l h : Nat→Nat)
    (hp : Pal n q)
    (hl : ∀ i, i<n → l (i+1)=(q i+l i)/10)
    (hh : ∀ i, i<n → h i=(q i+h (i+1))/10)
    (hl0:l 0=0) (hh0:h 0=0) (he:h n=l n) : Pal n (FE q l h) := by
  have hm:=mirror_mono n q l h hp hl hh (by omega) n (by omega)
  have hlast:l n=0:=by simpa [hh0] using hm
  have hb:h (n-0)=l 0:=by simp [he,hlast,hl0]
  have H : ∀ j, j≤n → h (n-j)=l j :=
    fun j hj=>mirror_from n 0 q l h (by omega) hp hl (by simpa using hh) hb j (by omega) hj
  intro i hi
  have hi' : n-1-i<n:=by omega
  have h1 := H (n-1-i) (by omega)
  have h2 := H i (by omega)
  rw [show n-(n-1-i)=i+1 by omega] at h1
  rw [show n-i=(n-1-i)+1 by omega] at h2
  unfold FE LD HD
  rw [h1,h2, hp i hi]
  omega

def growVirtual (n : Nat) (q l h : Nat→Nat) (i : Nat) : Nat :=
  if i=n then HD q h (n-1)
  else if i=0 then LD q l 0+1
  else LD q l i+HD q h (i-1)

theorem even_grow_virtual_pal (n : Nat) (q l h : Nat→Nat)
    (hn:0<n) (hp : Pal n q)
    (hl : ∀ i, i<n → l (i+1)=(q i+l i)/10)
    (hh : ∀ i, i<n → h i=(q i+h (i+1))/10)
    (hl0:l 0=0) (he:h n=l n)
    (hq0:10≤q 0) (hqb:∀ i,i<n→q i≤18)
    (hlb:∀ i,i≤n→l i≤1) (hhb:h n≤1) :
    Pal (n+1) (growVirtual n q l h) := by
  have hlastq:q (n-1)=q 0:=by
    have hp0:=hp 0 hn
    simpa using hp0.symm
  have hl1:l 1=1:=by
    have H:=hl 0 hn
    simp only [Nat.zero_add,hl0,Nat.add_zero] at H
    have hb:=hqb 0 hn
    omega
  have hlast:l n=1:=by
    have H:=hl (n-1) (by omega)
    have hB:=hlb (n-1) (by omega)
    have hb:=hqb 0 hn
    rw [show n-1+1=n by omega,hlastq] at H
    omega
  have hb:h (n-1)=l 1:=by
    have H:=hh (n-1) (by omega)
    have hB:=hqb 0 hn
    rw [show n-1+1=n by omega,hlastq] at H
    omega
  have H : ∀ j, 1≤j → j≤n → h (n-j)=l j :=
    fun j h1 h2=>mirror_from n 1 q l h (by omega) hp hl
      (fun i hi=>hh i (by omega)) hb j h1 h2
  have endDigit:HD q h (n-1)=LD q l 0+1:=by
    unfold HD LD
    rw [show n-1+1=n by omega,hlastq,hl0,he,hlast]
    have hB:=hqb 0 hn
    omega
  intro i hi
  have hk:n+1-1-i=n-i:=by omega
  rw [hk]
  by_cases h0:i=0
  · subst i
    simp [growVirtual,show n≠0 by omega,endDigit]
  by_cases hen:i=n
  · subst i
    simp [growVirtual,show n≠0 by omega,endDigit]
  have hi1:0<i:=by omega
  have hilt:i<n:=by omega
  have hnilt:n-i<n:=by omega
  have hni0:0<n-i:=by omega
  have hA:=H (n-i) (by omega) (by omega)
  rw [show n-(n-i)=i by omega] at hA
  have hB:=H i (by omega) (by omega)
  unfold growVirtual
  simp only [if_neg hen,if_neg h0,if_neg (show n-i≠n by omega),
    if_neg (show n-i≠0 by omega)]
  unfold HD LD
  rw [show i-1+1=i by omega,show n-i-1+1=n-i by omega,hA,hB,
    hp (i-1) (by omega), hp (n-i-1) (by omega)]
  have hq1:n-1-(i-1)=n-i:=by omega
  have hq2:n-1-(n-i-1)=i:=by omega
  rw [hq1,hq2]
  omega

-- Odd source has virtual last doubled-center/2 coefficient u.
-- This arithmetic lemma extends its actual low carry equation by the
-- virtual coefficient, but never interprets the virtual cell as physical.
def nominalFlat (m : Nat) (u l : Nat→Nat) (i : Nat) : Nat :=
  LD u l i + LD u l (m-i)
theorem odd_low_virtual_flat (m : Nat) (u l h : Nat→Nat)
    (hm:0<m) (hp:Pal (m+1) u)
    (hl:∀i,i<m+1→l (i+1)=(u i+l i)/10)
    (hh:∀i,i<m→h i=(u i+h (i+1))/10)
    (hl0:l 0=0) (hlb:∀i,i≤m→l i≤1)
    (hu:u 0≤4) (he:h m=(2*u 0+l m)/10) :
    (∀ i,i<m→FE u l h i=nominalFlat m u l i) ∧
    (2*u 0+l m)%10=nominalFlat m u l m ∧ Pal (m+1) (nominalFlat m u l) := by
  have hl1:l 1=0:=by
    have H:=hl 0 (by omega)
    simp only [Nat.zero_add,hl0,Nat.add_zero] at H
    omega
  have hh0:h m=0:=by
    have H:=hlb m (by omega)
    omega
  have hb:h (m+1-1)=l 1:=by rw [show m+1-1=m by omega,hh0,hl1]
  have H:∀j,1≤j→j≤m+1→h (m+1-j)=l j :=
    fun j h1 h2=>mirror_from (m+1) 1 u l h (by omega) hp hl
      (fun i hi=>hh i (by omega)) hb j h1 h2
  refine ⟨?_,?_,?_⟩
  · intro i hi
    have heq:=H (m-i) (by omega) (by omega)
    rw [show m+1-(m-i)=i+1 by omega] at heq
    unfold FE nominalFlat LD HD
    rw [heq,hp i (by omega),show m+1-1-i=m-i by omega]
  · have hq:u m=u 0:=by
      have H0:=hp 0 (by omega)
      simpa using H0.symm
    have hh:=hlb m (by omega)
    unfold nominalFlat LD
    rw [Nat.sub_self,hq,hl0]
    omega
  · intro i hi
    unfold nominalFlat
    rw [show m+1-1-i=m-i by omega,show m-(m-i)=i by omega]
    omega

theorem odd_high_virtual_gauge (m : Nat) (u l h : Nat→Nat)
    (hm:2≤m) (hp:Pal (m+1) u)
    (hl:∀i,i<m+1→l (i+1)=(u i+l i)/10)
    (hh:∀i,i<m→h i=(u i+h (i+1))/10)
    (hl0:l 0=0) (hlb:∀i,i≤m→l i≤1)
    (hu:5≤u 0∧u 0≤8) (hsecond:u 1≠9) (hq: u 1≤18)
    (he:h m=(2*u 0+l m)/10) :
    (∀i,i+1<m→FE u l h i=nominalFlat m u l i) ∧
    FE u l h (m-1)=nominalFlat m u l (m-1)+1 ∧
    (2*u 0+l m)%10+10=nominalFlat m u l m ∧
    Pal (m+1) (nominalFlat m u l) := by
  have hl1:l 1=0:=by
    have H:=hl 0 (by omega)
    simp only [Nat.zero_add,hl0,Nat.add_zero] at H
    omega
  have hh1:h m=1:=by
    have H:=hlb m (by omega)
    omega
  have hlast:u (m-1)=u 1:=by
    have h1:=hp 1 (by omega)
    rw [show m+1-1-1=m-1 by omega] at h1
    exact h1.symm
  have hb:h (m+1-2)=l 2:=by
    have H1:=hh (m-1) (by omega)
    have H2:=hl 1 (by omega)
    rw [show m-1+1=m by omega,hlast,hh1] at H1
    rw [hl1] at H2
    have heq:(u 1+1)/10=u 1/10:=by omega
    rw [show m+1-2=m-1 by omega,H1,H2,heq]
    simp
  have H:∀j,2≤j→j≤m+1→h (m+1-j)=l j :=
    fun j h1 h2=>mirror_from (m+1) 2 u l h (by omega) hp hl
      (fun i hi=>hh i (by omega)) hb j h1 h2
  refine ⟨?_,?_,?_,?_⟩
  · intro i hi
    have heq:=H (m-i) (by omega) (by omega)
    rw [show m+1-(m-i)=i+1 by omega] at heq
    unfold FE nominalFlat LD HD
    rw [heq,hp i (by omega),show m+1-1-i=m-i by omega]
  · unfold FE nominalFlat LD HD
    rw [show m-1+1=m by omega,show m-(m-1)=1 by omega,hlast,hh1,hl1]
    omega
  · have hq0:u m=u 0:=by
      have H0:=hp 0 (by omega)
      simpa using H0.symm
    have hb:=hlb m (by omega)
    unfold nominalFlat LD
    rw [Nat.sub_self,hq0,hl0]
    omega
  · intro i hi
    unfold nominalFlat
    rw [show m+1-1-i=m-i by omega,show m-(m-i)=i by omega]
    omega

#print axioms mirror_from
#print axioms even_flat_pal
#print axioms even_grow_virtual_pal
#print axioms odd_low_virtual_flat
#print axioms odd_high_virtual_gauge
end Fusion196.VirtualPalindromicHalf
