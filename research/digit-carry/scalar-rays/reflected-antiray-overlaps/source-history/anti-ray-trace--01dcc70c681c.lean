import StrictRayOverlap
namespace Fusion196.AntiRayTrace
open Fusion196.StrictRayOverlap
set_option autoImplicit false
set_option warningAsError true

def Anti (f : Ray) (n K : Nat) : Prop :=
  0<n ∧ (∀i,K≤i→f.a i+f.a (i+n)=9) ∧
    (∀i,K≤i→f.b i+f.b (i+n)=9)

theorem anti_q (f : Ray) (n K i : Nat) (h : Anti f n K) (hi : K≤i) :
    (f.a i+f.b i)+(f.a (i+n)+f.b (i+n))=18 := by
  have ha:=h.2.1 i hi
  have hb:=h.2.2 i hi
  omega

theorem anchor_in_halfperiod (f : Ray) (n K m : Nat) (h : Anti f n K)
    (hm : K≤m) (hne : ∃i,K≤i ∧ f.a i+f.b i≠9) :
    ∃i,m≤i ∧ i<m+n ∧ f.a i+f.b i≠9 := by
  apply Classical.byContradiction
  intro H
  have hband (d : Nat) (hd:d<n) : f.a (m+d)+f.b (m+d)=9 := by
    apply Classical.byContradiction
    intro hNo
    exact H ⟨m+d,by omega,by omega,hNo⟩
  have hall : ∀d,f.a (m+d)+f.b (m+d)=9 := by
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih =>
      by_cases hd:d<n
      · exact hband d hd
      · have h0:=ih (d-n) (by have :=h.1;omega)
        have h1:=anti_q f n K (m+(d-n)) h (by omega)
        have e:m+(d-n)+n=m+d:=by omega
        rw[e,h0] at h1
        omega
  obtain ⟨i,hi,hNo⟩:=hne
  have hprod:∀k,f.a (i+n*k)+f.b (i+n*k)≠9 := by
    intro k
    induction k with
    | zero=>simpa using hNo
    | succ k ih=>
      have h0:=anti_q f n K (i+n*k) h (by omega)
      rw[Nat.mul_succ]
      have e:i+(n*k+n)=i+n*k+n:=by omega
      rw[e]
      omega
  have hmul:m≤n*m:=by simpa using Nat.mul_le_mul_right m (by have :=h.1;omega : 1≤n)
  have h0:=hall (i+n*m-m)
  have e:m+(i+n*m-m)=i+n*m:=by omega
  rw[e] at h0
  exact hprod m h0

theorem unequal_prefix (f : Ray) (n K : Nat) (h : Anti f n K) (hne : f.a≠f.b) :
    ∃i,i<K+n ∧ f.a i≠f.b i := by
  apply Classical.byContradiction
  intro H
  have hp (i : Nat) (hi:i<K+n) : f.a i=f.b i := by
    apply Classical.byContradiction
    intro hNo
    exact H ⟨i,hi,hNo⟩
  have hAll : ∀i,f.a i=f.b i := by
    intro i
    induction i using Nat.strongRecOn with
    | ind i ih =>
      by_cases hi:i<K+n
      · exact hp i hi
      · have h0:=ih (i-n) (by have :=h.1;omega)
        have ha:=h.2.1 (i-n) (by omega)
        have hb:=h.2.2 (i-n) (by omega)
        have e:i-n+n=i:=by omega
        rw[e,h0] at ha
        rw[e] at hb
        omega
  exact hne (funext hAll)

structure AntiFit (f : Ray) (n L K : Nat) : Prop where
  tail : Anti f n K
  margin : K+n+1≤L/2
  align : ∀i,K≤i→i<L-K→f.a (L-1-i)=f.b i
  nontrivial : ∃i,K≤i ∧ f.a i+f.b i≠9
  unequal : f.a≠f.b

theorem fit_of_anti (f : Ray) (n L K : Nat) (h : AntiFit f n L K) :
    Fit f L K := by
  refine ⟨by have :=h.margin;omega,by have :=h.margin;omega,h.align,?_⟩
  obtain ⟨i,hi,hI,hNe⟩:=anchor_in_halfperiod f n K (L/2+1) h.tail
    (by have :=h.margin;omega) h.nontrivial
  exact ⟨i,hi,by have :=h.margin;omega,hNe⟩

theorem diff_of_anti (f : Ray) (n L K : Nat) (h : AntiFit f n L K) :
    ∃i,i<L-K ∧ f.a i≠f.b i := by
  obtain ⟨i,hi,he⟩:=unequal_prefix f n K h.tail h.unequal
  exact ⟨i,by have :=h.margin;omega,he⟩

theorem anti_trace_exists (f : Nat→Ray) (n L K : Nat→Nat)
    (hFit : ∀t,AntiFit (f t) (n t) (L t) (K t))
    (hL : ∀t,L (t+1)=L t+(f t).g)
    (ha : ∀t,(f (t+1)).a=shifted (f t).v (f t).g)
    (hb : ∀t,(f (t+1)).b=(f t).u) :
    Lychrel196.DecimalLychrelExistence :=
  trace_exists f L K (fun t=>fit_of_anti _ _ _ _ (hFit t)) hL ha hb
    (fun t=>diff_of_anti _ _ _ _ (hFit t))

#print axioms anchor_in_halfperiod
#print axioms anti_trace_exists
end Fusion196.AntiRayTrace
