import TemporalPortCharge
namespace Fusion196.GeneralScalarPortCharge
open Agent107.FoldedTransducer Fusion196.TemporalPortCharge
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

def row (k:Fin 10) : List Nat :=
  ([[0,0,0,0,0,0],[2,4,8,16,14,10],[4,8,16,14,10,2],
    [6,12,6,12,6,12],[8,16,14,10,2,4],[10,2,4,8,16,14],
    [12,6,12,6,12,6],[14,10,2,4,8,16],[16,14,10,2,4,8],
    [18,18,18,18,18,18]]:List (List Nat)).getD k.val []
def scalar (k:Fin 10)(i:Nat):Nat:=(row k).getD (i%6) 0
def bit (k:Fin 10)(i:Nat):Nat:=if scalar k i<10 then 0 else 1
def digit (k:Fin 10)(i:Nat):Nat:=(scalar k i+bit k i)%10
def port (k:Fin 10)(g:Nat→Nat)(i:Nat):State:=
  ⟨g i,bit k i,bit k i,if g i=0 then -1 else Int.ofNat (digit k i),true⟩
def count (g:Nat→Nat):Nat→Int
  |0=>0
  |n+1=>count g n+(g n:Int)
def flags (a b c d e f:Nat)(i:Nat):Nat:=([a,b,c,d,e,f]:List Nat).getD i 0

theorem six_charge : ∀ (k:Fin 10)(a b c d e f:Fin 2),
 packed left (port k (flags a.val b.val c.val d.val e.val f.val)) 6 %9 =
 (5*(digit k 0:Int)*count (flags a.val b.val c.val d.val e.val f.val) 6)%9 := by decide

theorem packed_add (f:State→Int)(s:Nat→State)(a b:Nat):
  packed f s (a+b)=scale (packed f s a) b+packed f (fun i=>s (a+i)) b:=by
  induction b with
  |zero=>simp [packed,scale]
  |succ b ih=>
    rw [show a+b.succ=(a+b)+1 by omega]
    change 2*packed f s (a+b)+f (s (a+b)) =
      2*scale (packed f s a) b+(2*packed f (fun i=>s (a+i)) b+f (s (a+b)))
    rw [ih]
    omega

theorem count_add (g:Nat→Nat)(a b:Nat): count g (a+b)=count g a+count (fun i=>g (a+i)) b:=by
  induction b with
  |zero=>simp [count]
  |succ b ih=>simp [Nat.add_succ,count,ih,Int.add_assoc]

theorem count_congr (g h:Nat→Nat)(n:Nat)(hh:∀i,i<n→g i=h i):count g n=count h n:=by
  induction n with
  |zero=>rfl
  |succ n ih=>simp [count,ih (fun i hi=>hh i (by omega)),hh n (by omega)]

theorem scalar_shift (k:Fin 10)(m i:Nat):scalar k (6*m+i)=scalar k i:=by
  unfold scalar
  congr 1
  omega

theorem port_shift (k:Fin 10)(g:Nat→Nat)(m i:Nat):port k g (6*m+i)=port k (fun j=>g (6*m+j)) i:=by
  simp [port,bit,digit,scalar_shift]

theorem block_any (k:Fin 10)(g:Nat→Nat)(hg:∀i,i<6→g i≤1):
  packed left (port k g) 6%9=(5*(digit k 0:Int)*count g 6)%9:=by
  let h:=flags (g 0) (g 1) (g 2) (g 3) (g 4) (g 5)
  have hh:∀i,i<6→g i=h i:=by
    intro i hi
    have H:i=0∨i=1∨i=2∨i=3∨i=4∨i=5:=by omega
    rcases H with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  have hs:∀i,i<6→port k g i=port k h i:=by intro i hi;simp [port,hh i hi]
  rw [packed_congr left _ _ 6 hs,count_congr g h 6 hh]
  exact six_charge k ⟨g 0,by have:=hg 0 (by omega);omega⟩ ⟨g 1,by have:=hg 1 (by omega);omega⟩
    ⟨g 2,by have:=hg 2 (by omega);omega⟩ ⟨g 3,by have:=hg 3 (by omega);omega⟩
    ⟨g 4,by have:=hg 4 (by omega);omega⟩ ⟨g 5,by have:=hg 5 (by omega);omega⟩

theorem full_charge (k:Fin 10)(g:Nat→Nat)(m:Nat)(hg:∀i,g i≤1):
    packed left (port k g) (6*m)%9=(5*(digit k 0:Int)*count g (6*m))%9:=by
  induction m with
  |zero=>simp [packed,count]
  |succ m ih=>
    rw [Nat.mul_succ,packed_add,count_add]
    have hp:∀i,i<6→port k g (6*m+i)=port k (fun j=>g (6*m+j)) i:=fun i _=>port_shift k g m i
    rw [packed_congr left _ _ 6 hp]
    have hB:=block_any k (fun j=>g (6*m+j)) (fun i _=>hg _)
    have hS:=scale6_mod9 (packed left (port k g) (6*m))
    rw [Int.mul_add]
    rw [Int.add_emod,Int.add_emod (5*(digit k 0:Int)*count g (6*m))]
    rw [hS,ih,hB]

/-- Every actual stationary exterior into a nonextreme (or extreme)
matched scalar over a multiple of six clocks has a global charge gate.
The congruence is on the true total G count, independent of cap width. -/
theorem scalar_growth_gate (k:Fin 10)(g:Nat→Nat)(m K:Nat)
    (p:Nat→Nat→State)(q:Nat→Nat→Nat)
    (hg:∀t,g t≤1)
    (hInit:∀t,t<6*m→p t 0=initial (g t))
    (hW:∀t,t<6*m→∀i,i<K→Transition (p t i) (q t i) (p t (i+1)))
    (hE:∀t,t<6*m→∀i,i<K→emit (p t i) (q t i) (p t (i+1)).high=q (t+1) i)
    (hD:∀t,t<6*m→∀i,i<K→(p t i).overflow≠0→0≤(p t i).delay)
    (hR:∀i,i<K→q (6*m) i=q 0 i)
    (hEnd:∀t,t<6*m→p t K=port k g t):
    (5*(digit k 0:Int)*count g (6*m))%9=0:=by
  have h:=repeated_prefix_mod9 p q g m K hInit (fun t _=>hg t) hW hE hD hR K (by omega)
  rw [packed_congr left _ _ _ hEnd,full_charge k g m hg] at h
  exact h

#print axioms six_charge
#print axioms full_charge
#print axioms scalar_growth_gate
end Fusion196.GeneralScalarPortCharge
