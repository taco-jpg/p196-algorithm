import SmallSignedBlock

/-! A finite exact certificate target for a 24-clock quadratic P53-like
coalescent renewal. All hypotheses concern finitely many small signed
coefficients, true leading precisions, and one coefficient seam. No
existence of a Witness is asserted. -/
namespace Fusion196.QuadraticCoalescent
open Lychrel196 DecimalQuantitativeMass X07GuardBridge PaperX07Rigidity Fusion196.CompressedRankBridge Fusion196.SmallSignedBlock
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option warningAsError true

def h (t : Nat) : Nat := 54+t/4

def upd (c : Nat→Nat→Int) (b : Nat→Nat→Nat) (t i : Nat) : Int :=
  c t i+response (h t) (c t) (b t) (2-i)

structure Witness where
  c : Nat→Nat→Int
  b : Nat→Nat→Nat
  valid : ∀ t,t≤24→Valid (h t) (c t) (b t) 2
  low : ∀ t,t≤24→b t 0=0
  nonpalCap : ∀ t,t≤24→¬ ((10^(h t):Nat):Int) ∣
    c t 0-shortRev (h t) (c t) (b t) 2
  advance : ∀ t,t<24→∀ i,i≤2→c (t+1) i=upd c b t i
  seam : ∀ i,i≤2→upd c b 24 i=(1000:Int)^i*upd c b 0 i

def N (w : Witness) (r t : Nat) : Nat :=
  num (pack r (h t) (w.c t) (w.b t) 2)

theorem hbound (t : Nat) (ht:t≤24) : h t≤60 := by unfold h;omega
theorem hpos (t : Nat) : 0<h t := by unfold h;omega

theorem actual_full (w : Witness) (r t : Nat) (hr:60≤r) (ht:t≤24) :
    Full (pack r (h t) (w.c t) (w.b t) 2) :=
  (pack_good _ _ _ _ _ (Nat.le_trans (hbound t ht) hr) (hpos t) (w.valid t ht)).2

theorem actual_width (w : Witness) (r t : Nat) (hr:60≤r) (ht:t≤24) :
    decimalLength (N w r t)=r*2+h t := by
  have hf:=actual_full w r t hr ht
  rw [Full,pack_width] at hf
  change 0<r*2+h t ∧ 10^(r*2+h t-1)≤N w r t ∧ N w r t<10^(r*2+h t) at hf
  have hp:0<10^(r*2+h t-1):=Nat.pow_pos (by decide)
  have hn:0<N w r t:=by omega
  have hl:=decimalLength_bounds (N w r t) hn
  by_cases he : decimalLength (N w r t)=r*2+h t
  · exact he
  · rcases Nat.lt_or_gt_of_ne he with hh|hh
    · have le:10^(decimalLength (N w r t))≤10^(r*2+h t-1):=
        Nat.pow_le_pow_right (by decide : 0<10) (by omega)
      omega
    · have le:10^(r*2+h t)≤10^(decimalLength (N w r t)-1):=
        Nat.pow_le_pow_right (by decide : 0<10) (by omega)
      omega

theorem numeric (w : Witness) (r t : Nat) (hr:60≤r) (ht:t≤24) :
    (N w r t:Int)=V (10^r) (w.c t) 2 := by
  have he:=pack_num r (h t) (w.c t) (w.b t) 2
    (Nat.le_trans (hbound t ht) hr) (hpos t) (w.valid t ht)
  rw [w.low t ht] at he
  simpa [N] using he

theorem reversed (w : Witness) (r t : Nat) (hr:60≤r) (ht:t≤24) :
    (reverse10 (N w r t):Int)=VR (10^r) (response (h t) (w.c t) (w.b t)) 2 := by
  have hh:=Nat.le_trans (hbound t ht) hr
  have hg:=pack_good r (h t) (w.c t) (w.b t) 2 hh (hpos t) (w.valid t ht)
  have he:=pack_rev r (h t) (w.c t) (w.b t) 2 hh (hpos t) (w.valid t ht)
  rw [w.low t ht] at he
  simpa [N,actual_reverse _ hg.1 hg.2] using he

theorem nonpal (w : Witness) (r t : Nat) (hr:60≤r) (ht:t≤24) :
    ¬Palindrome (N w r t) := by
  intro hp
  unfold Palindrome at hp
  have hn:=numeric w r t hr ht
  have hv:=reversed w r t hr ht
  rw [hp,hn] at hv
  let c:=w.c t
  let b:=w.b t
  let u:=response (h t) c b
  let T:Int:=(10^r:Nat)
  let Z:Int:=(10^(h t):Nat)
  let S:Int:=(10^(r-h t):Nat)
  have hT:T=Z*S:=by
    unfold T Z S
    rw [←Int.natCast_mul,←Nat.pow_add,show h t+(r-h t)=r by have hh:=hbound t ht;omega]
  change V (10^r) c 2=VR (10^r) u 2 at hv
  simp only [V,VR,tail] at hv
  change c 0+T*(c 1+T*c 2)=u 0*T^2+(u 1*T^1+u 2) at hv
  have hu : u 2=shortRev (h t) c b 2+Z*((b 3:Int)-(b 2:Int)):=rfl
  have hp1:T^1=T:=by rw [Int.pow_succ,Int.pow_zero,Int.one_mul]
  have hp2:T^2=T*T:=by rw [Int.pow_succ,hp1]
  rw [hu,hp1,hp2] at hv
  apply w.nonpalCap t ht
  change Z ∣ c 0-shortRev (h t) c b 2
  refine ⟨S*(T*(u 0-c 2)+(u 1-c 1))+(b 3:Int)-(b 2:Int),?_⟩
  calc
    _ = T*(T*(u 0-c 2)+(u 1-c 1))+Z*((b 3:Int)-(b 2:Int)) := by
      rw [show u 0*(T*T)=T*(T*u 0) by ac_rfl,show u 1*T=T*u 1 by ac_rfl] at hv
      simp only [Int.mul_add,Int.mul_sub] at hv ⊢
      omega
    _ = _ := by
      rw [hT]
      simp only [Int.sub_eq_add_neg,Int.mul_add,Int.mul_neg,Int.neg_mul]
      ac_rfl

theorem step_eval (w : Witness) (r t : Nat) (hr:60≤r) (ht:t≤24) :
    (step (N w r t):Int)=V (10^r) (upd w.c w.b t) 2 :=
  actual_step r (h t) (w.c t) (w.b t) 2
    (Nat.le_trans (hbound t ht) hr) (hpos t) (w.valid t ht) (w.low t ht)

theorem clock (w : Witness) (r t : Nat) (hr:60≤r) (ht:t<24) :
    step (N w r t)=N w r (t+1) := by
  have hn:=numeric w r (t+1) hr (by omega)
  have hs:=step_eval w r t hr (by omega)
  have he:V (10^r) (w.c (t+1)) 2=V (10^r) (upd w.c w.b t) 2:=
    V_congr _ _ _ _ (w.advance t ht)
  rw [he] at hn
  omega

theorem scale_eval (r : Nat) (a f : Nat→Int)
    (ha : ∀ i,i≤2→ a i=(1000:Int)^i*f i) :
    V (10^r) a 2=V (10^(r+3)) f 2 := by
  have h0:=ha 0 (by decide)
  have h1:=ha 1 (by decide)
  have h2:=ha 2 (by decide)
  simp at h0 h1
  have hT:((10^(r+3):Nat):Int)=((10^r:Nat):Int)*(1000:Int):=by
    rw [Nat.pow_add,Int.natCast_mul];rfl
  change a 0+((10^r:Nat):Int)*(a 1+((10^r:Nat):Int)*a 2)=
    f 0+((10^(r+3):Nat):Int)*(f 1+((10^(r+3):Nat):Int)*f 2)
  rw [h0,h1,h2,hT]
  simp only [Int.mul_add,show (1000:Int)^2=1000*1000 by decide]
  ac_rfl

theorem common_future (w : Witness) (r : Nat) (hr:60≤r) :
    step (N w r 24)=step (N w (r+3) 0) := by
  have h1:=step_eval w r 24 hr (by decide)
  have h2:=step_eval w (r+3) 0 (by omega) (by decide)
  have hs:=scale_eval r (upd w.c w.b 24) (upd w.c w.b 0) w.seam
  omega

theorem chain (w : Witness) (root r t : Nat) (hr:60≤r) (ht:t≤24)
    (H:SafeComponent.Connected step Palindrome root (N w r 0)) :
    SafeComponent.Connected step Palindrome root (N w r t) := by
  induction t with
  | zero => exact H
  | succ t ih =>
    rw [←clock w r t hr (by omega)]
    exact SafeComponent.Connected.forward (ih (by omega)) (nonpal w r t hr (by omega))

theorem rank_transfer (w : Witness) (root r : Nat) (hr:60≤r)
    (H:SafeComponent.Connected step Palindrome root (N w r 0)) :
    SafeComponent.Connected step Palindrome root (N w (r+3) 0) := by
  have H1:=chain w root r 24 hr (by decide) H
  have H2:=SafeComponent.Connected.forward H1 (nonpal w r 24 hr (by decide))
  rw [common_future w r hr] at H2
  exact SafeComponent.Connected.backward H2 (nonpal w (r+3) 0 (by omega) (by decide))

theorem all_ranks (w : Witness) (j : Nat) :
    SafeComponent.Connected step Palindrome (N w 60 0) (N w (60+3*j) 0) := by
  induction j with
  | zero => exact SafeComponent.Connected.refl
  | succ j ih =>
    have he:60+3*(j+1)=60+3*j+3:=by omega
    rw [he]
    exact rank_transfer w _ _ (by omega) ih

theorem finite_witness_lychrel (w : Witness) : IsLychrel (N w 60 0) := by
  apply SafeComponent.original_lychrel_of_unbounded_component
  intro B
  let j:=B+1
  let r:=60+3*j
  have hr:60≤r:=by unfold r;omega
  have hf:=actual_full w r 0 hr (by decide)
  rw [Full,pack_width] at hf
  change 0<r*2+h 0 ∧ 10^(r*2+h 0-1)≤N w r 0 ∧ N w r 0<10^(r*2+h 0) at hf
  have hp : ∀ a:Nat,a<10^a := by
    intro a;induction a with
    | zero => decide
    | succ a ih => rw [Nat.pow_succ];omega
  have hbr:B<r*2+h 0-1:=by unfold r j h;omega
  exact ⟨N w r 0,all_ranks w j,by have :=hp (r*2+h 0-1);omega⟩

#print axioms actual_width
#print axioms nonpal
#print axioms clock
#print axioms common_future
#print axioms rank_transfer
#print axioms finite_witness_lychrel

/-! Concrete outer P53 cap table, adapted from the exact finite
p53-signed-sparse-train checkpoint. The finite checks below are independent
of the unknown middle scalar. -/
def A : Nat→Int
  | 0 => 104668307730317718668595056960657231780296675580414300
  | 1 => 161340385142405806254445627568228450683164332374547300
  | 2 => 311681859394801701508902155145367900375228664760094600
  | 3 => 524363609889592404018793409291825899661358329410289300
  | 4 => 1047637120779094817036597709673641800313805668731478500
  | 5 => 1623008417570152987292684805410049803561763257045174500
  | 6 => 3136027735041296084575360699820209607112625514199249000
  | 7 => 5282045559093592060150621400740408323135161919498399000
  | 8 => 10554180228187074120302242701590805746369322948887887000
  | 9 => 16105971520066824332324769706608764210061562337676657000
  | 10 => 31122843930134649664649539413117527420124213675353325000
  | 11 => 52334698860159409329297978925334065840148338339706650000
  | 12 => 104668307730317718668595056960657231780296675580414300000
  | 13 => 161340385142405806254445627568228450683164332374547300000
  | 14 => 311681859394801701508902155145367900375228664760094600000
  | 15 => 524363609889592404018793409291825899661358329410289300000
  | 16 => 1047637120779094817036597709673641800313805668731478500000
  | 17 => 1623008417570152987292684805410049803561763257045174500000
  | 18 => 3136027735041296084575360699820209607112625514199249000000
  | 19 => 5282045559093592060150621400740408323135161919498399000000
  | 20 => 10554180228187074120302242701590805746369322948887887000000
  | 21 => 16105971520066824332324769706608764210061562337676657000000
  | 22 => 31122843930134649664649539413117527420124213675353325000000
  | 23 => 52334698860159409329297978925334065840148338339706650000000
  | 24 => 104668307730317718668595056960657231780296675580414300000000
  | _ => 0

def E : Nat→Int
  | 0 => 331497656768209812175706075058585780880214770276650
  | 1 => -7254416766539703055068224274345547401406747525856949
  | 2 => -3508943533078317000245358547801094792902505942813788
  | 3 => 2981123933744256009518183003408710314205988015372325
  | 4 => -4036861142402576991953624092193479281498023078264250
  | 5 => 54704517522680553089510144985762827903411747139103151
  | 6 => -580074953647793821089709929374244204077495712893588
  | 7 => 8849839201614323247930580031261510602843909664312725
  | 8 => 7788788393229636485971050072522021205797819219715550
  | 9 => -23332326684373998763219439203257676647123998572138949
  | 10 => 52335346642142002483561221593484646695742003945811212
  | 11 => -5329295726615895043867646912920706609614892119366675
  | 12 => 331497656768209812175706075058585780880214770276650
  | 13 => -7254416766539703055068224274345547401406747525856949
  | 14 => -3508943533078317000245358547801094792902505942813788
  | 15 => 2981123933744256009518183003408710314205988015372325
  | 16 => -4036861142402576991953624092193479281498023078264250
  | 17 => 54704517522680553089510144985762827903411747139103151
  | 18 => -580074953647793821089709929374244204077495712893588
  | 19 => 8849839201614323247930580031261510602843909664312725
  | 20 => 7788788393229636485971050072522021205797819219715550
  | 21 => -23332326684373998763219439203257676647123998572138949
  | 22 => 52335346642142002483561221593484646695742003945811212
  | 23 => -5329295726615895043867646912920706609614892119366675
  | 24 => 331497656768209812175706075058585780880214770276650
  | _ => 0

def coeff (W : Nat→Nat) (t i : Nat) : Int :=
  if i=0 then E t else if i=1 then
    if E t<0 then (W t:Int) else -(W t:Int)
  else A t

def bor (t i : Nat) : Nat :=
  if i=1 then (if E t<0 then 1 else 0)
  else if i=2 then (if E t<0 then 0 else 1)
  else 0

def dummy (_ : Nat) : Nat := 1

def capBounds (t : Nat) : Prop :=
  (-(10^(h t):Nat)≤signed (coeff dummy t) (bor t) 0 ∧
    signed (coeff dummy t) (bor t) 0<(10^(h t):Nat) ∧
    (bor t 1=0 ↔ 0≤signed (coeff dummy t) (bor t) 0)) ∧
  (-(10^(h t):Nat)≤signed (coeff dummy t) (bor t) 2 ∧
    signed (coeff dummy t) (bor t) 2<(10^(h t):Nat) ∧
    (bor t 3=0 ↔ 0≤signed (coeff dummy t) (bor t) 2)) ∧
  (10^(h t-1):Nat)≤signed (coeff dummy t) (bor t) 2

theorem fixedBounds (t : Nat) (ht:t≤24) : capBounds t := by
  unfold capBounds
  have he : t=0 ∨ t=1 ∨ t=2 ∨ t=3 ∨ t=4 ∨ t=5 ∨ t=6 ∨ t=7 ∨ t=8 ∨ t=9 ∨ t=10 ∨ t=11 ∨ t=12 ∨ t=13 ∨ t=14 ∨ t=15 ∨ t=16 ∨ t=17 ∨ t=18 ∨ t=19 ∨ t=20 ∨ t=21 ∨ t=22 ∨ t=23 ∨ t=24 := by omega
  rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem fixedSafe (t : Nat) (ht:t≤24) :
    ¬ ((10^(h t):Nat):Int) ∣ coeff dummy t 0-shortRev (h t) (coeff dummy t) (bor t) 2 := by
  have he : t=0 ∨ t=1 ∨ t=2 ∨ t=3 ∨ t=4 ∨ t=5 ∨ t=6 ∨ t=7 ∨ t=8 ∨ t=9 ∨ t=10 ∨ t=11 ∨ t=12 ∨ t=13 ∨ t=14 ∨ t=15 ∨ t=16 ∨ t=17 ∨ t=18 ∨ t=19 ∨ t=20 ∨ t=21 ∨ t=22 ∨ t=23 ∨ t=24 := by omega
  rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem fixedAdvance (t : Nat) (ht:t<24) :
    coeff dummy (t+1) 0=upd (coeff dummy) bor t 0 ∧
    coeff dummy (t+1) 2=upd (coeff dummy) bor t 2 := by
  have he : t=0 ∨ t=1 ∨ t=2 ∨ t=3 ∨ t=4 ∨ t=5 ∨ t=6 ∨ t=7 ∨ t=8 ∨ t=9 ∨ t=10 ∨ t=11 ∨ t=12 ∨ t=13 ∨ t=14 ∨ t=15 ∨ t=16 ∨ t=17 ∨ t=18 ∨ t=19 ∨ t=20 ∨ t=21 ∨ t=22 ∨ t=23 := by omega
  rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem fixedSeam :
    upd (coeff dummy) bor 24 0=(1000:Int)^0*upd (coeff dummy) bor 0 0 ∧
    upd (coeff dummy) bor 24 2=(1000:Int)^2*upd (coeff dummy) bor 0 2 := by decide

/-- A finite 25-entry middle scalar certificate; all other data are
concrete and verified. advance and seam are the signed scalar equations;
no arbitrary-rank property is assumed. -/
structure ScalarWitness where
  W : Nat→Nat
  bounds : ∀ t,t≤24→0<W t ∧ W t<10^(h t)
  advance : ∀ t,t<24→coeff W (t+1) 1=upd (coeff W) bor t 1
  seam : upd (coeff W) bor 24 1=(1000:Int)^1*upd (coeff W) bor 0 1

def toWitness (s : ScalarWitness) : Witness where
  c := coeff s.W
  b := bor
  valid := by
    intro t ht
    have hc:=fixedBounds t ht
    refine ⟨?_,?_,by simp [bor],hc.2.2⟩
    · intro i hi
      by_cases h1:i=1
      · simp [bor,h1];split <;> decide
      · by_cases h2:i=2
        · simp [bor,h1,h2];split <;> decide
        · simp [bor,h1,h2]
    · intro i hi
      have he : i=0 ∨ i=1 ∨ i=2:=by omega
      rcases he with rfl|rfl|rfl
      · exact hc.1
      · have hw:=s.bounds t ht
        by_cases he:E t<0
        · simp [signed,coeff,bor,he];omega
        · simp [signed,coeff,bor,he];omega
      · exact hc.2.1
  low := by intro t ht;simp [bor]
  nonpalCap := by intro t ht;exact fixedSafe t ht
  advance := by
    intro t ht i hi
    have hh : i=0 ∨ i=1 ∨ i=2:=by omega
    rcases hh with rfl|rfl|rfl
    · exact (fixedAdvance t ht).1
    · exact s.advance t ht
    · exact (fixedAdvance t ht).2
  seam := by
    intro i hi
    have hh : i=0 ∨ i=1 ∨ i=2:=by omega
    rcases hh with rfl|rfl|rfl
    · exact fixedSeam.1
    · exact s.seam
    · exact fixedSeam.2

theorem scalar_witness_lychrel (s : ScalarWitness) :
    IsLychrel (N (toWitness s) 60 0) :=
  finite_witness_lychrel (toWitness s)

#print axioms fixedBounds
#print axioms fixedSafe
#print axioms fixedAdvance
#print axioms fixedSeam
#print axioms scalar_witness_lychrel

end Fusion196.QuadraticCoalescent
