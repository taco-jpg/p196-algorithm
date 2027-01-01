import Std
open Nat
namespace P29SeamCycle
set_option maxRecDepth 2000
set_option maxHeartbeats 2000000
abbrev Edge := Nat × Nat × Nat
def clock (t : Nat) : Nat := [0,0,0,0,1,1,1,0,0,0,1].getD (t%11) 0
def phase0 : List Nat := [0,1,2,3,4,5,6,7,8,9,10]
def phase1 : List Nat := [0,0,1,1,2,2,3,3,4,4,5,5,6,6,7,7,8,8,9,9,10,10]
def E0 : List Edge := [(0,1,1),(1,1,2),(2,2,3),(3,2,4),(4,29,5),(5,10,6),(6,29,7),(7,1,8),(8,1,9),(9,2,10),(10,29,0)]
def E1 : List Edge := [(0,1,2),(1,2,3),(2,1,5),(3,2,4),(4,1,6),(5,2,7),(6,0,8),(7,2,9),(8,5,11),(8,16,11),(9,29,10),(10,10,13),(11,25,12),(11,36,12),(12,5,15),(12,16,15),(13,29,14),(14,1,16),(15,3,17),(16,1,19),(17,2,18),(18,0,20),(19,2,21),(20,5,1),(20,16,1),(21,29,0)]
def R0 : List Nat := [188,187,186,185,184,183,182,181,180,179,176,173,170,167,165,55,132,123,115,178,177,175,174,172,171,169,168,166,179,55,56,140,133,127,124,119,116,52,55,71,64,57,144,141,137,134,128,179,126,125,121,120,118,117,54,53,51,38,153,55,74,72,68,65,61,58,179,145,143,142,139,138,136,135,130,129,32,45,39,159,154,55,96,85,75,179,73,70,69,67,66,63,62,60,59,31,30,29,28,27,26,25,24,23,179,33,46,40,160,155,55,97,86,76,34,47,41,161,156,55,98,87,77,179,22,21,20,19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,179,35,48,42,162,157,55,99,88,78,37,36,50,49,44,43,164,163,158,179,146,55,107,100,92,89,82,79,2,150,147,55,113,111,108,104,101,93,179,91,90,84,83,81,80,4,3,1,0,152,151,149,148,55,131,122,114,179,112,110,109,106,105,103,102,95,94]
def R1 : List Nat := [397,396,395,394,393,392,391,390,389,388,385,382,379,376,374,264,341,332,324,257,191,118,103,101,98,206,238,234,230,228,220,218,215,213,212,97,96,95,387,386,384,383,381,380,378,377,375,388,264,265,349,342,336,333,328,325,92,89,261,258,254,192,131,119,111,104,231,102,100,99,208,207,240,239,236,235,88,91,90,263,262,260,259,256,255,248,193,143,132,124,120,115,112,108,105,264,280,273,266,353,350,346,343,337,388,335,334,330,329,327,326,94,93,87,241,194,164,144,136,133,128,125,121,249,117,116,114,113,110,109,107,106,86,73,362,264,283,281,277,274,270,267,388,354,352,351,348,347,345,344,339,338,246,242,221,195,175,165,154,145,139,137,135,134,130,129,127,126,123,122,250,67,80,74,368,363,264,305,294,284,388,282,279,278,276,275,272,271,269,268,66,65,64,63,62,61,60,59,58,388,68,81,75,369,364,264,306,295,285,57,56,55,54,53,247,243,222,196,176,166,155,146,140,251,138,52,51,49,47,46,45,44,43,190,177,167,156,147,141,252,244,223,197,50,42,41,40,69,82,76,370,365,264,307,296,286,388,39,38,37,36,35,34,33,32,31,30,29,28,27,26,25,24,23,22,388,70,83,77,371,366,264,308,297,287,21,20,19,18,17,48,142,253,245,224,198,178,168,157,151,148,14,11,8,72,71,85,84,79,78,373,372,367,388,355,264,316,309,301,298,291,288,5,225,209,199,183,179,172,169,161,158,153,152,150,149,16,15,13,12,10,9,2,232,226,216,210,203,200,187,184,181,180,174,173,171,170,163,162,160,159,359,356,264,322,320,317,313,310,302,388,300,299,293,292,290,289,7,6,1,4,3,237,233,229,227,219,217,214,211,205,204,202,201,189,188,186,185,182,0,361,360,358,357,264,340,331,323,388,321,319,318,315,314,312,311,304,303]
def M0 : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,2,3,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,5,0,0,0,0,0,0,0,0,0,0,0,6,0,0,0,0,0,0,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,8,0,0,0,9,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,10,0,0,0,0,0,11,0,0,0,0,0,0,0,0,12,0,0,0,13,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,14,0,0,0,0,0,15,0,0,0,0,0,0,0,0,0,0,0,0,16,0,17,0,0,0,0,0,0,0,0,0,18,0,0,0,0,0,0,19,0,0,0,0,0,0,0,0,0,0,0,0,0,0,20,0,0,0,21,0,0,0,0,0,0,0,0,0]
def M1 : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,6,0,0,0,0,0,0,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,8,0,0,0,9,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,10,0,0,0,0,0,11,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,12,0,0,0,13,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,14,0,0,0,0,0,15,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,16,0,17,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,18,0,0,0,0,0,0,19,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,20,0,0,0,21,0,0,0,0,0,0,0,0,0]
def Lbit (g s : Nat) := if g=0 then s/2 else s/20
def Hbit (g s : Nat) := if g=0 then s%2 else s/10%2
def localStep (g s q b : Nat) : Option (Nat × Nat) :=
  let l := Lbit g s
  let h := Hbit g s
  let y := (q+b)%10
  let lp := (q+l)/10
  if (q+b)/10 = h then
    some ((q+l)%10 + (if g=0 then y else s%10),
      if g=0 then 2*lp+b else 20*lp+10*b+y)
  else none
def id (v q : Nat) := 19*v+q
def readN (xs : List Nat) (i : Nat) := xs.getD i 0
def cert (Ein Eout : List Edge) (pin pout R M : List Nat) : Bool :=
 Ein.all fun e =>
 (List.range 19).all fun q => (List.range 2).all fun b =>
 match localStep (clock (readN pin e.1)) e.2.1 q b with
 | none => true
 | some (q',s') =>
   let x := id e.1 q
   let y := id e.2.2 q'
   decide (readN R x ≤ readN R y) &&
   (if readN R x = readN R y then
     decide ((readN M x,s',readN M y) ∈ Eout) &&
     decide (readN pout (readN M x) = readN pin e.1)
    else true)
theorem base_ok : cert E0 E1 phase0 phase1 R0 M0 = true := by decide
theorem step_ok : cert E1 E1 phase1 phase1 R1 M1 = true := by decide
theorem cert_edge {Ein Eout : List Edge} {pin pout R M : List Nat}
    (hc : cert Ein Eout pin pout R M = true)
    {u s v q b q' s' : Nat} (he : (u,s,v) ∈ Ein)
    (hq : q≤18) (hb : b≤1)
    (hs : localStep (clock (readN pin u)) s q b = some (q',s')) :
    readN R (id u q) ≤ readN R (id v q') ∧
      (readN R (id u q) = readN R (id v q') →
      (readN M (id u q),s',readN M (id v q')) ∈ Eout ∧
      readN pout (readN M (id u q)) = readN pin u) := by
  unfold cert at hc
  have h := List.all_eq_true.mp hc (u,s,v) he
  have h := List.all_eq_true.mp h q (List.mem_range.mpr (by omega))
  have h := List.all_eq_true.mp h b (List.mem_range.mpr (by omega))
  simp only [hs, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨h.1, ?_⟩
  intro hr
  simpa [hr] using h.2
theorem le_chain (f : Nat→Nat) (T i j : Nat)
    (h : ∀ k<T, f k ≤ f (k+1)) (hij : i≤j) (hj : j≤T) :
    f i ≤ f j := by
  induction j with
  | zero =>
    have h0 : i=0 := by omega
    subst i
    omega
  | succ j ih =>
    by_cases he : i=j+1
    · rw [he]
      exact Nat.le_refl _
    · exact Nat.le_trans (ih (by omega) (by omega)) (h j (by omega))
def Cyc (E : List Edge) (ph : List Nat) (T : Nat)
    (u s : Nat→Nat) : Prop :=
  u 0 = u T ∧ ∀ t<T, (u t,s t,u (t+1)) ∈ E ∧ readN ph (u t)=t%11
theorem lift_cyc {Ein Eout : List Edge} {pin pout R M : List Nat}
    (hc : cert Ein Eout pin pout R M = true)
    {T : Nat} {u s q b s' : Nat→Nat}
    (hp : Cyc Ein pin T u s) (hq0 : q 0=q T)
    (hq : ∀ t<T,q t≤18) (hb : ∀ t<T,b t≤1)
    (hs : ∀ t<T,localStep (clock t) (s t) (q t) (b t) =
        some (q (t+1),s' t)) :
    Cyc Eout pout T (fun t => readN M (id (u t) (q t))) s' := by
  let r := fun t => readN R (id (u t) (q t))
  have h0 : r 0=r T := by simp [r,hp.1,hq0]
  have hc' (t : Nat) (ht : t<T) := cert_edge hc (hp.2 t ht).1 (hq t ht) (hb t ht)
    (by rw [(hp.2 t ht).2]; simpa [clock,Nat.mod_mod] using hs t ht)
  have hm : ∀ t<T,r t≤r (t+1) := fun t ht => (hc' t ht).1
  refine ⟨by simp [hp.1,hq0],?_⟩
  intro t ht
  have hre : r t=r (t+1) := by
    have ha := le_chain r T 0 t hm (by omega) (by omega)
    have hb' := le_chain r T (t+1) T hm (by omega) (by omega)
    have hd := hm t ht
    omega
  have he := (hc' t ht).2 hre
  exact ⟨he.1,he.2.trans (hp.2 t ht).2⟩
theorem E1_opposite {u s v : Nat}
    (he : (u,s,v)∈E1) (hp : readN phase1 u=0 ∨ readN phase1 u=8) :
    s=1 ∨ s=2 := by
  simp [E1] at he
  rcases he with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _
  all_goals simp_all [phase1,readN]
def seam (t : Nat) : Nat :=
  [1,1,2,2,29,10,29,1,1,2,29].getD (t%11) 0
structure Columns (T : Nat) (q b s : Nat→Nat→Nat) : Prop where
  positive : 0<T
  period : T%11=0
  seam_eq : ∀ t<T,s 0 t=seam t
  cyclic : ∀ j,q j 0=q j T
  q_bound : ∀ j t,t<T → q j t≤18
  b_bound : ∀ j t,t<T → b j t≤1
  step : ∀ j t,t<T → localStep (clock t) (s j t) (q j t) (b j t) =
    some (q j (t+1),s (j+1) t)
theorem seam_cyc {T : Nat} {q b s : Nat→Nat→Nat}
    (h : Columns T q b s) :
    Cyc E0 phase0 T (fun t => t%11) (s 0) := by
  refine ⟨by simp [h.period],?_⟩
  intro t ht
  rw [h.seam_eq t ht]
  have hnext : (t+1)%11=(t%11+1)%11 := by rw [Nat.add_mod]
  change (t%11,seam t,(t+1)%11) ∈ E0 ∧ readN phase0 (t%11)=t%11
  rw [hnext]
  have cases : t%11=0 ∨ t%11=1 ∨ t%11=2 ∨ t%11=3 ∨ t%11=4 ∨ t%11=5 ∨
    t%11=6 ∨ t%11=7 ∨ t%11=8 ∨ t%11=9 ∨ t%11=10 := by omega
  rcases cases with h0|h0|h0|h0|h0|h0|h0|h0|h0|h0|h0
  all_goals simp [h0,E0,phase0,seam,readN]
theorem subsequent_cyc {T : Nat} {q b s : Nat→Nat→Nat}
    (h : Columns T q b s) (j : Nat) :
    ∃ u, Cyc E1 phase1 T u (s (j+1)) := by
  induction j with
  | zero =>
    exact ⟨_,lift_cyc base_ok (seam_cyc h) (h.cyclic 0)
      (h.q_bound 0) (h.b_bound 0) (h.step 0)⟩
  | succ j ih =>
    obtain ⟨u,hu⟩ := ih
    exact ⟨_,lift_cyc step_ok hu (h.cyclic (j+1))
      (h.q_bound (j+1)) (h.b_bound (j+1)) (h.step (j+1))⟩
theorem all_opposite {T : Nat} {q b s : Nat→Nat→Nat}
    (h : Columns T q b s) (j t : Nat) (ht : t<T)
    (hp : t%11=0 ∨ t%11=8) :
    s j t=1 ∨ s j t=2 := by
  cases j with
  | zero =>
    rw [h.seam_eq t ht]
    rcases hp with ha|ha <;> simp [seam,ha]
  | succ j =>
    obtain ⟨u,hu⟩ := subsequent_cyc h j
    exact E1_opposite (hu.2 t ht).1 (by rw [(hu.2 t ht).2]; exact hp)
theorem no_stationary_terminal {T : Nat} {q b s : Nat→Nat→Nat}
    (h : Columns T q b s) (w : Nat→Nat)
    (hGrow : w 8=w 0+3)
    (hTerm : ∀ t<T,w t%2=0 →
      Lbit (clock t) (s (w t/2) t)=Hbit (clock t) (s (w t/2) t)) :
    False := by
  have ht8 : 8<T := by have := h.positive; have := h.period; omega
  by_cases hEven : w 0%2=0
  · have he := hTerm 0 h.positive hEven
    rcases all_opposite h (w 0/2) 0 h.positive (Or.inl rfl) with hq|hq <;>
      simp [hq,clock,Lbit,Hbit] at he
  · have h8 : w 8%2=0 := by omega
    have he := hTerm 8 ht8 h8
    rcases all_opposite h (w 8/2) 8 ht8 (Or.inr rfl) with hq|hq <;>
      simp [hq,clock,Lbit,Hbit] at he
#print axioms no_stationary_terminal
end P29SeamCycle
