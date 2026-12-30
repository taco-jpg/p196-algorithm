import P196.Boundaries.Seam152.CarrySeparation.ShortRenewalGate
import P196.Boundaries.Seam76.LiteralBridge.PeriodicAdapter

namespace N228ReturningRootPairs.SharpOpening
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N76LiteralBridge MovingWall N76CycleLift
set_option Elab.async false
set_option maxHeartbeats 4000000

def bad0 : List (List Nat) := [[8,10],[8,11],[17,0],[17,1],[17,2],[17,9],[17,10],[17,11],[18,15]]
def bad1 : List (List Nat) := [[12,7],[12,8],[12,9],[12,10],[13,15]]
def bad2 : List (List Nat) := [[5,9],[5,15],[5,16],[5,17],[5,18],[6,0],[6,1],[6,2],[8,11],[8,12]]
def bad3 : List (List Nat) := [[9,11],[9,12],[9,13],[9,14],[9,15],[10,6],[10,7],[10,8],[12,10],[12,11]]
def bad4 : List (List Nat) := [[0,3],[0,4],[0,5],[0,6],[0,7],[0,8],[0,9],[0,10],[0,11],[0,12],[1,13],[1,14],[1,15],[1,16],[1,17],[1,18],[6,1],[6,2],[6,3],[6,4]]
def bad5 : List (List Nat) := [[1,1],[1,2],[1,3],[1,4],[1,5],[1,6],[1,7],[1,8],[1,9],[1,10],[2,5],[2,6],[2,7],[2,8],[2,9],[2,10],[7,7],[7,8],[7,9],[7,10]]
def bad6 : List (List Nat) := [[3,2],[3,3],[3,4],[3,5],[3,6],[3,7],[3,8],[3,9],[3,10],[3,11],[3,12],[3,13],[3,14],[3,15],[3,16],[3,17],[3,18],[4,0],[4,1],[4,9],[5,10],[5,11],[5,12],[5,13],[5,14],[5,15],[5,16],[5,17],[5,18],[6,0],[6,1],[6,9],[15,14],[15,15],[15,16],[15,17],[15,18],[16,0],[16,1],[16,9]]
def bad7 : List (List Nat) := [[4,4],[4,5],[4,6],[4,7],[4,8],[4,9],[4,10],[4,11],[4,12],[4,13],[5,4],[5,5],[5,13],[5,14],[6,6],[6,7],[6,8],[6,9],[6,10],[6,11],[6,12],[6,13],[6,14],[7,6],[7,7],[7,11],[7,12],[7,13],[7,14],[7,15],[7,16],[8,6],[8,7],[8,8]]
def bad8 : List (List Nat) := []

private theorem check0 : stepCheck f0 bad0 bad1=true := by decide +kernel

private theorem step0 (Q Z : List Nat) (hE : Accept f0 Q Z)
    (hp : HasPrefix bad0 Q) : HasPrefix bad1 Z :=
  transfer f0 bad0 bad1 Q Z (by decide) (by decide) (by decide) check0 hp hE

private theorem check1 : stepCheck f1 bad1 bad2=true := by decide +kernel

private theorem step1 (Q Z : List Nat) (hE : Accept f1 Q Z)
    (hp : HasPrefix bad1 Q) : HasPrefix bad2 Z :=
  transfer f1 bad1 bad2 Q Z (by decide) (by decide) (by decide) check1 hp hE

private theorem check2 : stepCheck f2 bad2 bad3=true := by decide +kernel

private theorem step2 (Q Z : List Nat) (hE : Accept f2 Q Z)
    (hp : HasPrefix bad2 Q) : HasPrefix bad3 Z :=
  transfer f2 bad2 bad3 Q Z (by decide) (by decide) (by decide) check2 hp hE

private theorem check3 : stepCheck f3 bad3 bad4=true := by decide +kernel

private theorem step3 (Q Z : List Nat) (hE : Accept f3 Q Z)
    (hp : HasPrefix bad3 Q) : HasPrefix bad4 Z :=
  transfer f3 bad3 bad4 Q Z (by decide) (by decide) (by decide) check3 hp hE

private theorem check4 : stepCheck f4 bad4 bad5=true := by decide +kernel

private theorem step4 (Q Z : List Nat) (hE : Accept f4 Q Z)
    (hp : HasPrefix bad4 Q) : HasPrefix bad5 Z :=
  transfer f4 bad4 bad5 Q Z (by decide) (by decide) (by decide) check4 hp hE

private theorem check5 : stepCheck f5 bad5 bad6=true := by decide +kernel

private theorem step5 (Q Z : List Nat) (hE : Accept f5 Q Z)
    (hp : HasPrefix bad5 Q) : HasPrefix bad6 Z :=
  transfer f5 bad5 bad6 Q Z (by decide) (by decide) (by decide) check5 hp hE

private theorem check6 : stepCheck f6 bad6 bad7=true := by decide +kernel

private theorem step6 (Q Z : List Nat) (hE : Accept f6 Q Z)
    (hp : HasPrefix bad6 Q) : HasPrefix bad7 Z :=
  transfer f6 bad6 bad7 Q Z (by decide) (by decide) (by decide) check6 hp hE

private theorem check7 : stepCheck f7 bad7 bad8=true := by decide +kernel

private theorem step7 (Q Z : List Nat) (hE : Accept f7 Q Z)
    (hp : HasPrefix bad7 Q) : HasPrefix bad8 Z :=
  transfer f7 bad7 bad8 Q Z (by decide) (by decide) (by decide) check7 hp hE

/-- Nine first-two prefixes are impossible through the actual opening0..7.
The untouched suffix remains arbitrary at every shared edge. -/
theorem literal_eight_not_bad (Q : Nat → List Nat) (a b : Nat) (T : List Nat)
    (hroot : Q 0=a::b::T)
    (hE : ∀ t, t<8 → Accept (tableFrame t) (Q t) (Q (t+1))) :
    [a,b]∉bad0 := by
  intro hm
  have h0 : HasPrefix bad0 (Q 0) := ⟨[a,b],hm,T,hroot⟩
  have h1 := step0 (Q 0) (Q 1) (by simpa only [frame0_eq] using hE 0 (by decide)) h0
  have h2 := step1 (Q 1) (Q 2) (by simpa only [frame1_eq] using hE 1 (by decide)) h1
  have h3 := step2 (Q 2) (Q 3) (by simpa only [frame2_eq] using hE 2 (by decide)) h2
  have h4 := step3 (Q 3) (Q 4) (by simpa only [frame3_eq] using hE 3 (by decide)) h3
  have h5 := step4 (Q 4) (Q 5) (by simpa only [frame4_eq] using hE 4 (by decide)) h4
  have h6 := step5 (Q 5) (Q 6) (by simpa only [frame5_eq] using hE 5 (by decide)) h5
  have h7 := step6 (Q 6) (Q 7) (by simpa only [frame6_eq] using hE 6 (by decide)) h6
  have h8 := step7 (Q 7) (Q 8) (by simpa only [frame7_eq] using hE 7 (by decide)) h7
  obtain ⟨S,hS,_,_⟩ := h8
  exact List.not_mem_nil hS

theorem first228_not_bad (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (a b : Nat) (T : List Nat)
    (hroot : Q (76*k.val)=a::b::T) : [a,b]∉bad0 := by
  have hl := (literal_first228_iff_original Q).mpr h
  apply literal_eight_not_bad (fun i => Q (76*k.val+i)) a b T
    (by simpa only [Nat.add_zero] using hroot)
  intro i hi
  have ht : 76*k.val+i<228 := by omega
  have ht' : 76*k.val+i+1<228 := by omega
  have hm : (76*k.val+i)%76=i := by omega
  have hz : (76*k.val+i+1)%228=76*k.val+(i+1) := by omega
  have he := hl (76*k.val+i) ht
  simpa only [hm,Nat.mod_eq_of_lt ht,hz] using he

#print axioms literal_eight_not_bad
#print axioms first228_not_bad
end N228ReturningRootPairs.SharpOpening
