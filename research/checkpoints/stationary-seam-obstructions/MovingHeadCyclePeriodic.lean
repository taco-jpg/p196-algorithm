import MovingHeadCycle
namespace Fusion196.MovingHeadCycle.Periodic
open Agent107.FoldedTransducer Fusion196.NeutralSwitchCompleteFamily
open Fusion196.MovingHeadCycle
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000

def clock (t:Nat):Nat:=if t%4=0 then 1 else 0
def schedule (a:Nat):Nat→List Nat
  |0=>[]
  |n+1=>clock a::schedule (a+1) n

theorem schedule_mod (a b n:Nat) (h:a%4=b%4):schedule a n=schedule b n:=by
  induction n generalizing a b with
  |zero=>rfl
  |succ n ih=>
    have hh:(a+1)%4=(b+1)%4:=by omega
    simp only [schedule,clock,h,ih _ _ hh]

theorem actual_window (q:Nat→List Nat) (r:Nat→Nat) (a n:Nat)
    (h:∀t,Move (clock t) (r t) (q t) (q (t+1))):
    ∃hist,Path (schedule a n) (q a) hist (q (a+n)):=by
  induction n generalizing a with
  |zero=>exact ⟨[],by simpa using Path.nil (q a)⟩
  |succ n ih=>
    obtain ⟨hist,hP⟩:=ih (a+1)
    refine ⟨(r a,q a)::hist,?_⟩
    have he:a+1+n=a+(n+1):=by omega
    rw [he] at hP
    exact Path.cons (h a) hP

theorem retreat_head (g:Nat) (x y:List Nat) (hG:g≤1)
    (hL:0<x.length) (h:Move g 1 x y):g=0∧y.headD 0=1:=by
  obtain ⟨t,z,hW,hE⟩:=h
  cases hW with
  |@cons s t u v xs ys hT hW=>
    have he:emit (zeroPort g) 0 t.high=1:=by
      have h0: (takeNext (emit (zeroPort g) 0 t.high::ys) x.length).1=1:=
        congrArg Prod.fst hE
      simpa [takeNext] using h0
    have hg:g=0:=by
      by_cases hh:g=0
      · exact hh
      · have h1:g=1:=by omega
        simp [h1,zeroPort,emit] at he
    have hY:y=(1::ys).take x.length:=by
      have h0:=congrArg Prod.snd hE
      simpa [takeNext,he] using h0.symm
    refine ⟨hg,?_⟩
    rw [hY]
    cases x with
    |nil=>simp at hL
    |cons a xs=>simp

def NoCycle (shift:Nat):Prop:=
  ∀x:List Nat,∀hist:History,x.length=4→x.headD 0=1→(∀a,a∈x→a≤18)→
    Path (clocks shift) x hist x→False

theorem no_retreat (q:Nat→List Nat) (r:Nat→Nat)
    (hN:∀t,(q t).length=4) (hB:∀t a,a∈q t→a≤18)
    (hP:∀t,q (t+12)=q t)
    (hStep:∀t,Move (clock t) (r t) (q t) (q (t+1)))
    (h0:NoCycle 0) (h2:NoCycle 2) (h3:NoCycle 3)
    (t:Nat) (hr:r t=1):False:=by
  have hR:=hStep t
  rw [hr] at hR
  obtain ⟨hg,hHead⟩:=retreat_head _ _ _ (by unfold clock;split <;> omega) (by rw [hN];omega) hR
  have hFirst:t%4≠0:=by
    intro he
    simp [clock,he] at hg
  obtain ⟨hist,hWin⟩:=actual_window q r (t+1) 12 hStep
  rw [hP] at hWin
  rcases (show (t+1)%4=0∨(t+1)%4=2∨(t+1)%4=3 by omega) with hZ|hZ|hZ
  · have hs:=schedule_mod (t+1) 0 12 (by simpa using hZ)
    rw [hs] at hWin
    have hh:schedule 0 12=clocks 0:=by decide +kernel
    rw [hh] at hWin
    exact h0 _ _ (hN _) hHead (hB _) hWin
  · have hs:=schedule_mod (t+1) 2 12 (by simpa using hZ)
    rw [hs] at hWin
    have hh:schedule 2 12=clocks 2:=by decide +kernel
    rw [hh] at hWin
    exact h2 _ _ (hN _) hHead (hB _) hWin
  · have hs:=schedule_mod (t+1) 3 12 (by simpa using hZ)
    rw [hs] at hWin
    have hh:schedule 3 12=clocks 3:=by decide +kernel
    rw [hh] at hWin
    exact h3 _ _ (hN _) hHead (hB _) hWin

#print axioms retreat_head
#print axioms no_retreat
end Fusion196.MovingHeadCycle.Periodic
