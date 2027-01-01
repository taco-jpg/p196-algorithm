import FoldedPrefixCharge
namespace Fusion196.FoldedTerminalCharge
open Agent107.FoldedTransducer Fusion196.NeutralSwitchCompleteFamily
open Fusion196.FoldedPrefixCharge
set_option autoImplicit false
set_option warningAsError true

def halfCenter (c:Option Nat):Int:=Int.ofNat (c.getD 0/2)
def wordMass (w:Word):Int:=mass w.pairs+halfCenter w.center
def wordAlt (w:Word):Int:=alt w.pairs+flip w.pairs (halfCenter w.center)

theorem mass_append (xs ys:List Nat):mass (xs++ys)=mass xs+mass ys:=by
  induction xs with
  |nil=>simp [mass]
  |cons x xs ih=>simp [mass,ih,Int.add_assoc]

theorem walk_len {s t:State}{xs ys:List Nat}(h:Walk s t xs ys):xs.length=ys.length:=by
  induction h with
  |nil=>rfl
  |cons he hw ih=>simp [ih]

theorem walk_clock {s t:State}{xs ys:List Nat}(h:Walk s t xs ys):t.overflow=s.overflow:=by
  induction h with
  |nil=>rfl
  |cons he hw ih=>exact ih.trans (state_overflow he)

theorem flip_len {xs ys:List Nat}(h:xs.length=ys.length)(x:Int):flip xs x=flip ys x:=by
  simp [FoldedPrefixCharge.flip,h]

theorem walk_delay_nonneg {s t:State}{xs ys:List Nat}(h:Walk s t xs ys)
    (hg:s.overflow=1)(hd:0≤s.delay):0≤t.delay:=by
  induction h with
  |nil=>exact hd
  | @cons s t u x xs ys he hw ih=>
    apply ih (by rw [state_overflow he,hg])
    rw [state_delay he,hg]
    simp <;> omega

theorem complete_mass {a b:Word}(h:CompleteStep a b):
    (wordMass b-2*wordMass a)%3=0:=by
  obtain ⟨f,t,ys,hf,hw,ht,hy,hc⟩:=h
  have hclock:t.overflow=f:=by simpa [initial] using walk_clock hw
  rcases (show f=0∨f=1 by omega) with h0|h1
  · rw [h0] at hw hclock
    have hm:=(flat_prefix hw).1
    cases Cc:a.center with
    |none=>
      have he:t.low=t.high:=by simpa [Terminal,Cc] using ht.2
      simp only [terminalExtra,hclock,if_true,Option.toList_none,List.append_nil] at hy
      simp only [terminalCenter,hclock,if_true,Cc,Option.map_none] at hc
      simp [wordMass,halfCenter,←hy,←hc,Cc,Fmass,L,H] at *
      omega
    |some c=>
      have he:c%2=0∧(c+t.low)/10=t.high:=
        (show c≤18∧c%2=0∧(c+t.low)/10=t.high from by simpa [Terminal,Cc] using ht.2).2
      simp only [terminalExtra,hclock,if_true,Option.toList_none,List.append_nil] at hy
      simp only [terminalCenter,hclock,if_true,Cc,Option.map_some] at hc
      simp [wordMass,halfCenter,←hy,←hc,Cc,Fmass,L,H] at *
      omega
  · rw [h1] at hw hclock
    have hm:=(growth_prefix hw).1
    cases Cc:a.center with
    |none=>
      have he:t.low=t.high:=by simpa [Terminal,Cc] using ht.2
      simp only [terminalExtra,hclock,Nat.one_ne_zero,ite_false,Cc,Option.map_none,Option.toList_none,List.append_nil] at hy
      simp only [terminalCenter,hclock,Nat.one_ne_zero,ite_false,Cc] at hc
      have hd:=walk_delay_nonneg hw (by decide) (by decide)
      simp [wordMass,halfCenter,←hy,←hc,Cc,U,L,H,Int.toNat_of_nonneg hd] at *
      omega
    |some c=>
      have he:c%2=0∧(c+t.low)/10=t.high:=
        (show c≤18∧c%2=0∧(c+t.low)/10=t.high from by simpa [Terminal,Cc] using ht.2).2
      simp only [terminalExtra,hclock,Nat.one_ne_zero,ite_false,Cc,Option.map_some,Option.toList_some] at hy
      simp only [terminalCenter,hclock,Nat.one_ne_zero,ite_false,Cc] at hc
      have hd:=walk_delay_nonneg hw (by decide) (by decide)
      simp [wordMass,halfCenter,←hy,←hc,Cc,U,L,H,mass_append,mass,Int.toNat_of_nonneg hd] at *
      omega


/-- Every actual odd output has zero alternating folded mass mod11 if the
source is even or is an odd row already carrying zero charge. -/
theorem complete_odd_alt {a b:Word}(h:CompleteStep a b)
    (hOdd:∃v,b.center=some v)
    (hCharge:∀v,a.center=some v→wordAlt a%11=0):
    wordAlt b%11=0:=by
  obtain ⟨v,hv⟩:=hOdd
  obtain ⟨f,t,ys,hf,hw,ht,hy,hc⟩:=h
  have hclock:t.overflow=f:=by simpa [initial] using walk_clock hw
  have hlen:=walk_len hw
  rcases (show f=0∨f=1 by omega) with h0|h1
  · rw [h0] at hw hclock
    have hm:=(flat_prefix hw).2
    simp only [terminalExtra,hclock,if_true,Option.toList_none,List.append_nil] at hy
    cases Cc:a.center with
    |none=>
      simp [terminalCenter,hclock,Cc,hv] at hc
    |some c=>
      have he:c%2=0∧(c+t.low)/10=t.high:=
        (show c≤18∧c%2=0∧(c+t.low)/10=t.high from by simpa [Terminal,Cc] using ht.2).2
      have hcD:c=2*(c/2):=by omega
      have hEqNat:(c+t.low)%10+10*t.high=c+t.low:=by omega
      have hcI:=congrArg Int.ofNat hcD
      have hEqI:=congrArg Int.ofNat hEqNat
      simp [Int.ofNat_eq_coe,Int.natCast_add,Int.natCast_mul] at hcI hEqI
      have hA:=hCharge c Cc
      simp [terminalCenter,hclock,Cc] at hc
      simp only [wordAlt,halfCenter,Cc,Option.getD_some] at hA
      simp only [wordAlt,←hy,←hc,halfCenter,Option.getD_some]
      rw [flip_len hlen.symm]
      by_cases hp:a.pairs.length%2=0
      · simp [FoldedPrefixCharge.flip,hp,B,L,H] at hm hA ⊢
        omega
      · simp [FoldedPrefixCharge.flip,hp,B,L,H] at hm hA ⊢
        omega
  · rw [h1] at hw hclock
    have hm:=(growth_prefix hw).2
    have hd:=walk_delay_nonneg hw (by decide) (by decide)
    cases Cc:a.center with
    |none=>
      have he:t.low=t.high:=by simpa [Terminal,Cc] using ht.2
      simp [terminalExtra,hclock,Cc] at hy
      simp [terminalCenter,hclock,Cc] at hc
      simp only [wordAlt,←hy,←hc,halfCenter,Option.getD_some]
      rw [flip_len hlen.symm]
      by_cases hp:a.pairs.length%2=0
      · simp [FoldedPrefixCharge.flip,hp,C,L,H,he,Int.toNat_of_nonneg hd] at hm ⊢
        omega
      · simp [FoldedPrefixCharge.flip,hp,C,L,H,he,Int.toNat_of_nonneg hd] at hm ⊢
        omega
    |some c=>
      simp [terminalCenter,hclock,Cc,hv] at hc

#print axioms complete_mass
#print axioms complete_odd_alt

end Fusion196.FoldedTerminalCharge
