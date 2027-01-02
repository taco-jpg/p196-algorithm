import P196.OriginalMotifScalarTwelveGraph
open P196.OriginalMotifScalarTwelveGraph
example : Nat → Nat → List Nat := twelveForward
example : Nat → List Nat := twelveBackward
example : Type := TwelveCase
example : List TwelveCase := twelveCases
example : List Nat := spacedFourBackwardCertificate
example (c : TwelveCase) (hc : c∈twelveCases) (s : Nat → Nat) (n : Nat)
    (h0 : s 0=c.initial)
    (h : ∀ i, i<n → s (i+1)∈twelveForward c.mask (s i)) :
    s n≠c.terminalThree ∧ s n≠c.terminalSix :=
  twelve_forward_graph_obstruction c hc s n h0 h
example (s : Nat → Nat) (n : Nat) (h0 : s 0=2184111)
    (h : ∀ i, i<n → s i∈twelveBackward (s (i+1))) :
    s n≠11184810333 ∧ s n≠5592405666 :=
  twelve_spacedFour_graph_obstruction s n h0 h
#print axioms twelve_forward_graph_obstruction
#print axioms twelve_spacedFour_graph_obstruction

set_option autoImplicit false
example : Nat → Nat → Nat := graphSlots
example : Nat → Nat := graphBase
example : (Nat → Nat) → Nat → Nat := graphMask
example : Nat → (Nat → Nat) → Nat → Nat := graphDelay
example : Nat → (Nat → Nat) → (Nat → Nat) → (Nat → Nat) → Nat := graphPort
example
    (g s : Nat) (a b ln hn : Nat → Nat)
    (ha : a 0<10) (hret : a 12=a 0)
    (hb0 : b 0=(s%graphBase g)/10^(graphSlots g 12-1)%10)
    (hhn : ∀ t, t<12 → hn t≤1)
    (hl : ∀ t, t<12 →
      ln t=(a t+b t+(s/graphBase g/4096)/2^t%2)/10)
    (hh : ∀ t, t<12 →
      (a t+b t+hn t)/10=(s/graphBase g%4096)/2^t%2)
    (ha' : ∀ t, t<12 →
      a (t+1)=(a t+b t+(s/graphBase g/4096)/2^t%2)%10)
    (hb' : ∀ t, t<12 →
      b (t+1)=(if g/2^t%2=1 then
        (s%graphBase g)/10^(graphSlots g t)%10
        else (a t+b t+hn t)%10)) :
    graphPort g ln hn (fun t => (a t+b t+hn t)%10)∈twelveForward g s :=
  twelve_forward_of_decoded_cells g s a b ln hn ha hret hb0 hhn hl hh ha' hb'
#print axioms twelve_forward_of_decoded_cells
example
    (s : Nat) (a b lin hout : Nat → Nat)
    (ha : ∀ t, t<12 → a t<10) (hb : ∀ t, t<12 → b t<10)
    (hare : a 12=a 0) (hbre : b 12=b 0)
    (hli : ∀ t, t<12 → lin t≤1)
    (hl : ∀ t, t<12 →
      (a t+b t+lin t)/10=(s/1000/4096)/2^t%2)
    (ha' : ∀ t, t<12 → a (t+1)=(a t+b t+lin t)%10)
    (hh : ∀ t, t<12 →
      hout t=(a t+b t+(s/1000%4096)/2^t%2)/10)
    (hb' : ∀ t, t<12 →
      (a t+b t+(s/1000%4096)/2^t%2)%10=
        (if t%4=3 then (s%1000)/10^(t/4)%10 else b (t+1))) :
    graphPort 2184 lin hout (fun t => b (t+1))∈twelveBackward s :=
  twelve_backward_of_decoded_cells s a b lin hout ha hb hare hbre hli hl ha' hh hb'
#print axioms twelve_backward_of_decoded_cells
