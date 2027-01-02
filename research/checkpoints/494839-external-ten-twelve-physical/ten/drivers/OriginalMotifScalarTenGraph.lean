import P196.OriginalMotifScalarTenGraph
open P196.OriginalMotifScalarTenGraph
example : Nat → Nat → List Nat := tenForward
example : Type := TenCase
example : List TenCase := tenCases
example (c : TenCase) (hc : c∈tenCases) (s : Nat → Nat) (n : Nat)
    (h0 : s 0=c.initial)
    (h : ∀ i, i<n → s (i+1)∈tenForward c.mask (s i)) :
    s n≠c.terminalThree ∧ s n≠c.terminalSix :=
  ten_forward_graph_obstruction c hc s n h0 h
#print axioms ten_forward_graph_obstruction

set_option autoImplicit false
example : Nat → Nat → Nat := graphSlots
example : Nat → Nat := graphBase
example : (Nat → Nat) → Nat → Nat := graphMask
example : Nat → (Nat → Nat) → Nat → Nat := graphDelay
example : Nat → (Nat → Nat) → (Nat → Nat) → (Nat → Nat) → Nat := graphPort
example
    (g s : Nat) (a b ln hn : Nat → Nat)
    (ha : a 0<10) (hret : a 10=a 0)
    (hb0 : b 0=(s%graphBase g)/10^(graphSlots g 10-1)%10)
    (hhn : ∀ t, t<10 → hn t≤1)
    (hl : ∀ t, t<10 →
      ln t=(a t+b t+(s/graphBase g/1024)/2^t%2)/10)
    (hh : ∀ t, t<10 →
      (a t+b t+hn t)/10=(s/graphBase g%1024)/2^t%2)
    (ha' : ∀ t, t<10 →
      a (t+1)=(a t+b t+(s/graphBase g/1024)/2^t%2)%10)
    (hb' : ∀ t, t<10 →
      b (t+1)=(if g/2^t%2=1 then
        (s%graphBase g)/10^(graphSlots g t)%10
        else (a t+b t+hn t)%10)) :
    graphPort g ln hn (fun t => (a t+b t+hn t)%10)∈tenForward g s :=
  ten_forward_of_decoded_cells g s a b ln hn ha hret hb0 hhn hl hh ha' hb'
#print axioms ten_forward_of_decoded_cells
