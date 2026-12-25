# Symbolic proof for the unchanged fourth-pair theorem

Status: complete Lean source, native pending. The original binary attempt remains unchanged. This source is not an accepted theorem and has not been activated.

All13 original Nat variables,25 premises, the complete thirteen-pair conclusion, Foundation-only import, options, expanded audit and axiom query are unchanged. Only the proof body is different. No saved-path table or external enumeration is used.

The new argument derives x4>=14 directly: if x4<=13, cut4 and b4<=1 place both x4+1 and x4+b4 in[10,20). Their two remainders imply x5<=8, contradicting cut5 with b5<=1. Therefore the exact fourth recurrence is x5+19=2*x4+b4.

At x4=14, x5=9+b4. Case b4=0 forces b5=1 and x6=9; case b4=1 gives x6<=1, contradicting the unchanged terminal support. At x4=15, x5=11+b4 gives x6<=5, hence x6=4 or5 by that same terminal support.

The earlier recurrences force x2>=10. Values12,14,16 produce x3=5+b2,9+b2,13+b2 respectively; their next recurrence contradicts x4>=14. Value13 produces x3=7+b2 and x4=14+b2. Value17 produces x3=15+b2 and x4=13+b2; the lower bound then forces x4=14.

Finally the original initial cases2,6 force x2=13; cases4,8 force x2=17. Their conclusions follow from the two tail implications. Initial9 directly reuses the original terminal support. Every interval/remainder reduction is written inside the Lean proof using Nat.mod_add_div and explicit division facts.

The reason for preparing this alternative is the observed long-running current binary proof under the unchanged1200-second aggregate cap. No cause or failure is inferred before the actual result. No existing accepted theorem is rebuilt, no source in the active gate is changed, and no native retry is launched by this checkpoint.
