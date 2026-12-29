# Proposed all-width B4=12 obstruction

Status: mathematical argument only; complete Lean proof 和 native verification pending. The companion Lean file defines the obligation without asserting it.

Owner: incoming_review. Distinct from native_route's older-F/M203 lane.

In the SAME S12 history E -> C -> R -> B, the B4=12 case gives E4=9, lowE5=1, backE5=0, backC5=0. The original OlderGrowingPorts supplies E0=12. Let E width be K>=5 和 C width L=K+1.

Inductive state at n>=4: E_n=9, carryE(n+1)=1, carryE(K-(n+1))=0, carryC(L-(n+1))=0. For i=n+1<K, the delayed growing emission is C_i=(E_i+1)%10+9. The zero reverse C carry gives (C_i+nextBackC)/10=0, hence C_i<=9. Therefore C_i=9 和 (E_i+1)%10=0. Since E_i<=18, E_i=9. The reverse E equation 和 reverse C equation force their next reverse carries0; forward E carry becomes1. The same state propagates.

At n=K-1, E_(K-1)=9 contradicts admissible symmetry E_(K-1)=E0=12. K=5 already contradicts the initial E4=9. No search bound or finite enumeration is used.

Remaining obligations: formalize the variable-index carry/emission step; prove finite induction through the last active coordinate; obtain the initial state from the exact S12 B4=12 physical case; attach it to the same retained actual witnesses with unchanged public hypotheses. No B4=12 exclusion is yet credited.
