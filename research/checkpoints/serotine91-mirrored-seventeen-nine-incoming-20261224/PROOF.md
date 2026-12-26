# Mirrored E17/A9 successor

Status: complete source-only Lean formalization; compilation, official same-object replay and imported full-type audit remain pending.

Retain the actual growing A-to-E and E-to-U maps, three nongrowing U/T/R transitions, previous E17/back1 and A9/back1, current A reflected carry1 and low carry0, current E low1, and actual U/T/R low010/back101. The 33 public arguments match the accepted E17 incoming signature except those three changed carry ports. No current U9 or selected-Q assumption is added.

The A growing identity gives E_k=output(A_k)=A_k mod10<=9. The E growing identity gives U_k=(E_k+1) mod10+7+Eback_k. E_k=9 is impossible because it gives U_k<=8 while actual reflected U carry is1. Thus E_k<=8, both E outgoing carries are0 and U_k=E_k+8<=16. Actual reflected A carry1 and the small E output force A_k=E_k+10 and next A low1.

The mirrored reflected equations exclude U10/11 using the reflected R carry1, and exclude U15/16 using the reflected T carry0. The four retained incoming profiles are (U,E,A)=(9,1,11),(12,4,14),(13,5,15),(14,6,16). The Q-selected refinement retains seven exact correlated rows. The row predicate is expanded fully in ImportedAudit; the selected-Q condition is an implication inside the conclusion.

The private scalar proof performs only four U cases and three binary inner-carry cases, with ordinary kernel decide and omega. Public proof arithmetic is factored into private lemmas. Two transport helpers are copied literally from the accepted E17 source; only Foundation is imported. This does not establish realization of any local row, entry from original196, or unbounded propagation.
