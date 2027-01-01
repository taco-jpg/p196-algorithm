# Actual six-column exclusion — source-only checkpoint

The complete Lean draft excludes actual [14,2+9a,5+9b,4+9c,7+9u,2+9v] at own width >=6 with all five bits <=1. It is not yet compiled.

Reflection first derives width >=7. The same actual E predecessor is nongrowing because the current head is14. The same actual F predecessor of E is nongrowing because E begins7,1+4a and a growing head7 emits second >=6. The same actual G predecessor of F must grow: a nongrowing inverse of [3,10+2a] is [1,15+a], excluded by the existing actual_one_large theorem at its own derived positive clock.

The G four-column selector forces a=1,b=c=0. E then has six-column prefix [7,5,12,11,13+4u,10u+5v], and F has five-column prefix [3,12,15,15,6+2u]. The same G five-column bound forces u=1. Only at this point is the six-column nongrowing uniqueness theorem applied to E: its fifth entry17 and last entry10+5v are strictly interior. The earlier u=v=0 zero case is never passed to an interior uniqueness theorem.

This gives F prefix [3,12,15,15,8,5+2v]. The same G reverse carry through source9 forces its sixth output >=9, while5+2v<=7. The original G6 supplier returns False.

Root owns this actual composition. M193 owns the separate G4 selector. Receiver owns G5/G6; M191 owns the actual5779119 growing history and independently reviewed the raw nongrowing attachments. RawRows is at85c6380, its sole peer at a321531. G5/G6 is at6003c363. The actual incoming101415929 history and its exact original CP159 provider are already preserved. All pending dependencies must pass the unchanged native gate before this conclusion is established.
