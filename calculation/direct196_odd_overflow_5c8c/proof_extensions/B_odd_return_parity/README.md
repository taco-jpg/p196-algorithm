# Odd return profile and exact fourth-row carry parity

Source only; all five new endpoints are uncompiled.

The accepted BFiveMinimalGapParity ZeroReach theorem is reused. Its 42 odd states admit eight complete two-column returns. One further binary column leaves four complete return states and fixes the fourth row's low/high/delay to 0/1/6, the current output to 11, and the full same-column inputs to [5,12,6,10,5 or14], with the last choice fixed by the retained fifth high bit.

BNonfullReturnParity applies these three full-width columns to the same selected five physical rows. It retains the original105 caller and all fields supplied by BNonfullEvenReturnUpperCut. Reusing that even theorem yields the exact same-row equality carry(columnSum u(L-1))(L-(m+5))=m%2. The odd full-state profile is retained separately.

The inherited width alternative supplies2*m+9<=L. No new width, clock, centre, predecessor, or future-palindrome assumption is introduced. The original carryD1 and next-palindrome hypotheses remain explicit. The parent even result and its m4 tail dependency remain native-pending.

The diagnostics contain all eight two-return paths, all16 immediate binary continuation arcs, and a bounded five-step continuation with frontier counts8,8,16,12,21,49. These surviving layers are not an odd-family contradiction. No parity-closure or broad graph search is repeated.

The new finite proof uses the original productStep and stepChoices. The private return_values proof is an exact copy of the selected prior source; its full body and hash are recorded in dependencies.json. Full2 and full3 audits cover every new theorem type and axiom print. Sources, complete public definitions, raw diagnostics, programs, selected references, and explicit statuses are retained here.
