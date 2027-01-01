# Neutral nonaligned two-wire release

An exact, finite, independently checked all-parameter original reverse-and-add stage. It does not establish a recurrent macro or a decimal Lychrel seed.

This is the charge-neutral variant of [nonaligned two-wire release](../nonaligned-two-wire-release/README.md): four additional cells in each outer/inner unit-scalar reservoir at the preparatory contact. The nine possible equal residual offsets modulo 9 were evaluated by exact affine digit carries; all have the same actual 16-clock calendar `1010101001010100`. Their endpoint cut charges are 7,3,8,4,0,5,1,6,2. Offset 4 uniquely gives both neutral cuts.

Source: even folded raw row of 54 ordinary pairs plus two independent pump counts, cuts 24 and 36 in Opp9 stocks. Endpoint: 57 ordinary pairs plus true raw center12 (center digit6), stocks matched18 and matched00 at those same cuts, both prefix charges 0 mod9 and total charge 0. Every phase has a cap high pair sum other than 11; initial odd raw17 proves nonpalindrome for every realization. Full port loops are checked across all steps.

The exact `NeutralNonAlignedTwoWireRelease.lean` uses verified `BlockCutMacro` and proves 16 complete physical steps and 17 high witnesses for arbitrary independent natural pump counts. Independent parent strict Lean 4.19.0 warning-as-error and official kernel checker passed all 33 named endpoints. Only propext and Quot.sound; no sorry/admit/native_decide.

Exact full physical rows and direct independent original decimal replay are in `physical-rows.json`. Parent replay checked 96 original steps, 9,420 port columns, six independent/combined pump controls including (100,11), width330→337; all rows nonpalindromic. Finite numeric samples are auxiliary controls, not the all-width proof.

The final caps differ from the source. A genuine physical role transfer or actual all-time reset remains unresolved.
