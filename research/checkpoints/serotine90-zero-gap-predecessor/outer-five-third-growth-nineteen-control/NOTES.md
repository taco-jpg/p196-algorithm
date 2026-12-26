# One reconstructed j=19 third-growth control

Status: the fixed arithmetic 和 source checks pass; Lean/native verification is pending.

## Concrete result

Seed:
`50000000000070000900000000125499945099327765909055`

Marker j=19; exit v=26. The paired p width is52. The initial u width is50.
All seven u→t→s→r→q→a→b→p joins hold on their complete finite widths.

The eight initial widths are:
`[50,51,51,51,51,52,52,52]`

The eight initial clocks are:
`[1,0,0,0,1,0,0,0]`

The full fourteen-row widths are:
`[50,51,51,51,51,52,52,52,52,53,54,54,54,54]`

The full fourteen clocks are:
`[1,0,0,0,1,0,0,0,1,1,0,0,0,0]`

All fourteen canonical numbers 和 all fourteen paired-row values are
divisible by11 和 nonmultiples of3. The numerical residues modulo3 are:
`[1,2,1,2,1,2,1,2,1,2,1,2,1,2]`

No palindrome occurs at local times0 through13. The first palindrome,
computed directly at time14, is:
`840839999999999999998999997799999899999999999999938048`

## Exact canonical number list

```text
0: 50000000000070000900000000125499945099327765909055
1: 105090956772469055899452100125500845106327765909060
2: 166000524496070603904973101380499396070605424999561
3: 331999949002141297899056202759908702141299850000222
4: 554000007994282505709013405410907494282500799999355
5: 1108000004999565000418027909721814999565000499999810
6: 1297999945005224994599307006929955005224994500007821
7: 2584999999999450000198603013969909999450000000005742
8: 5059999999999999999298296117038820000000000000000594
9: 10009999999999999999586603233967750000000000000000099
10: 109010000000000000005363536464636349999999999999990100
11: 110109999999999999949000001099999850000000000000001001
12: 210210000000000000007999991200000799999999999999902012
13: 420420000000000000004999993400000499999999999999914024
14: 840839999999999999998999997799999899999999999999938048
```

Entries0 through13 are the fourteen canonical numbers in the full136-field
statement. Entry14 is the explicitly proved next-step palindrome.

## Construction without another search

The construction inserts precisely the two cells from the abstract
cycle into the saved j17 left prefixes, then reflects the paired rows.
For u the inserted low-side coefficients are [0,9]; for each other
initial row they are [9,9]. The reflected insertion is reversed.
Every row gains four columns. The exact actual cuts at every retained
state are checked, including both sides of the centre.

The digit realization uses the original deterministic greedy split for
each coefficient pair. Only the outer split is then solved algebraically.
The unadjusted number has residue8 modulo11. For even width50, changing
the outer low digit9 to x changes the residue by 2*(x−9). Since6 is the
inverse of2 modulo11, x≡9−6*8≡5 mod11. Thus the split is5/5.
No candidate digit splits were enumerated.

The complete actual reverse-add orbit of that one seed supplies all
fourteen rows. Each of the first eight rows is compared coefficient by
coefficient with the reconstructed paired rows. All thirteen full
physical joins, numeric steps 和 paired-value identities pass.

## Full F8 continuation

Let T=nextColumns p52, g=nextColumns T52, e=nextColumns g53,
h=nextColumns e54, k=nextColumns h54, m=nextColumns k54.

The literal checks give:

- T begins9,9,10, followed by nines at3≤i<19.
- T at19 through25 is4,17,16,5,9,13,2.
- T 和 g both grow; e,h,k,m are nongrowing.
- e20=8; e is9 at21≤i<26; e26=10.
- h26=1, k26=3, m26=7.
- Every coefficient of m below54 is at most9.

The public statement retains the full dynamic F8 formulation using
nextWidth, in addition to the literal identities.

## Source 和 exact reuse

New module:
`P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenThirdGrowthNineteenControl`

New endpoint:
`third_growth_nineteen_residual_history_control`

The full closed136-field type has the same ordered predicate families
as the original5fd7 control. It changes the fixed numeral/row data,
dimensions 和 marker/exit literals to the new witness.
All ten general helper declarations are byte-exact from5fd7.
Of136 ordered fields,60 statement strings 和123 proof terms are byte-exact.

The exact derivation records four whole-source stages,89 generator
stages 和15 verifier stages. Every full inverse recovers its complete
original input. The original source/module remains separate.

## Checks 和 limits

The reconstruction has180 direct fixed-data checks.
The source verifier has38 checks.
A separate interpreter evaluates all136 public fields from the source
literals. All pass. There are731 digit cells 和731 paired coefficient
cells in the fourteen literal rows.

Only this single new witness was reconstructed. The abstract arbitrary-n
cycle certificate remains separate. No claim of an arbitrary-n canonical
embedding, modular preservation under arbitrary pumping, or actual196
occurrence is made here. No graph/census, provider acquisition, native
execution, workflow or ref mutation occurred.
