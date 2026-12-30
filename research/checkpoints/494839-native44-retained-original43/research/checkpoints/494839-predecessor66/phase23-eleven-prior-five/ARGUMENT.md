# Original23 eleven-prefix predecessor histories

Status: source complete; independent source review, compilation, endpoint audit 和 canonical replay pending.

## Exact statement

Assume original `capsB width rows=true`, an independent offset `b=0 ∨ b=80 ∨ b=160`, 和 `(rows.getD (b+23) []).take 5=[16,11,8,10,11]`.

The endpoint `W20ScalarT240.Terminal23EightTenElevenPriorFive.caps_phase23_eight_ten_eleven_prior_five` returns exactly one of:

| Actual22 first five | Actual21 first five | Actual H21(5) |
| --- | --- | --- |
| [18,11,6,13,7] | [9,5,13,6,3] | 1 |
| [18,11,6,13,16] | [9,5,13,6,8] | 0 |
| [18,11,15,4,7] | [9,5,17,11,13] | 0 |

No A3 premise, extra width premise, or independent carry variable is added.

## Original-row bridge

Accepted Terminal20To22Profile gives actual20 prefix[12,15,9], actual H20(3)=0, actual21 second5/H21(2)=1, 和 actual22 second11. Accepted head facts fix heads12/9/18; accepted caps_width_six supplies depth6.

All partial edges use these same original rows. Stationary21 depths3/4/5 keep distinct actual H21(3), H21(4), H21(5) inlets. Moving20 depths4/5/6 crop to actual21 depths3/4/5. Stationary22 depth5 crops to the given actual23 prefix. Adjacent high-carry equalities come from high_carry_step on that same original row with its actual source length.

## Source22 domains 和 fourth pairs

The complete copied phase22_eight_ten_eleven_domains gives third22∈{6,15}, fourth22∈{4,13}, fifth22∈{7,16}. Quotient bits remain correlated inside the actual edge. All four initial third/fourth products enter the classification.

Stationary21 gives:

| Third22 | Fourth22 | Third21 | Fourth21 | H21(4) |
| --- | --- | --- | --- | --- |
| 6 | 4 | 13 | 1 | 1 |
| 6 | 13 | 13 | 6 | 0 |
| 15 | 4 | 17 | 11 | 1 |
| 15 | 13 | 17 | 16 | 0 |

Moving20 third output fixes fourth20=3 when third21=13, or fourth20=7 when third21=17. In the first row, fourth21=1 contradicts the same moving20 fourth-output lower bound3. The remaining three fourth histories retain their original carry correlations.

## New fifth inverse

Write U=fourth21, V=fifth21, C=H21(5), S=fifth22, K=H21(4). The stationary equation is

`(V+(U+1)/10)%10+(V+C)%10=S`, with `(V+C)/10=K`.

Its bounded bit split gives all six local cases:

| U | S | V | C |
| --- | --- | --- | --- |
| 6 | 7 | 3 | 1 |
| 6 | 16 | 8 | 0 |
| 11 | 7 | 13 | 0 |
| 11 | 16 | 17 | 1 |
| 16 | 7 | 3 | 0 |
| 16 | 16 | 7 | 1 |

The full bounded equation retains coefficient9 crossings before any case is excluded.

For U=16, moving20 forces fifth20=9 with H20(5)=0, or fifth20=18. The next high summand is at least8, so V≥8. This contradicts both V=3 和 V=7. The valid ninth-coefficient case remains explicit in the bound.

For U=11, moving20 forces fifth20=4 or13. The next output has low summand≤9 和 high summand≤5, hence V≤14. This removes V=17 while retaining V=13.

The final scalar join leaves exactly the three stated pairs. Prefix reconstruction keeps actual H21(5) paired with each complete list.

## Provenance 和 scope

Fifteen complete private declarations match ec07c30de328e3490c9df9c415905944eb9c760c byte-for-byte. The source22 domain declaration matches f267e9decf9e7b03f1dc3c8075b91b852e7f7936 byte-for-byte. Two scalar lemmas are new. Reversing the documented name/prefix substitutions in the full actual-row adapter restores the complete ec07 adapter.

Only PrefixWindowCaps, ExceptionalHead, WidthSix, JointPhysical, 和 accepted Terminal20To22Profile are imported. Neither copied research module is imported. No nine-tail application, selected A3 proof, whole-A3 exclusion, solver/census/native run, archive pass, cache/ledger operation, or ref mutation is claimed.

Source: 34bfbed656bd4ea4c9663014fd024aba3a397304; 21566 bytes; SHA256 1b159fdda97a23f7d660597e83b54eeb6633ff93e6e8ebee658e19f8ff259d64.
