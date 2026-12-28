# Actual [10,13,3,18] incoming frontier

Status: SOURCE_ONLY_UNCOMPILED. Complete Lean source, three imported-type audits 和 exact source provenance are provided. Independent review 和 native compilation remain pending.

For a SAME canonical orbit196 row D at clock k, width W>=5, the source retains:

| Row | Clock | Width | First five columns | Low carries 0..5 | Reflected carries 0..5 |
|---|---|---|---|---|---|
| D | k | W | [10,13,3,18,17+v] | retained through joins | v<=1 |
| P | k-1 | W | [5,6,11,18,18] | [0,0,0,1,1,1] | [0,0,1,1,1,v] |
| Q | k-2 | W | [2,13,5,9,9] | [0,0,1,0,0,0] | [0,1,0,0,0,0] |
| R | k-3 | W | [1,6,12,14,9] | [0,0,0,1,1,1] | [0,0,1,1,0,0] |
| S | k-4 | L=W-1 | [10,5+9a,7+9b,7+9c,2+9t] | [0,1,a,b,c,t] | [1,a,b,c,t,u] |

All a,b,c,t,u,v are bounded by1. The first three steps are nongrowing; the fourth is growing. Each witness retains its actual Canonical condition, Admissible condition, nextWidth equality 和 full pointwise nextColumns join. The main endpoint proves W>=11, L>=10 和 k>=17, with L=10 implying u=t.

## Fifth-column selection

Q's reflected carry at index4 is0, so Q4<=9. The SAME R has a growing predecessor whose reflected fifth summand is at least6. The NgCell at R4 has incoming low1/high0. For output at most9 和 input at least6, its retained solution is input9/output9/next-low1/next-high0. The exceptional9 is essential; replacing the input bound by4 would be false.

The next SAME NgCell at Q4=9, low0/high0, gives P4=18. The SAME cell at P4=18, low1/high1, gives D4=17+v. Thus both17 和18 remain. No whole-row exclusion follows.

## Width 和 clock boundaries

The physical S prefix first rules out widths4/5 by reflection. Its selected fifth column2+9t then rules out widths6/7/8 by reflection, giving L>=9. At physical L=9, central parity forces t0 和 carry overlap gives u=c; L=10 gives u=t. In the actual chain W>=10, but W=10 would identify R's low carry5=1 with its reflected carry5=0. Therefore W>=11, L>=10. The unchanged canonical width estimate 2L<=(k-4)+7 yields k>=17. The proof uses isolated arithmetic helpers for these final bounds.

## Evidence 和 remaining obligations

Root's eight new local prefix evaluations 和 fifth-cell record are held under the exact95cc ordinary checkpoint; neither program is executed here. No new finite census is performed. Twenty-eight private declaration bodies are literal donors; fifteen private declarations plus three public endpoints are new or adapted. Donor status is explicit, including three copied private lemmas from R134's source-only4efb packet. Only Foundation 和 Prefix are Lean imports.

Both original fifth values17/18 和 all admissible terminal bits remain open. This is an incoming-history frontier, not an occurrence, global invariant, full P196 resolution or accepted Lean theorem. Native compilation 和 an independent whole source/API review are required.
