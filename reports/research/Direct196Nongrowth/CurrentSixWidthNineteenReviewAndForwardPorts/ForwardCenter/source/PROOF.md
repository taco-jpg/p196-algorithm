# SAME-M forward center necessity

Status: complete Lean source, uncompiled. The DATA checks do not constitute native Lean acceptance.

## Public interfaces

The Foundation-only module has two public endpoints:

1. physical_normalized_fourteen_center: 4 inputs. From an actual admissible width14 folded row, outer coefficient10, and fifth coefficient6 or15, it defines
   x=(M6+(M6+carry M6)/10)%10
   and proves x<=9, K6=6+x, K7=2x, and x=3 implies M6=3 or12.
2. physical_fourteen_center_forward: 3 inputs. It takes actual admissibility at14 and one of the four retained six-prefixes [10,11,8,5,a,b], with a,b in {6,15}. It derives the eighth iterPairs width18, and proves that its coefficient5=14 implies M6=3 or12.

The actual module has one full24 endpoint, actual196_older_third_width_fourteen_forward. Its domain is exactly the original nongrowing-history caller domain. Its first conjunct is the entire prior result. Its second conjunct retains the same J/K/M/S/V/W/X witnesses and records, adding only L=18 -> M6=3 or12 inside the existing M1=11 branch.

## Actual local calculation

The first transition uses reflected symmetry and actual carry recurrences, so K's local window is (12,6+x,2x). Four nongrowing window transitions, followed by three growing window transitions, produce the final fifth coefficient. Head coefficients and actual carries establish every clock, including the two outer9 cases. The resulting clocks are10000111.

For x from0 through9, the final fifth coefficients are:
13,5,6,14,7,7,9,10,11,12.

The Lean proof checks this finite ten-value implication with ordinary decide. It does not enumerate76 complete words. The supplied76 diagnostic rows are retained in the author inputs and cross-checked separately; they are neither an actual196 occurrence claim nor the theorem's proof basis.

## Connection to the retained actual orbit

From the same retained L=N+4 and L=18, the actual proof obtains N=14. The existing five-quadruple record and M1=11 select precisely the four generic prefixes. The accepted numeric196 width bound yields t>=29, so (t-8)+8=t.

iterPairs_representation transports the SAME canonical M at time t-8 forward eight ordinary steps. orbit_add aligns its time with the supplied current d. canonical_columns_agree then identifies the folded fifth coefficient with the current D5=14. The final M14 result is explicitly transported back to the original retained width N.

No actual caller premise is added. The source introduces no replacement M or new actual predecessor witness.

## Provenance and status

The Foundation source is pinned exactly. The prior NG875+17 and W1048+19 source reviews remain separate authorities; this author checker does not rerun their finite certificates.

The first generic draft omitted the OverflowCarryNormalization namespace open. The current successor adds exactly27 bytes to the source open line and27 bytes to its audit open line. Public types, proof bodies, options, and both actual files are unchanged. The original source/audit and exact inverse are retained. This was a static source review finding; no native failure is claimed.

An earlier unpublished audit-construction parser stopped at the result-side let assignment. The complete current normalized endpoint audit was reconstructed from the literal proof separator before publication. That construction history is retained.

The two cloud DATA executions produced identical complete reports and all six generated files. No host, Lean executable, native checker, provider original, workflow, or ref operation was used.

The actual private canonical transport initially named Lychrel196.orbit_add. The exact Foundation declares LychrelCertificates.orbit_add. The current source changes only that namespace token (+9 bytes), with the entire prior source preserved and an exact inverse. The public actual24 type and audit are unchanged; no native failure is claimed.
