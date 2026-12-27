# Sixteen-row finite-centre pump source

Status: **SOURCE_ONLY_UNCOMPILED**.

This source attaches three complete public pump propositions to the exact data at ac1b35fda7b9937a5c07e00eb2ab24273cc44dc2. The inherited pump_data.json, expansion algorithm and original computational receipt remain unchanged.

The supplied path consists of a 41-column prefix, a 32-column closed cycle and a 12-column exit. The prefix emits two 11s followed by 39 zeroes. Repeating the cycle k times and following the exit gives [11,11] followed by 51+32*k zeroes. The complete sixteen-state vector is identical before and after every cycle.

The oldest centre [7,7] maps to [14,14], then follows the retained fifteen-row centre cascade to [11,11,11,0,11,11,11]. The common cut is m+2; the oldest true midpoint is m+3. No empty-centre terminal condition is imposed at the earlier cut.

The guarded theorem retains the same explicit prefix before the pumped tail. Its seventeen triples include the current row and all sixteen older rows. The new oldest triple is [2,8,12], with base-19 code 7745. The authenticated parent packet supplies its rank-zero tree traversal. The new Lean source authors the exact lookup proposition; the source checker validates coordinates, codes and saved traversal endpoints without claiming an independent full-tree traversal.

Only generic BOddGapElevenNinePump is imported. Run, checkedRun, decodeState and the original centreRows are reused. This module explicitly decodes sixteen rows. Three private proof wrappers are byte-preserved from the selected fifteen-row source. Their bodies also match NinePump apart from one final separator newline in the extraction. The qualified full-audit convention from 3af8a502 is retained.

The bounded checker passes 1,715 checks, including all 1,360 supplied original Transition/emit points, every complete source array, every centre-cascade row and all three complete public/audit types. It repeats no graph search. The authoring function and exact templates are included.

The new source and full audit remain uncompiled. Universal ordinary realization, actual196 membership, arbitrary-path coverage, native acceptance and current-controller expansion are not claimed. The separate generic ordinary adapter and the exact base numerical witness are outside this source packet.
