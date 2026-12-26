# V5 fixed-nine forward profile

Status: SOURCE_ONLY_UNCOMPILED_UNREPLAYED

The new original endpoint caps_phase20_low_twelve_five_nine_forward retains LOW/N12, V5, width>=12, Q20[11]=9 and Q36[4]=15. It derives Q27[6]=2, selects Q31.take8=[8,10,10,9,13,1,9,8], and gives the actual phase36 seventh coefficient as 4*H31(8)+2*H33(7)+H35(7).

All three carries are zero exactly when Q36[6]=0. The zero value itself is not asserted by this packet.

The same-row phase22 physical-nine implication and every actual inward-carry index are retained. The shorter phase27 crop uses its own actual inlet. All17 finite lemmas use only kernel decision; no native_decide, sorry, admit or added axiom occurs in the source.

Formula diagnostics:107 assignments,0 counterexamples. Lean invocations:0. Object files:0. Axiom audits:0. Official acceptance:0. Source/API peer: PASS, 282e6e99c3ea5b4ef77c631716942e4dc6804b3b; complete comparison ba75f733a1affceae5f1d338064f2656e08b234c. Source-only review; all three modules remain NOT_INVOKED.

The complete types, bodies, called APIs, exact history and formula records are in the sibling metadata. No old census, successful proof, original archive or artifact acquisition was repeated.
