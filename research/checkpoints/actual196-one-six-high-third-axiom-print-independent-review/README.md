# Exact diagnostic adapter review

The current source and imported audit each append the same 224-byte suffix containing the two fully qualified `#print axioms` commands. Their entire original 8,698-byte and 980-byte prefixes remain literal. All 14 declarations, both imported examples, four complete type maps, and the six/seven argument vectors are unchanged.

This independent review passes 66 fresh checks and records six findings. The prior whole mathematical review at `5fcbb6ba3c90d554f59af21fddeb9a0d251a9cd4`, sealed at `ace467d149c0a4b438f077b37d015d724a71da17`, is explicitly inherited by exact equality. Its 130 checks and the adapter author's eight checks remain separately attributed.

The existing strict native implementation checks compile and audit axiom sets. This adapter supplies those diagnostics to both files without weakening the runtime. No Lean/native execution or observed axiom set is claimed.

INPUTS.json names 13 complete ordinary text references totaling 272,188 bytes. Supply those already authorized references under their manifest keys, then run `node reproduce.mjs INPUTS.json COMPLETE_INPUT_DIRECTORY` in an authorized JavaScript environment. The checker has no network, native process, original or opaque input, census, workflow or ref operation. The returned adapter executes the exact exported checker using complete supplied strings.
