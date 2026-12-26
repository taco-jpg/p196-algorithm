# Reproduce saved static source checks

Run `node reproduce_source.js` within this directory. The program reads only the saved UTF-8 input bundle and performs the 76 recorded text/API/provenance checks. It does not run Lean, GitHub, original endpoints, intake or the scalar diagnostic.

`check_new_scalars.js` preserves the separately executed two-new-lemma diagnostic program. Its one recorded result is NEW_SCALAR_DIAGNOSTICS.json (456 assignments, six antecedents, zero failures). No donor census or accepted proof was rerun.
