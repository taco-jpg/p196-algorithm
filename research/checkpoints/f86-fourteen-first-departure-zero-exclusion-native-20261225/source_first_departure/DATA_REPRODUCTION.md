# Pure DATA reproduction

Read every exact path listed by AUTHOR_DATA_INPUTS.json as a complete UTF-8 string. Read AUTHOR_DATA_CHECKER.js and DATA_HASH_HELPERS.js exactly. Evaluate only the two JavaScript DATA files; obtain H = {fingerprint, canon} from the hash helper and call verifyFirstDeparturePacket(files,H). The expected complete report is AUTHOR_DATA_CHECKS.json, with 1,067 checks and an empty failed array.

This recipe does not run Lean, a controller, a runtime restoration helper, a model, or an original endpoint. Source-only checks bind text and provenance; compilation and independent mathematical review remain separate requirements. The initial author-only admission status-selector error and its full failed report are preserved under author_history/.
