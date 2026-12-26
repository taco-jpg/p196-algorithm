# Pure DATA reproduction

Read the exact complete text files listed in DATA_INPUT_BINDINGS.json into a plain object keyed by current packet-relative path. Supply the complete rows array from SOURCE_MANIFEST.json, adding that manifest's own known row only if it is included in the supplied text object.

Evaluate AUTHOR_DATA_CHECKER.js as ordinary JavaScript to obtain an object with check({files, rows}). It reads only the supplied text strings and row records. It does not execute Lean source, any project helper/controller, a finite model, network calls or native processes.

The copied historical 121-body row map is checked against the current retained rows. Previously authenticated historical source bodies may be reused by exact byte/hash identity; no fresh read or execution is claimed merely from their presence in the row map. DATA_INPUT_BINDINGS distinguishes current complete texts from inherited row-only reuse.

The returned named predicates and count are author DATA checks, not independent source approval or proof compilation.
