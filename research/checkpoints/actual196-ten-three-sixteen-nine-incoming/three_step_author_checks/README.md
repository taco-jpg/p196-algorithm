# Three-step incoming author reproduction

This package binds the actual source core 60bdecb2db9452835aebb9e00d54be2fbe907535. It extends the sealed two-step source 5cf2e2444319068c5414d9c2fbf1b388f15fdd12 without changing either previous public proof or any of the fourteen inherited private declarations.

`check_source.js` exports the pure function `checkThreeStep(I,H)`. The complete input is six ordinary immutable repository text references in `INPUT_REFERENCES.json`, the bound API file, and the commit/readback metadata included there. No original terminal, log, opaque body, accepted proof replay or finite enumeration is an input.

The function was evaluated in the authorized orchestration runtime. Its result is 175 passed, 0 failed. After publication the exact returned checker will be evaluated against the complete input again. The local Node wrapper is supplied for an authorized environment and has not been executed.

`reproduce.mjs` reads only the listed local Git objects, verifies their lengths and SHA-256/Git blob identities, loads `THREE_STEP_API_BINDINGS.json`, and compares the complete returned result against `THREE_STEP_AUTHOR_CHECKS.json`. It makes no network call or Git mutation.

The source has not been compiled. These checks establish source identity, reversible preservation and complete type structure; they do not replace Lean acceptance or independent mathematical review.
