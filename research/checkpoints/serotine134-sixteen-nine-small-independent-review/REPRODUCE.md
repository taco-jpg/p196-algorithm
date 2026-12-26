# Reproduce this static source/API review

Run `node reproduce.js` inside this review directory. The program reads only the saved local UTF-8 review files, verifies the copied immutable inputs and compares the result with COMBINED_REVIEW.json. It does not run Lean, fetch a repository resource, read an original artifact, invoke an intake or enumerate scalar assignments.
