# Reproduce the independent runtime review

The current control target is immutable core `ca6730ce5106da7b5cf28682618ba716590b0a78`; its bound contract is at `f99522b34e0ce637f77878ac694b60ca3327f33c`, and its author final is `56e3ba76d0f0dea53defb3a3ea73faa8c9ed125e`.

`reproduce.mjs` reads only the 119 exact UTF8 references in `INPUT_REFERENCES.json`, verifies complete hashes, reconstructs the saved author inputs and full actual metadata, then runs the independent checker. From a repository with those commits available, run `node reproduce.mjs`. It invokes only `git show` for those listed text paths, never a fetch or native proof process. Alternatively set `P196_REVIEW_UTF8_DIR` to a file-URL directory containing one `<git_blob>.txt` for each listed ordinary UTF8 input. Opaque cache leaves and original log bodies are not in the input manifest.

`CHECKS.json` is the complete 756-check independent result. The 500 source-author and 40 binding-author checks are attributed separately. `AUTHOR_REPRODUCTION.json` qualifies the exact returned MJS execution through in-memory FS/URL shells. No local Node/Python executable is claimed for this review session.

The initial checker and failed expectations are preserved under `reviewer_history/`, with exact corrective frames in `REVIEWER_HARNESS_CORRECTIONS.json`. All candidate source, runtime, audit and authority bytes remained unchanged.

Publication is documentary only and must be a child of the actual author final, followed by the reviewer receipt and Root review before Root alone activates the native gate.
