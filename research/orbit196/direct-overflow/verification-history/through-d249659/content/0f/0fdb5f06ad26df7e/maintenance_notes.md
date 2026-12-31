# Exact-parent maintenance intake notes

This is a static source review, not a maintenance run. Parent: 2070efd879970cd4e04887d9aef4466422bb8532. No native proof, provider restoration, ref or dispatch action is performed.

## Exact inputs

- AGENTS.md: bd0ce474163f7af4d4e9cbe860df49f4405a1616.
- tools/research_catalog.py: ca216b91f58b2c4a30a4609466ffee38591aecf0.
- tools/verify.py: 10fbd2b28ebef21370adac7f9a18f0a91632b5d3.
- tools/audit_checkpoints.py: bea83026fbe4b9b1cf39dbc0c969913236825436.
- tools/audit_preservation.py: fc2a41fb27c131aa281f14ef620837d1839575b4.
- tools/check_references.py: d4a341d6c57057fe3f8eb6cef1068bfc26e58227.
- tools/check_documentation_language.py: 266db6627979fdf05ccac445865e617753b87cfa.
- Existing verify workflow: a7dd5effd872c2d371c2b83a18d61e586a549692.

## Supported archival transport

Keep the four Lean source/audit files as .lean.txt repository leaves, mapping their unchanged bytes into .lean paths only in the later owned native workspace. Preserve the original custom payload_manifest.json as reference/v1_payload_manifest.json.txt. A new recognized transport manifest may use:

    {"schema":1,"entries":[{"path":"research/checkpoints/direct196-5c8c/root113-hosted-pair/sources/P196/Direct196Overflow/BTwoFourteenTwelveSixReturn.lean.txt","bytes":13296,"sha256":"18b59fabbf3278cf59d924d0f123720375fa58603e813d726eaebb22f7d30522","git_blob_sha1":"7dd73de081bf608591a00154b26892dc5bf5a8b7","staged_relative_path":"sources/P196/Direct196Overflow/BTwoFourteenTwelveSixReturn.lean"}]}

The actual successor prefix must be used. Every entry resolves against repository ROOT because the existing checker passes role="transported-file". It is not relative to the manifest directory. Entries are nonempty and distinct; paths must be normalized safe relative POSIX paths. bytes must be a nonnegative integer excluding bool, sha25664 lowercase hex, git_blob_sha140 lowercase hex. Additional metadata is ignored by the existing handler: a separate exact stage mapper must validate staged_relative_path and any original_referenced_files. Do not activate the unrelated additive-evidence-and-guarded-status-update mode. Omit the transport manifest from its own entries; policy/recipe pins bind it separately. No self-cycle or audit-tool change is needed.

## Import the output list

In the complete checkout, import the actual module:

    sys.path.insert(0, str(root / "tools"))
    import research_catalog
    outputs = tuple(research_catalog.OUTPUTS)

The exact module currently declares14 outputs and imports sibling lean_source, source_coverage and check_documentation_language. Do not copy its output list into a new helper. Do not claim a sparse checkout satisfies catalog or whole-repository checks.

## Historical commit availability

Use a full-tree shallow checkout with the exact parent available (depth2 for the single-parent proposal), then the existing verify workflow's immutable fetch set plus validated source_manifest.json fields:

    4d4dd7f7a6b7310187c28fd19a79ecd81b584b27
    ac6c154bdc8d5c9a4dafc08ffba9e34579f28476
    39e7ef50f24e0034472ea72c41fae81991c9eba7
    3f9c7b11fd03445bef34094afc33fdd6512778e1
    8f7276c5772cedfd5fdc7e7c0b9b9198bd08eaa7
    9ff57c54751da220f1d2b1bac9e7774ccca7d0e6
    c479ac69d22ef7313c70b64769ce94ab1021c59f
    e879d8e8ca113534f8f0ad56649d1719d42c3b74
    ea713112f7766907e748751b1c599da42edd0c15
    f53d96cfc8711d27bf2c3088667bcd0af26a66ed

For each source_manifest.json, accept only a40-hex verified_source_commit or source_commit, and fetch exactly that immutable revision using git fetch --no-tags --depth=1 origin <commit>. A missing historical path/digest remains a real failure; do not substitute current bytes. Checkpoint audit may read historical ZIP members but runs no proof under its normal --check route. The special2e2c3125 preservation-ledger branch uses its literal retained local history copy and does not itself require that revision.

## Meaningful maintenance route

Keep diagnostics outside the checkout. Run the unchanged tools; capture every command, exit and complete raw log:

    python3 -B -m unittest discover -s tools -p 'test_*.py'
    python3 -B tools/research_catalog.py --write
    python3 -B tools/research_catalog.py --check
    python3 -B tools/check_references.py --check
    python3 -B tools/audit_checkpoints.py --check
    python3 -B tools/audit_preservation.py --check
    python3 -B tools/check_documentation_language.py --check
    python3 -B tools/verify.py --changed 2070efd879970cd4e04887d9aef4466422bb8532

Before the last command, require no active Lean/registry/verification-input changes, a readable exact base, and unchanged verifier bytes. Plain --changed selects zero build modules and zero audit projects for the archival-only delta, so no Lake, compiler or checker is called. DO NOT add --report-json: the existing verifier executes lake env lean --version before its empty-target branch when that option is present. Preserve stdout and exit in an external receipt instead; check actual zero counts. No full verification may be silently triggered in this no-native maintenance lane.

## Generated changes and publication

Use imported OUTPUTS to collect every generated body and its byte/SHA256/Git identity. Preserve git status --porcelain=v1 -z and git diff --binary --full-index. A tracked diff alone omits untracked files, so export their actual bodies/pins separately and reject any unexpected path. Record deletions explicitly. Preserve exact command failures even if a later export succeeds. The job must never git add, apply, commit, push, reset, or silently refresh preserved hashes.

Any dirty generated output stops the native job. Root reviews the exact delta and reseals the activation tree/policy; a fresh successful maintenance result is needed for that selected tree. Later main adoption requires reconciliation against the actual current main, the same maintenance gates and meaningful changed verification. A branch result cannot stand in for a different integration tree.

## Job-log evidence

The available github_fetch_workflow_job_logs({repo_full_name,job_id}) returns structuredContent.content after following GitHub's temporary redirect. Its schema declares no byte/line limit, range or truncation indicator. An earlier37,635-byte/488-line complete log was reported by Env; this reviewer did not independently fetch it. New authorized new-target raw objects and evidence can be emitted in bounded Base64 frames with artifact identity, part count/index, raw length/SHA256/Git and a terminal frame. Reject missing, duplicate, reordered, malformed or truncated frames. Do not export tokens, provider or runtime binaries. Preserve timestamped original log bytes separately from the exact decoded payload.
