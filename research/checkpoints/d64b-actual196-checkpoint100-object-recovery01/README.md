# Checkpoint100 exact object recovery

This inactive recovery target uses four precisely identified successful archives to recover 25 required dependency objects. It does not run Lean, a solver, an original job-log request, or any source member from an archive.

The exact member and identity input is `input.json`. It binds 25 source/object pairs, 16 required traces, nine optional traces, and 14 metadata files: 80 required members and at most 89 selected members. The four original ZIPs total exactly 23,511,331 bytes. Three A6 object sizes and six later object sizes/hashes remain unobserved until extraction; old records are never backfilled.

`extract.py` requires the independent runtime peer and Root's exact release before recording its unique intent and making any request. It allows one authenticated artifact ZIP redirect request and one fresh credential-free HTTPS storage GET per archive, with no redirects after that GET and no retries. It validates the exact ZIP digest before selecting exact member paths. Source/object/trace identities and original accepted keys are bound before an object is recorded as recovered.

`publish.py` independently binds every full output body before the first immutable-blob POST. It creates and fully reads back at most 160 bounded blobs, including its index and final manifest. It has no ref endpoint or archive-download path. Partial results and ambiguous transport outcomes remain explicit; there is no automatic resume. Original ZIP bodies remain in the new artifact, while selected source/trace/metadata bytes and complete bounded object parts receive durable blob identities.

If all 25 recoveries and preservation succeed, the already available one-object pack plus these objects establishes at most 26 of 51 required parent bodies. The other 25 remain held. Checkpoint100 compilation requires separate complete object, toolchain, source, and dependency-order binding; this workflow never authorizes it.

Limits: extraction has a 2 GiB address-space limit, 600 CPU seconds, 600 wall seconds, and one CPU affinity; publication has 2 GiB, 600 CPU seconds, 900 wall seconds, and one CPU. The job limit is 35 minutes. The exact input retains 32 MiB per member, 256 MiB total selected bytes, 32 MiB metadata, 10,000 ZIP entries per archive, and 64 MiB compressed object output.

Root must supply `root_release.json` and `reviews/independent_runtime_review.json`, freshly bind artifact availability and the unique literal branch, and perform any activation. All current files are inert. Root's new release may authorize immutable blob publication in the separate publisher; the extraction input itself prohibits Git mutation.
