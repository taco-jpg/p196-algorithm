# RIGHT6 unchanged Data diagnostic: failed

Run 51638180000, job 159613990100, commit 2bdff9a4e572141da85907aacf5687a149bcc4af selected only the unchanged Data module with its existing dependencies. The official verification step failed after 468.619379432 seconds. No Data object or official replay was produced.

The actual compiler diagnostic is:

```text
P196/NeutralNineRightWidthSix/Data.lean:43:4: (kernel) deep recursion detected
INTERNAL PANIC: out of memory
Lean exited with code 1
```

Line 43 is the existing 15,610-row roots literal declaration, before roots_generated. This is a failed representation/resource attempt, not a RIGHT6 theorem result. The source remains 69a82a94c24116bb771de5f3c7576f6071e9c515d67e57c045a866aa88ced6c1. The original full 493-module attempt and its truncated diagnostic remain historical; this later run supplies the explicit Data diagnostic.

Artifact 17790031546 was downloaded once and independently checked: 572,368 ZIP bytes, SHA-256 8e808d68cc4ff1cce8e0f69338be6343a55a878a9e09f2fcf0c9ef69f62fab4d, 121 members, all 110 source pins. The full original verification.json remains inside that archive with SHA-256 834d1b6d980d17ff2e0059f31a11d18e729b4bebdf9d389391bba77e8ef73798. Its complete bytes are preserved locally and in the recovery queue; no truncated API copy is used as the report.

The existing 15,610-root exploratory query was not repeated. No compiler, checker, query, policy change, source patch, or new acceptance is performed by this evidence intake. The separate queued Entering/Leaving gate owns the next serialized slot while the root author prepares any literal-representation repair. P196 remains unresolved.
