# Static review of the peer69 controller repair

**Result: the proposed controller contains exactly the two declared
changes. No problem was found in this limited repair.** Neither controller
was executed. No Lean/checker invocation, proof acceptance, dependency
reverification, or GitHub mutation occurred.

The supplied diagnostic identifies original commit
`d96c94c927f59d5e80d22f10a596987ef389aa7b`, run `51663577542`, 和 job
`159698481442`. This review inspected the local controller, patch,
diagnostic, compile receipt, 和 stdout artifacts; it did not revalidate
the complete remote artifact or accepted mathematics.

## Observed failure

The recorded Lean 4.19.0 invocation includes `-M8192`. It exited with code
1 in approximately 0.345 seconds. Its complete 175-byte stdout reports:

```text
<input>:1:0: error: invalid -D parameter, unknown configuration option 'max_memory'
```

The stdout byte count 和 SHA256 match `compile.json`. This is the recorded
unsupported memory-option/configuration failure before target elaboration;
there is no source-theorem diagnostic or produced-object receipt. The
controller raises on this failed compile before executing the subsequent
replay or audit. Removing `-M8192` addresses this observed failure.

## Exact diff

A byte-level reconstruction of the proposal from the original using only
the following two substitutions matches the proposed file exactly:

1. Remove the single `'-M8192',` entry from `FLAGS`.
2. Change the audit command from `lean *FLAGS audit` to
   `lean *FLAGS -R audits audit`.

The supplied unified patch matches the independently generated unified
diff exactly, including both hunks. Both Python files parse successfully
as Python source; neither was imported or executed.

## Retained controls 和 pins

All other controller bytes remain unchanged, including:

- `RLIMIT_AS` soft 和 hard limits of `8*1024**3 = 8589934592` bytes, applied
  in `preexec_fn` to every native stage. Removing the unsupported Lean
  option does not remove this existing 8 GiB address-space limit.
- A 64 MiB stack limit, 1200-second CPU limit, 1200-second wall timeout,
  one-CPU affinity, `-j1`, 和 `LEAN_NUM_THREADS=1`.
- Strict flags `-DwarningAsError=true`, `-DautoImplicit=false`,
  `-DElab.async=false`, 和 the existing `-s65536` setting.
- All pin acquisition 和 enforcement from `preflight_inputs`, including
  `SOURCE_HASHES`, `TOOLCHAIN`, `CACHE_KEY`, the dependency receipt bindings,
  source/object/trace hashes, 和 the original axiom allowlist `ALLOWED`.
- The official checker source commit
  `e11f65c651edd58d68ba260015d2bfde5102cd7f`, tracked-source equality,
  binary hash/size equality, cache identity, 和 Lean binary freezing.
- Frozen-input checks before 和 after stages; the shared module-object
  root; exact-object replay; imported endpoint audits; 和 object-hash
  equality across replay/audit.

These are preservation findings about the two-file diff. The underlying
dependency artifacts 和 external pin values were not independently
re-audited. The proposal changes no pin-loading or pin-enforcement logic.

## Separate preventive audit-root change

The audit file is created under `work/audits`, while every stage retains
`work/sources` as its working directory. Adding `-R str(audits)` explicitly
makes the generated audit input a member of its intended root. It leaves
`LEAN_PATH`, the module-object root, compile command root, checker command,
generated audit contents, 和 object checks unchanged.

This is prevention of the reported known outside-root risk. The provided
peer69 execution never reached its audit stage, so it is **not an observed
peer69 audit failure**. The separate researcher94 precedent mentioned in
the diagnostic was not independently re-investigated in this review.

## Exact reviewed identities

| Artifact | SHA256 |
| --- | --- |
| Original controller | `843973b4cfe2e418e6d4ce02fb42bcfcab3feada4c925548e51549d4b7a76678` |
| Proposed controller | `15c75a440795fd45c3e421528fb60ac181526498b84bc54dc72e03a373202934` |
| Proposed patch | `8fe5962342490e90555590282cbf1d437b324ecec4751bd291c5737dcdac27a8` |
| Compile receipt | `b050e7effd03d1826da0bb4cd91b3215167becfdcde06b824305b18ce32e8caa` |
| Compile stdout | `a7be0269c78d5d3e1f2afd7fdac2d6d010782330f98a27cb1be202335ceaf31d` |

The diagnostic's original-controller, proposed-controller, 和 patch hashes
all match the inspected bytes. The proposal remains unexecuted; this
review establishes no new accepted theorem or successful native gate.
