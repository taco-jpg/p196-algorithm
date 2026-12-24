# Finite continuation declaration diagnostic

This checkpoint preserves the actual first-compilation out-of-memory failure at `20cddd0ebc9c183c83988c0d0e63f1ba525ee497`, run `51687609929`. The retained raw log contains only `INTERNAL PANIC: out of memory`; it does not identify a declaration. No object, replay, imported audit, anchor result, or endpoint was accepted.

The diagnostic source preserves every original proof body and every saved literal. Removing the four recorded options, 218 named `#check` markers, and final marker reconstructs the failed 855,090-byte R1 source exactly. It does not generate orbit rows, reprove any earlier orbit segment, change public definitions or statements, or split the module.

The existing finite proof packet, both intended-type audits, all import transports, the source policy, runtime, and native stage helper remain unchanged. The usual two-module acceptance driver is invoked only with `--prepare-only`. One separate diagnostic compilation then runs the instrumented source. No replay or audit is called, and the diagnostic publisher always reports empty accepted-module and accepted-endpoint arrays.

The diagnostic sets `Elab.async false` to make declaration progression synchronous, enables the supported immediate profiler at zero threshold, and disables stderr capture. Ordinary Lean snapshot messages still use C buffered output; GNU `stdbuf -o0 -e0` explicitly selects unbuffered stdout/stderr before executing the pinned compiler. The utility and discovered preload-library identities are recorded. Official v4.19 source and coreutils v9.4 evidence is listed in `diagnostic.json`. The Firefox profile export is intentionally unused because it waits for the final frontend state.

All compilation limits remain unchanged: 8 GiB address space, 1,200-second CPU and wall limits, one Lean worker and one CPU affinity. Source policy remains unchanged. A successful diagnostic compilation still grants zero proof credit. A failing run preserves raw output, its actual receipt, observed marker order, exact original/instrumented source, original dependency evidence, and any unaccepted object. The next mathematical repair must be justified by those observations.

## Resumption

The proof-producing source remains R1 at `c4468df5a3ef46a5f440c76d70322785460bc944`; the two original failures remain ancestors. The six-stage acceptance workflow can be restored from `0c8d3f191abb43fbf399a8d0d20e18bf938b68a2` after a measured repair is reviewed. Do not treat these diagnostic messages, private helper elaborations, or a diagnostic object as accepted mathematical results. Root alone owns branch activation.
