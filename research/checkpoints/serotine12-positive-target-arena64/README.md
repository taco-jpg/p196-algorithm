# Allocator reservation repair packet

Status: `STATIC_PREPARATION_PASSED_NOT_EXECUTED`. A fresh root-owned repair lease is required before execution. The original slot `030` ended with failure; its allocation is not reused by this packet.

The explicit child environment addition is `MIMALLOC_ARENA_RESERVE=64M`. In the pinned mimalloc 2.2.3 parser, this stores `65536` internal KiB 和 yields `67108864` bytes: 64 binary MiB. The bundled header 和 retained binary disassembly support that conversion. The environment, receipt field, 和 plan validation use the identical mapping.

## Preserved proof scope

Exactly five frozen positive-target modules, eleven endpoints, 和 120 accepted source/object pairs remain in the plan. The resource limits remain 2 GiB virtual address space, one CPU, one Lean thread, 1,200 seconds per stage, 和 3,600 seconds for the complete sequence. The Lean runtime, official checker, strict compile arguments, same-object replay, imported endpoint inventory, canonical axiom parser, 和 permitted axiom set remain unchanged.

The direct controller still hashes every P196 source/object 和 pinned control/runtime file before each module 和 stage. It stops at the first failure, preserves logs 和 the verified prefix, 和 quarantines any unaccepted current object. The fresh output directory must not already exist. Accepted dependencies are linked byte-for-byte; their permissions remain unchanged.

`PositiveTargetLocalControl`, the later six-module MiddleArrival gate, FullSeamExtraction, 和 EighteenCharged remain outside this plan. Native commands, compiler version probes, accepted-dependency compilation/replay, 和 controller imports during preparation: **0**.

## Observed failure 和 diagnosis limits

The original receipt records the first strict compiler exiting `-11` after `0.62096113699954` seconds with an empty log. It records cumulative child maximum RSS `156608` KiB. It produced zero accepted target objects, replays, or audits.

The retained static diagnosis adds object file sizes, shared-library span, 和 the default 1 GiB arena reservation. That total exceeds the 2 GiB address-space cap by `94586752` bytes. This is static accounting, not an observed process memory map or RSS measurement. The diagnosis remains `INFERENCE_NOT_CONFIRMED`; the proposed allocator setting has not been runtime-tested by this preparation.

## Frozen files 和 evidence

`controller.patch` gives the entire controller change: one allocator constant, the child environment addition, a receipt field, a matching plan check, 和 the fresh-lease docstring. `prepare_arena64.py` performed text/AST/hash validation only 和 exited zero. It checked all 120 accepted pairs, five source/snapshot pairs, eighteen original controls/runtime files, 和 thirteen repair evidence files.

`plan.json` binds the original controller/plan, failed-run receipt, empty failure log, option evidence, revised controller, 和 preparation script. `planned_commands.json` contains exact future commands with explicit CPU/lease placeholders; it grants no launch authority. `receipt_contract.json` records the unchanged acceptance schema for a later dependency consumer. `preparation_receipt.json` records the actual static checks. P196 remains unresolved.
