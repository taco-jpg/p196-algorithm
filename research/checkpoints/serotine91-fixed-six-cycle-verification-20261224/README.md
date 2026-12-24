# Fixed six-column cycle obstruction: isolated verification packet

Status: INACTIVE COMPLETE PACKET FOR INDEPENDENT CONTROLLER REVIEW.
The mathematical source is complete and remains UNCOMPILED. This checkpoint
does not activate a branch or launch any native process.

## Fixed target

P196.Direct196Nongrowth.NeighborSixFixedCycleObstruction

Exactly four endpoints:
- no_cycle_fragment
- no_entry_fragment
- no_saved_cycle_lift
- no_saved_entry_lift

Source and audit are copied byte-for-byte from
964f976378153afa540226eeeec0edcb69bde850,
research/checkpoints/serotine91-fixed-five-cycle-six-lift-20261224.
The source is4723 bytes with SHA256
1d1352b5659a8004496474e75b2de610dc54adfa05709311d0e10fa8db8f7746.
The interleaved full-type audit is3080 bytes with SHA256
ff457b69000adeeaea208fbf0317401a6a486c4862927568d5d82233fab0b94b.

Root and support_witness_lean independently reviewed the source, full types,
same-state bindings, exact saved path lists, and local-model scope. The
controller in this checkpoint still requires independent review.

## Mathematical scope

The four statements exclude two explicitly fixed lifted three-edge fragments
and the two saved21-edge itineraries containing them. They do not exclude
alternative paths, alternative cycles, the concentrated roots in general,
or any actual ordinary-number orbit. No conclusion resolving P196 is claimed.

No new graph queries, orbit computations, mathematical source edits,
or proof-performance changes are included in this packet.

## Original accepted modules and exact closure

Three old modules are copied with their original source/object/trace identities
and canonical acceptance keys:

- P196.Foundations.LychrelDigitSums, from the original73 packet/full92af report;
- P196.Agent104P620Witness.PrefixInverse, from the original accepted A6 archive;
- P196.Agent104P620Witness.PrefixCertificate, from that same A6 archive.

The new source imports only PrefixInverse and PrefixCertificate, each of which
imports Std. Therefore its reachable project closure contains exactly3 modules:
the new target and those two generic imports. The staged project set contains4
modules because the original Foundation is retained as provenance only.
The driver explicitly checks both sets. Foundation is not represented as a
direct or reachable import of the new theorem source.

No old compilation, replay, reconstruction, or manufactured acceptance ledger
is permitted. The A6 restore function and original73 transport are byte-identical
to the reviewed62196794417bbcc821b15b5faa16d9489264697f controller.

## Three native stages and unchanged runtime

Only the one new target executes:
1. Strict Lean4.19 compilation with warningAsError and one thread.
2. The unchanged official checker replays that exact emitted object.
3. The frozen imported audit checks all four full intended types and axioms.

Successful completion uses exactly3 new native processes and0 old native
processes. Compiler/checker/runtime pins, per-stage8GiB memory and1200-second
CPU/wall limits, stage helper, source policy, and runtime hydrator are unchanged.
No extra mathematical dependency is introduced by the earlier controls packet.

The source, object, audit, every receipt/log, and copied old objects are
hash-bound throughout all stages. Failures remain failures. The inherited
publisher preserves preparation failures, partial stage evidence, and all
actual outcomes on the assigned research branch.

## Branch and evidence boundaries

Assigned branch:
research/serotine91-fixed-six-cycle-verify-20261224

Workflow:
.github/workflows/serotine91-fixed-six-cycle.yml

Permanent evidence root:
reports/research/Serotine91FixedSixCycleObstruction

The workflow has an exact branch and path trigger, copies the original A6
archive and accepted runtime, and publishes only its run evidence. Main is
not changed. Root is the sole branch activation owner.

## Structural delta

controller_delta.json records every exact driver/preparer/publisher replacement
against62196794. The old three-target scope is narrowed to one target, its
PortCycles-specific repair guard is removed, and the frozen source/audit pins
are replaced by the independently reviewed964f source. The reachable/staged
closure distinction is explicit. All ten other preparer functions, including
the8846-byte A6 restoration function, are unchanged.

The native compilation/replay/audit block is byte-identical to the baseline.
The source and its four imported full types are unchanged. The full computational
provenance stays remotely available at964f and is not consumed as a Lean axiom.
