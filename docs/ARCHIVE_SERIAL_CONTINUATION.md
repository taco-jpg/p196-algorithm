# Guarded serial archive continuation

This controller is isolated from the frozen organization candidate and from `main`.
Its proof contract remains `f0226331937874c910faa84d6bf48c4f426e94a3`, including the
original archive, dependency closure, toolchain, verifier, kernel replay and axiom
policy. No archived Lean source or original canonical configuration is edited.

## Current scheduling boundary

The pending `verify-archives.yml` run **51566867541**, at
`dd106cd8c8873e38494b5f844541bc37a31ba803`, reserves all 31 packages, including its
future matrix. The ongoing original matrix is **51531667591**; the separate
K8C010 pilot is **51550064585**. While a pending or active whole-matrix continuation
covers the packages, this controller schedules **zero new builds**.

Pushes to this controller branch run software tests, collect a live scheduling
snapshot and validate existing receipts. They never start Lean. A later explicit
`workflow_dispatch` with `execute: true` can attempt only completed failures that
are absent from all observed running, queued, waiting, requested or pending archive
continuations. All pages of run/job metadata are read. Unknown archive controllers
reserve the full package set; incomplete metadata fails closed.

The nine existing package passes (K7C000, 001, 002, 003, 007, 008, 013, 016 and 018)
and K8C010 are excluded from retries. At most two retry jobs run concurrently.
Eligibility is checked again for each job and immediately before launching the
unchanged canonical verifier. This is a live scheduling check, not an atomic lock
against unrelated future workflows. No running workflow is cancelled.

## Exact serial execution profile

The controller reuses `tools/archive_serial_profile.py` without modification from
`ac055af4e973c7c40e37960a1ad1b89a0d45e928`. Its only execution adjustment is the
separate staged Lake profile `weakLeanArgs = ["-DElab.async=false"]`, applied only
to `lake build` in that selected package's staged project. Other commands, kernel
replay and axiom checks retain their original invocation and acceptance criteria.
The existing 16 GiB address-space cap, one replay worker and original timeout remain.

The successful K7C003 run **51557017437** and independently validated collector
**51565707930** provide the existing control evidence. A profile alone is never a
proof receipt. Every future attempt retains its exact preparation, original source
and configuration hashes, profile invocations, canonical report, log and receipt,
including failures. Existing matching progress can be reused only under the original
input fingerprint; source bytes are checked before and after an attempt.

## Receipt selection and complete acceptance

The collector preserves the original matrix and failed pilot outcomes, the later
pilot when available, the successful K7C003 recovery, and any actual retries. It
does not feed both a failed original receipt and a recovered receipt for the same
package directly into the original aggregator: that would create an invalid
duplicate. Instead, every candidate pass is independently checked by that same
original aggregator in isolation. Failed, invalid and duplicate outcomes remain
in retained history; one canonically validated receipt per package is selected.

The unchanged original aggregator then checks the selected union. Missing packages
keep its exit code nonzero and its status `failed`; the collection workflow retains
that incomplete outcome without relabeling it as archive acceptance. Successful
software tests or artifact collection do not mean all 34,867 archived Lean modules
and 62 final endpoints have passed. Only the original complete-coverage aggregate
can establish that claim.
