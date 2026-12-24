# Verified actual-196 delta-one B clock

Status: VERIFIED for the exact theorem below. The decimal 196 conjecture remains unresolved.

## Mathematical statement

The accepted declaration is `P196Research70.BDeltaOneClockResidue.actual196_delta_one_clock_mod_six`.

It retains the original researcher13 premises: `t > 0`; a canonical digit function `d` for `orbit 196 t` with width `2*m+9`; the B11 prefix `wordPrefix (columnSum d (2*m+9)) (m+4) = ZeroGapB.target m 11`; full terminal carry one; 和 a palindrome at `orbit 196 (t+1)`. Its conclusion is exactly `t % 6 = 5`. No extra lower bound on `m`, first-hit assumption, or canonical-middle assumption is introduced.

## Proof

Researcher13's accepted exact-value theorem supplies

\[
\operatorname{orbit}(196,t)=(66\cdot10^{m+2}+55)(10^{m+5}+1).
\]

Since every power of ten is one modulo nine, this value is eight modulo nine. The established ordinary-orbit residue identity gives

\[
\operatorname{orbit}(196,t)\equiv 196\cdot 2^t\pmod 9.
\]

The existing modular-power theorem reduces the exponent modulo six. The six values of `196 * 2^r` modulo nine, for `r = 0,1,2,3,4,5`, are respectively `7,5,1,2,4,8`. Thus the residue eight forces `t % 6 = 5`. Lean verifies the six-case table with ordinary `decide`; no native decision bypass is used.

This restricts the possible time of the stated B configuration. It does not prove that the configuration is unreachable, exclude the surviving B family, or resolve `Decimal196Conjecture`.

## Actual verification

- Source commit: `5c91efaa8a89c92c6259fc3d3906b508b424cdac`.
- Actual run: `51667924997`, attempt `1`; job `159712853060`.
- Toolchain: Lean `4.19.0`.
- Fresh strict compilation: exit zero.
- Official replay of the SAME emitted object: exit zero.
- Separate imported `#print axioms` audit: exit zero.
- Actual axiom list: `[propext, Classical.choice, Quot.sound]`.
- Exact source SHA256: `f6a68fb67ea8d487ec4e8062df9b20a859440780b0f53ff71439b1503cd19bdf` (1,971 bytes).
- Exact object SHA256: `723d154477246b5f25daf4ab5764d501830d2ebe8480fa8dfb94114191f23c7e` (63,640 bytes), unchanged through replay 和 audit.
- Original gate receipt SHA256: `ef267b5acca03d1997c262990f36c0e0a7a71fa6233ec9117859d4e28603b689` (176,340 bytes).
- Original artifact ZIP SHA256: `1261ce1dc188936ecfc1f32ca251da10d74dd417496c2ac4be5e72662fb495c4` (6,962,650 bytes, 96 files).

The imported harness checks axioms. Intended statement preservation is established by the exact unchanged source; an extra expected-type example is not claimed. The receipt contains all actual commands, resource bounds, logs, source/object pins 和 dependency provenance.

All 241 pre-existing dependency-file bindings remained unchanged. A confirmed exact-cache miss required fresh recovery of three unchanged established modules: Arithmetic, PairWeights 和 ExactModulo99Periods.Main. Their nine stages passed, with 40 original declarations audited 和 no new mathematical credit. TemporalResidues reused its original accepted object with zero new stages. Original 78 dependencies 和 the two accepted R13 components were not recompiled or replayed. The complete job used 12 sequential native stages, including the three stages for the single new theorem.

The first workflow run `51667256112` at `98cf45c67e8b52f0ba2dcfea8c55ca08088b05bb` failed before job creation because the frozen YAML used `runner.temp` in job-level environment configuration. Its actual empty jobs/artifacts records, source/docs diagnosis, exact context repair 和 review remain in ancestry. No Lean proof ran in that failed workflow. The successful source contains no mathematical change from the original `f6a68fb6` draft.

Canonical project integration remains separate from this exact scoped acceptance.
