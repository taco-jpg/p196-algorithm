# Measured native-site repair: ThreeElevenFifteenSixOlderIncoming

Author: verification_route. This is source-level repair reasoning; no compiler, native replay, imported audit, or acceptance is claimed.

## Measured evidence

The authenticated ordinary compile diagnostic from run 52207162352, job 161442230052, attempt 1 reports five unused private hX binders and one failed omega goal at the nongrowing lowOne proof. The diagnostic contains six errors and no timeout. Root reports zero admissions and eight unattempted suffix modules. The original endpoint remains under root custody and was not queried here.

## Five private binder edits

The five private declarations nongrowing_second, nongrowing_third, nongrowing_fourth, growing_second, and growing_third retain their Nat upper-bound premises, argument order, conclusions, and complete proof bodies. Only the unused binder names hX become _hX. All positional callers are unchanged. The used hX in growing_fourth remains literal.

## Exact local carry proof

The existing branch has first.1 : e 0 = 1 and zeroCarry : carry e 0 = 0. The authenticated Foundation definition is:

```lean
def carry (q : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => (q i + carry q i) / 10
```

Consequently carry e 1 definitionally reduces to (e 0 + carry e 0) / 10. The selected proof changes to that expression, substitutes the two existing equalities, and supplies the closed Nat proof of (1 + 0) / 10 = 0 with ordinary decide. This replaces the failed symbolic omega call without adding a premise, relying on an external computation, or changing any carry port.

The growing lowOne proof is unchanged. All seven private proof bodies, all three data predicates, both complete trailing public declarations, and every public signature remain literal. No heartbeat or linter option changes.

## Conservation and scope

Exactly six spans change, adding 26 UTF-8 bytes. Removing those spans from both versions leaves the same 13,289 bytes. The complete inverse restores the 13,415-byte measured source. The unchanged audit checks full8, full12, and full5 interfaces, for 25 explicit inputs.

The minimal source context contains the same three original dependency records plus the repaired module, with four project edges. The current nine-target inventory and all thirteen interface records remain preserved. Its eight other complete source/audit records are embedded unchanged in conservation. A prospective first-source pin substitution is recorded without selecting an inventory, READY, controller, or candidate. The original229 restoration and global331 admission scope are unchanged.

## Validation boundary

The 61 executed author checks verify exact identities, bounded source changes, inverse, source/audit interfaces, the carry-definition binding, original context, and conserved suffix records. Six source/API assessments are author judgments. BP separately corroborated only the carry definitional change and closed proof shape from the cached Foundation. Genuine whole-repair independent review and native elaboration remain pending.
