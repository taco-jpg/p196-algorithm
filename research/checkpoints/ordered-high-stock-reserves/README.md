# Ordered high-stock reserves under true growth

These two original-semantics results provide local safety and explicit resource budgets for multi-zone stock relays. They do not establish a recurring relay or a Lychrel seed.

* `RightExtremeGuardRank.lean`: for a right boundary of a surviving raw 18 stock, its exact local F/G update is bounded by a 76-state phase/guard rank. Under FFFG, over T clocks, right-side erosion E satisfies 16E ≤ 3T+15; in 24 clocks E≤5. The original local identities use the actual physical carry and G-delay. Combining with a separately verified periodic left boundary losing six cells per24 yields ≤11 total loss in that interval, conditional on sufficient remaining stock and the true periodic left boundary.
* `MatchedHighThreeGuard.lean`: three consecutive matched quotient-nine cells have a genuine physical G image of the form (x,18,18), 8≤x≤18. Every three successive F images retain a high and a nonexceptional column for arbitrary boundary carry bits. Four F head updates force pre-G head at least16. These are sufficient local epoch-safety ingredients with an actual physical embedding; they do not prove inexhaustible reserves.

Both exact sources independently checked by root with strict Lean4.19.0 warningsAsError and official lean4checker exit0. Only standard axioms propext/Quot.sound; finite rank/triple table endpoints axiom-free. No sorry, admit or native_decide. Dependency: original SingletonRelay provider at ../centered-stock-relay/SingletonRelay.lean (094db366 exact predecessor; its original imports retained in checkpoint manifests).

Source blobs:
* RightExtremeGuardRank 95f16ccbc3e00bdfce6bc2eafc31216966f86f6f (PASS5)
* MatchedHighThreeGuard 810e630e944956876ca6e7db7a2b71a49394637b (PASS6)
