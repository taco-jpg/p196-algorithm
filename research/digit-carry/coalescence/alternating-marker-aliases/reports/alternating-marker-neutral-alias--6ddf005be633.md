# Actual alternating-marker GF alias tapes

These exact original physical `Walk` and `CompleteStep` proofs establish an arbitrary concatenation of independently sized tiles, not a closed Lychrel family.

* `AlternatingMarkerAliasTile.lean` (`11946875daee1a88984325aed7601496020ed23c`): at the true G interior cut (low=0, high=1, pending=0), the tile `14 9^(a+1) 4 9^(b+1)` maps to `4 4 9^a 14 14 9^b`; at the next F cut (low=1, high=0), that output maps to all nines. Both cuts return exactly, hence arbitrary concatenation is valid.
* `AlternatingMarkerAliasActual.lean` (`63211fac0d658e5f514b7a7d12aeef148343f6d6`): actual physical head `[10,4,9]`, true odd center 10, two-clock GF coalescence to a genuine even row with high witness, and three subsequent decimal steps nonpalindromic.
* `AlternatingMarkerAliasPrior.lean` (`94581e21ca58c1a057a652ec01825a66a08db1f1`): an actual GGF earlier family. Start from head `[9,11,3,6]`, arbitrary list of alternating species `(8,1)^(u+1)(3,6)^(v+1)`, true even center. The next two G clocks use the marked-tile identity with `a=2u,b=2v`, and F produces pure nine stock between real caps. Four subsequent decimal steps are nonpalindromic.

Replay with the original verified `MultiwallRecharge.lean` (`46e7fa07eba49cd88a456e5e7a2d902f28186f17`; see `research/checkpoints/multiwall-variable-recharge/manifest.json` and its delta/prior archives) and `NeutralSwitchNumeric.lean` (`99ed879b5ea6a13608380753a88d0839555d5233`; original numeric provider also used by `growth-phase-branching`). Compile Tile first, then Actual and Prior using Lean 4.19.0 `-DwarningAsError=true`; independent root official lean4checker replay PASS4/PASS3/PASS5 respectively. All printed axioms standard (`propext`, `Classical.choice`, `Quot.sound`); no admitted proofs.

The unbounded parameter choices do not establish a fixed bounded root with unbounded safe time or a recursive predecessor cover. No Lychrel existence claim is made.
