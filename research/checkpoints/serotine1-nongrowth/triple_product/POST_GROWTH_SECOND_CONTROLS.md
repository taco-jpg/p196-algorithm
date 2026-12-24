# Fixed post-growth second0/1 controls — source checkpoint

Status: source only. Compilation, kernel replay, 和 imported endpoint audit remain pending.

Module: `P196.Direct196Nongrowth.PostGrowthSecondControls`.

The sole import is the existing `P196.Foundations.LychrelDigitSums`. Its exact source SHA256 is `ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57`; prior accepted object SHA256 is `a36f2fafd9f443e52f4a0fcc442f94d2c1d1c9ad2529c696a3682942791f84a4`. The JSON preserves its original acceptance key/report binding.

`seed false` is the prescribed second-zero control; `seed true` is the prescribed second-one control. Both seed expressions are preserved literally. A single checked finite orbit table binds the supplied six numeric states for each seed. Later source proofs reuse this identity instead of repeatedly unfolding complete trajectories.

The six public endpoints supply the exact orbit, first palindrome at5, canonical widths16 then17,17,17,17,17, the true complete terminal-carry clock10000, post-growth outer1/second0or1, 和 first palindrome four steps from the actual post-growth integer. Carry assertions use the original complete `columnSum` 和 recursive `carry`; no independent carry words replace an actual history.

All twelve table numerals were compared with the parent-supplied fixed-control JSON. No new arithmetic trajectory evaluation or seed search occurred. The source uses standard `decide` bodies for four finite proof obligations; those bodies are not established until the coordinated compiler/replay/audit gate runs. No Lean error has yet been observed because no Lean process has been launched for this source.

No actual orbit196 occurrence or predecessor of either seed is asserted. The proposed controls establish sharpness only after the pending Lean verification.
