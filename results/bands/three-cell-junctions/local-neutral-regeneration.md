# V3NeutralRegeneration
**LEAN-VERIFIED:** an exact neutral-regeneration branch for the original decimal W20/V3 junction.
At phase1 modulo6, suffix[11,4,5] with actual prefix carry0, bounded sources, and six complete splices forces suffixes[2,9,10],[12,0],[5,1], then terminal6 and 13.
The later phase3 and phase5 actual prefix carries1 are conclusions; terminal13 occurs after five transitions, with the sixth edge required to constrain its phase0 source.
A literal24-coefficient hand patch supplies nine accepted original MovingWall edges at phases1 through9.
`hand_patch_regeneration` instantiates the six-splice theorem on that existing chain, including its actual carries.
This exact patch has no phase10 splice to any successor junction because its terminal14 violates the original right boundary.
The failure concerns that source and format; it does not exclude other junctions or establish a palindrome.
No returned72-cycle, terminal-block peeling, solver coverage, finite-horizon survival claim, or decimal Lychrel witness is asserted.
The older W14/N28 carry-gauge mechanisms are attributed; unfinished isolated prefix arithmetic is excluded.
Lean: `lean/P196/Boundaries/V3Junctions/NeutralRegeneration/{NeutralRegeneration,RegenerationChain,HandPatch}.lean`; eight registered endpoints, compilation and independent kernel replay.
Scope and proof details: `reports/bands/three-cell-junctions/local-neutral-regeneration.md`; registry: `lean/registry.d/boundaries/v3-junctions/neutral-regeneration/V3NeutralRegeneration.json`.
