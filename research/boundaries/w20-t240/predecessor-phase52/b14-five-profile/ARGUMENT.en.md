> **English reading copy.** This copy uses the [incoming English text](https://github.com/taco-jpg/p196-algorithm/blob/ba02828ee963ea1b3c20beab4d38ecb456b876a6/research/checkpoints/494839-predecessor52/b14-five-profile/ARGUMENT.md). The [preserved original](ARGUMENT.md) retains its exact source bytes and verification bindings. Status statements, commands, and code paths below describe that historical checkpoint; this reading copy does not assert acceptance of the current migrated tree.

# Five-case composition

Let Q=rows[b+43], R=rows[b+44], S=rows[b+45], hj=highCarry(b+43,Q,j). Original capsB plus actual48.take5=[7,12,5,1,14] imply:

| Q.take4 | R.take4 | S.take3 | h3 | h4 |
|---|---|---|---:|---:|
| [11,12,10,5] | [3,6,1,11] | [9,7,3] | 0 | 0 |
| [11,12,14,10] | [3,6,10,2] | [9,7,3] | 1 | 1 |
| [11,12,14,15] | [3,6,10,11] | [9,7,3] | 1 | 0 |
| [11,12,10,7] | [3,6,1,15] | [9,7,7] | 0 | 0 |
| [11,12,14,12] | [3,6,10,6] | [9,7,7] | 1 | 1 |

The imported six-case theorem also allowed Q.take4=[11,12,10,2], R.take4=[3,6,1,6], S.take3=[9,7,7], h3=0,h4=1. In that disjunct, the imported three-way45 profile cannot have first four[9,7,3,2] or[9,7,3,6], because taking three preserves the different third coefficient. Therefore S.take4=[9,7,7,12]. The imported Head9Third43Cut directly contradicts that same Q.take4.

The five retained cases are passed through unchanged. The only new proof steps are list-prefix projection, equality contradiction, disjunction elimination, and application of the existing three-edge cut. No arithmetic statement is reproved.

Exact direct source dependencies:
- Terminal48B14EarlierProfile:26b5dc69e31e0d9c549de90578137d11c7585b2c.
- Head9Third43Cut:928d38ff9812b37a20a62eb4737a5db34765bf49.

Both dependencies retain their source-only status. This additional module remains outside frozen18/23. Compilation, official replay, and axiom audit remain required.
