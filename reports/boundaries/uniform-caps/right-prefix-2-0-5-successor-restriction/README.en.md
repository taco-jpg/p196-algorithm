> **English reading copy.** This copy uses the [incoming English text](https://github.com/taco-jpg/p196-algorithm/blob/ba02828ee963ea1b3c20beab4d38ecb456b876a6/reports/research/AAECRightPrefix205Successor/README.md). The [preserved original](README.md) retains its exact source bytes and verification bindings. Status statements, commands, and code paths below describe that historical checkpoint; this reading copy does not assert acceptance of the current migrated tree.

# Verified Right228 prefix restriction

For the original `Right228 R 0` equations, including phase227→phase0, assume every row has length at least5. Lean proves

$$
R_0=(2,0,5,x,\ldots)\Longrightarrow x\in\{9,15,16,17,18\}.
$$

The endpoints are `N76RightPrefix205Successor.right228_prefix205_successor` and `N76RightPrefix205Successor.right228_prefix2056_impossible`. The second excludes prefix[2,0,5,6].

The actual closing carries force row227 to start[10,10,9,12]. The preceding high frame forces the first4 coefficients of row226 into {5,14},{5,14},{4,13},{8,17}. Its next high-pair relation and the original closing carry equation then restrict x. The retained CSP trace motivated the investigation; correctness of that trace is not a theorem premise.

## Actual acceptance

Compilation: native0,2.179076290998637s. Official same-object kernel replay: native0,0.6746870829992986s. Both endpoints use only propext,Classical.choice,Quot.sound. All107 accepted dependency source/object pairs remain exact; no dependency was rebuilt. The independent actual review is included.

Only repair04 is accepted. Earlier killed compilation, arithmetic-tactic failures and prelaunch failures remain under history/. The finite calculations use decide +kernel.

## Archive

accepted/ contains the exact source, compiled target object, reports, logs, frozen input contract, unchanged runner, parser, protected history inputs and full107-pair dependency archive. MANIFEST.json records every outer member hash. Use the pinned Lean4.19.0 compiler and official checker to reproduce a fresh gate; SDK binaries are not bundled.

This checkpoint does not decide P196. Read the current research checkpoint before starting new search:
https://github.com/taco-jpg/p196-algorithm/issues/481#issuecomment-8029540822

## Files and exact identities

- [RightPrefix205Successor.lean.txt](RightPrefix205Successor.lean.txt): exact accepted Lean source for coefficient rows.
- [text_evidence.zip](text_evidence.zip): 55 archived text members, including exact contracts, actual acceptance, independent reviews and failed history. Historical literals stay archival.
- [P196_RightPrefix205Successor_Verified_000001.tar.gz](https://chatgpt.com/library?file_id=libfile_f7a016e099208191a21dee68ade4750e&account_id=personal): full verified package,15,373,472bytes,56 outer members,version0.

Source SHA256: `129f7e2db84160a7a8f0a6ae7f05f3992e6f20e7b2bdf39d0435b36a4db52ff9`.
Object SHA256: `0d61e4123aef4ee28a94f25f9afb922908c9b6a65b6271ebd2874df1d11f14f9`.
Report SHA256: `bcb2d8d322d847f08e29f60201079762fd851ed3009597d582d5fd35c256e4cc`.
Full archive SHA256: `610d9fd227d3e98e9fb36cdebaab102a5146c42a4f2a9c5636c63565812bc77a`.
Text evidence ZIP SHA256: `299c312ccbc2f441d51f7fd884c45e5d04b42bbbd8c8525ac6208faa273d1df3`.

This report records standalone target acceptance. It does not claim current-main integration or a whole-repository rebuild.
