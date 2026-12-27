# SAME-history fifteen-prefix crop exclusions

**SOURCE ONLY — UNCOMPILED.** The two new Lean modules preserve the SAME positive `304*k` return, exact current cells, actual low/reverse scans, overwritten bulk ports, 和 both crop shifts.

## Conditional conclusions

- Width at least3: the actual phase13 first three cap coefficients cannot be `[3,3,9]` or `[3,8,11]`.
- Width at least4: the actual phase8 prefix cannot be `[15,6,18,18]` or `[15,16,18,18]`.
- Under the unchanged right anchor `2+n+3=width`, even `n>=3`, the supplied phase8 interval of18s, leading7/15, 和 actual phase6 residue1, the r2 case is impossible.

The first phase13 profile gives phase16 first7 or9. Actual odd entering reverse ports at17,19,21 then force phase22 first9, incompatible with its crop output at bulk index7=12. The second gives phase16 first11 和 second at most4, then phase17 first9 和 second at most6, contradicting its actual reverse-carry recurrences. The odd entering ports are proved from actual bulk updates; no external port is chosen.

These are new source arguments. Independent source review 和 strict Lean compilation/kernel replay/axiom audits are still required. No interval occurrence, runtime map union, abstract-path realization, or global P196 conclusion is asserted.

## Immutable candidate

- Candidate `2cdd8fd742d7e75e157ac5793fbb7312208f4f91`
- Tree `1c99ead41db7d28ab5dd3b8ada7abbdc581e2a3f`
- Sole fixed ROOT132 parent `c83e6e4197656aa1161174a02c864ba4531dbc26`
- Packet `4715994b4ea50558f3a7517ed783497ad60b8fb5`
- Checkpoint `research/checkpoints/e8-fifteen-late-crop-exclusion-source-v1`
- 1,226 source/API/dependency checks; 958 canonical whole-tree checks; 420 full Library reassembly checks.
- 60 additive paths; 10 complete changed canonical nodes; no replaced or deleted source.

## Exact public declarations

### NeutralNineCap.EightBulkFifteenPrefixExclusion.returning_phase_thirteen_two_fifteen_profiles_impossible

```lean
theorem returning_phase_thirteen_two_fifteen_profiles_impossible
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 3≤(R 0).length)
    (hprofile :
      (cell (fullRow k R 13) 8=3 ∧
        cell (fullRow k R 13) 9=3 ∧ cell (fullRow k R 13) 10=9) ∨
      (cell (fullRow k R 13) 8=3 ∧
        cell (fullRow k R 13) 9=8 ∧ cell (fullRow k R 13) 10=11)) : False
```

### NeutralNineCap.EightBulkFifteenPrefixExclusion.returning_phase_eight_fifteen_six_sixteen_eighteen_pair_impossible

```lean
theorem returning_phase_eight_fifteen_six_sixteen_eighteen_pair_impossible
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 4≤(R 0).length)
    (ha : cell (fullRow k R 8) 8=15)
    (hb : cell (fullRow k R 8) 9=6 ∨ cell (fullRow k R 8) 9=16)
    (hc : cell (fullRow k R 8) 10=18)
    (hd : cell (fullRow k R 8) 11=18) : False
```

### NeutralNineCap.EightBulkMarginTwoResidueOneExclusion.returning_even_margin_two_residue_one_impossible

```lean
theorem returning_even_margin_two_residue_one_impossible
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (n : Nat) (hn : 3≤n) (hanchor : 2+n+3=(R 0).length)
    (hrun : ∀ i, i<n → cell (fullRow k R 8) (8+2+i)=18)
    (heven : n%2=0)
    (hleading : cell (fullRow k R 8) 8=7 ∨ cell (fullRow k R 8) 8=15)
    (hresidue : cell (fullRow k R 6) 10%9=1) : False
```

## Dependency boundary

The standalone unit has100 complete original records plus separately accepted Crop, two pending source providers 和 one new target:104 logical modules. The joint composition has102 original records, seven separately accepted histories,17 pending providers 和 two new targets:128 logical modules. No combined admitted input map is created. The frozen old FourEdge source remains explicitly qualified as pending with a reported native failure; its separate repair is not silently substituted.

## Complete Library custody

All60 primary payloads /3,953,430 bytes /360 fragments /26 Pages were reconstructed exactly from full Page readback. Every payload below has the matching Git SHA1, SHA256 和 byte count in the complete manifest.

- Manifest `33d83d5e36490ec89527c6c590e03624062fdae7`: https://chatgpt.com/space/page_6dc0b27f8738819196f7d9ff42ad7224
- Reassembly `746d57bd08868b9e8a2f49470c2704b455b43d10`: https://chatgpt.com/space/page_0d3f99dd63088191b6698ada9bf41247

| Role | Git blob | Bytes | Complete fragments |
|---|---|---:|---|
| source | `461e00ce12255545fa380ebc5efca87cc0079e65` | 20940 | [Page](https://chatgpt.com/space/page_9914adff847c8191b56f4c53a46f0998) |
| composition | `81f058740daf937b5c202b0c3ddd27f8712bbbf8` | 1744 | [Page](https://chatgpt.com/space/page_9914adff847c8191b56f4c53a46f0998) |
| api | `3f3b30f410dd6e1c976eab737c84b12151377e80` | 120358 | [Page](https://chatgpt.com/space/page_9914adff847c8191b56f4c53a46f0998) |
| composition_api | `e3518c29b023ab04d0285af48885076929877d48` | 12748 | [Page](https://chatgpt.com/space/page_9914adff847c8191b56f4c53a46f0998) [Page](https://chatgpt.com/space/page_5d9ec4db0ab08191a0a74009dc5ee80a) |
| dependencies | `31d0a757f53c4a116631cb388e5bcbf57afe5d21` | 154712 | [Page](https://chatgpt.com/space/page_5d9ec4db0ab08191a0a74009dc5ee80a) |
| joint_dependencies | `f749e5558fa20a661892ffffea8e43b46feaf54e` | 231838 | [Page](https://chatgpt.com/space/page_037056d49b0c81918424ecabb61cb7e2) [Page](https://chatgpt.com/space/page_87bebfe94fd081918d3a06d0a1c1923f) |
| bounded_checks | `b648ab65bf4be320c6d961e5ebd43a976892afc3` | 251218 | [Page](https://chatgpt.com/space/page_87bebfe94fd081918d3a06d0a1c1923f) [Page](https://chatgpt.com/space/page_7a41ddafa3708191840159fbdd27df5a) |
| literal_clock | `4e604ecaeeacbc152e5d1939d3257b480535aee5` | 7316 | [Page](https://chatgpt.com/space/page_7a41ddafa3708191840159fbdd27df5a) |
| derivation | `95b64f01a4ed1d6f69f8430d7a5f2292f289bb99` | 3920 | [Page](https://chatgpt.com/space/page_388350ef047c8191a4bfb6cdee26c83f) |
| readme | `e68d9930fd56056f39f0d4e0ad0b7bdbb14e5701` | 1227 | [Page](https://chatgpt.com/space/page_388350ef047c8191a4bfb6cdee26c83f) |
| parser | `752a71e81f5316c058f04b1693f2410b7dc31d72` | 2136 | [Page](https://chatgpt.com/space/page_388350ef047c8191a4bfb6cdee26c83f) |
| prefix_foundation | `235c75075a0ffda0203f8535fe0691defca9f816` | 14792 | [Page](https://chatgpt.com/space/page_388350ef047c8191a4bfb6cdee26c83f) |
| prefix_foundation_api | `8b9fb8dae5fe85eb713a21ec0d0ba6b906c33342` | 98052 | [Page](https://chatgpt.com/space/page_388350ef047c8191a4bfb6cdee26c83f) |
| prefix_foundation_dependencies | `ca624b8991d3ca2efe2ca933bd72db610d8545ab` | 151857 | [Page](https://chatgpt.com/space/page_1a38c3e8778c819198ec52aba500545a) |
| seven_thirteen | `d15b7539a4893e287c0a17a897ccc8939384429b` | 13328 | [Page](https://chatgpt.com/space/page_1a38c3e8778c819198ec52aba500545a) [Page](https://chatgpt.com/space/page_075f81f26200819187cbe8cec8ef7fde) |
| seven_thirteen_peer | `4fd4f5a5f93ada848020494e3a02ad548e7bba7a` | 15073 | [Page](https://chatgpt.com/space/page_075f81f26200819187cbe8cec8ef7fde) |
| even_source | `878339736697d79c0cf875ed3ce6fb0103ae521b` | 51832 | [Page](https://chatgpt.com/space/page_075f81f26200819187cbe8cec8ef7fde) |
| even_dependencies | `fb68e637eda86e852eaeb5a356b1e5b5cce850d4` | 223890 | [Page](https://chatgpt.com/space/page_075f81f26200819187cbe8cec8ef7fde) [Page](https://chatgpt.com/space/page_14ded06651d081919b6ca080b5570412) |
| even_peer | `e21d1537f1d40773a8d161a040910b578b0a585e` | 11243 | [Page](https://chatgpt.com/space/page_14ded06651d081919b6ca080b5570412) |
| odd_source | `cb6049ed16f0ee05768b62479f3da005b850cb58` | 44367 | [Page](https://chatgpt.com/space/page_6500c1c54fb881918b0cf593b39ddf4e) |
| left | `3ca4829eddd68ce162b873d9a84be92185aebd9b` | 21719 | [Page](https://chatgpt.com/space/page_6500c1c54fb881918b0cf593b39ddf4e) |
| fouredge | `1e8784cb0aa4bfcb8d484001798d5f6abe31a494` | 14594 | [Page](https://chatgpt.com/space/page_6500c1c54fb881918b0cf593b39ddf4e) |
| anchored | `12b9f7d801d791693407dc1dcf774fb05eec8ed0` | 18574 | [Page](https://chatgpt.com/space/page_6500c1c54fb881918b0cf593b39ddf4e) |
| crop | `8debd2b8f83109305a069e59e754ce17d01eaf6a` | 25500 | [Page](https://chatgpt.com/space/page_6500c1c54fb881918b0cf593b39ddf4e) |
| crop_acceptance | `16f47dbcc4847dbb3fcf0672d50f70e388cd6084` | 9214 | [Page](https://chatgpt.com/space/page_6500c1c54fb881918b0cf593b39ddf4e) |
| local | `ddff95b45104361ed4984b36e08de9a58c36a8ab` | 15156 | [Page](https://chatgpt.com/space/page_c1a90494bf6881918598882d375c21ea) |
| prefix | `d9d910d40e54e265f9a87f77bb008f715fedd4d5` | 6514 | [Page](https://chatgpt.com/space/page_c1a90494bf6881918598882d375c21ea) |
| rotation | `0a3382c02ccafa8d5950f59f9f9c2bfdf196f0ec` | 11974 | [Page](https://chatgpt.com/space/page_c1a90494bf6881918598882d375c21ea) |
| adapter | `12d944b6ba5a79625465fc312a284b5141ae013e` | 10923 | [Page](https://chatgpt.com/space/page_c1a90494bf6881918598882d375c21ea) |
| gluing | `6d98d400b032fb35d2cf2cd1eb2710d2a8fce4a7` | 15104 | [Page](https://chatgpt.com/space/page_c1a90494bf6881918598882d375c21ea) |
| frames | `f846c0786ad091e9ccf95b5d0454a0ee880b93fb` | 20814 | [Page](https://chatgpt.com/space/page_c1a90494bf6881918598882d375c21ea) |
| zero_cycle | `0f285f8108cc0a45bdd678044e4465006744386f` | 5778 | [Page](https://chatgpt.com/space/page_c1a90494bf6881918598882d375c21ea) |
| first_cap | `9fbceaa912ab75bb3614256667887ac30b801328` | 8874 | [Page](https://chatgpt.com/space/page_c1a90494bf6881918598882d375c21ea) |
| consumer | `e414af910e0496da8f16164e353f452bf5d777b7` | 26784 | [Page](https://chatgpt.com/space/page_c1a90494bf6881918598882d375c21ea) |
| arbitrary | `bc031f6c442c7a6e283bb807519731d4509d7106` | 26255 | [Page](https://chatgpt.com/space/page_4691bb28af74819185cf6b381b6a31e3) |
| terminal | `1e209586a35eb9e33fcb4b949c6d11f9955db275` | 25857 | [Page](https://chatgpt.com/space/page_4691bb28af74819185cf6b381b6a31e3) |
| right_anchor | `49abf3cbb6a4af340556d05bfcd6f9e5a0153c82` | 21961 | [Page](https://chatgpt.com/space/page_4691bb28af74819185cf6b381b6a31e3) |
| r2head | `0362585725da07b8baaab587078b21076ea51b8d` | 15011 | [Page](https://chatgpt.com/space/page_4691bb28af74819185cf6b381b6a31e3) |
| right | `9b4a365731c14fbd75eb323a82070c3185f7ca65` | 26046 | [Page](https://chatgpt.com/space/page_4691bb28af74819185cf6b381b6a31e3) |
| fullcap | `164eb7031d251153731e767c70e22352be4535c6` | 5545 | [Page](https://chatgpt.com/space/page_4691bb28af74819185cf6b381b6a31e3) |
| prior_source | `5a7010f54a3f1fe30b33eaaef573c41abc0e3def` | 27234 | [Page](https://chatgpt.com/space/page_c4c06fc1d1cc81919e780ba9939d8160) |
| prior_composition | `dfbef354879e7238d1f21f0f9c74b10b0fa83c66` | 10046 | [Page](https://chatgpt.com/space/page_c4c06fc1d1cc81919e780ba9939d8160) |
| prior_packet | `06ac6c5dd083b9069f0db4a4b0ec96f2c7a094fb` | 25901 | [Page](https://chatgpt.com/space/page_c4c06fc1d1cc81919e780ba9939d8160) |
| prior_custody | `df64f29523dbd20379aad7275b943cc627c1b80e` | 10900 | [Page](https://chatgpt.com/space/page_c4c06fc1d1cc81919e780ba9939d8160) |
| prior_dependencies | `e7ec4e223fe96a76deccc1d0dea1b723c810a564` | 153555 | [Page](https://chatgpt.com/space/page_c4c06fc1d1cc81919e780ba9939d8160) [Page](https://chatgpt.com/space/page_68e1b2adbd6481919ba4150ff5e66ef7) |
| prior_joint_dependencies | `753baf30e8556222dc4b3338c229fd0a9bf12ecf` | 229751 | [Page](https://chatgpt.com/space/page_68e1b2adbd6481919ba4150ff5e66ef7) [Page](https://chatgpt.com/space/page_ad14a1bf727c81918dfc5d4c3237b9ca) |
| prior_api | `df25cb6bf5f14fe71fef697ee0bc57e94b8d32a0` | 150139 | [Page](https://chatgpt.com/space/page_ad14a1bf727c81918dfc5d4c3237b9ca) [Page](https://chatgpt.com/space/page_6b7fbc6779908191924e178266304c0b) |
| prior_composition_api | `4eeef221a0af4cdd9e6cce4bfb375661b19ae4fa` | 106776 | [Page](https://chatgpt.com/space/page_6b7fbc6779908191924e178266304c0b) [Page](https://chatgpt.com/space/page_2e01a21b540c81918f5bbd971a82a069) |
| prior_author | `099a044326be208e27e06f598c8a4e9b3034f521` | 5314 | [Page](https://chatgpt.com/space/page_2e01a21b540c81918f5bbd971a82a069) |
| prior_manifest | `2e822cdd9b7c640c9314eb09ec21f7c7393e34e2` | 127385 | [Page](https://chatgpt.com/space/page_2e01a21b540c81918f5bbd971a82a069) [Page](https://chatgpt.com/space/page_255a9519d2208191b4c4a47216d2b079) |
| prefix_foundation_author | `5af387294841b71e784f891d0750c7cb702c281f` | 13169 | [Page](https://chatgpt.com/space/page_255a9519d2208191b4c4a47216d2b079) |
| old_packet | `e8d4711b519dd3ac72b54720cbbab1bd29566695` | 22408 | [Page](https://chatgpt.com/space/page_255a9519d2208191b4c4a47216d2b079) |
| old_custody | `8fd203092de753e6523435de6e6813769bcc1bf9` | 4196 | [Page](https://chatgpt.com/space/page_255a9519d2208191b4c4a47216d2b079) |
| seven_thirteen_custody | `69925ff014d6a1134d0e27fe711735b649a19602` | 7346 | [Page](https://chatgpt.com/space/page_255a9519d2208191b4c4a47216d2b079) |
| old_accepted_applicability | `23da242af99dfaa47da8f2f667acfbcbb1783f3b` | 88480 | [Page](https://chatgpt.com/space/page_255a9519d2208191b4c4a47216d2b079) [Page](https://chatgpt.com/space/page_726a24cbde28819180ea472e1a5b8e0f) |
| verification_script | `77dd97c3955e72d94bd00bfa1c3df44caf71f9ca` | 10182 | [Page](https://chatgpt.com/space/page_726a24cbde28819180ea472e1a5b8e0f) |
| static_checks | `5d1161e3a1c1581a5dd1c1902f62c1eedd322b92` | 566911 | [Page](https://chatgpt.com/space/page_726a24cbde28819180ea472e1a5b8e0f) [Page](https://chatgpt.com/space/page_2ad695940cd881918aa0f424e97e067e) [Page](https://chatgpt.com/space/page_c77ce23589a081918277f927b049ca0f) [Page](https://chatgpt.com/space/page_b7e0851785108191bbc5875695be8f55) |
| packet | `4715994b4ea50558f3a7517ed783497ad60b8fb5` | 32081 | [Page](https://chatgpt.com/space/page_b7e0851785108191bbc5875695be8f55) [Page](https://chatgpt.com/space/page_c488737701688191b6db972f885e368e) |
| author | `8cec3d311f87aed6b2727197ca030d9fe2c413ee` | 8753 | [Page](https://chatgpt.com/space/page_c488737701688191b6db972f885e368e) |
| whole | `2b7631ccce77ddd76be683e59356ef9319e93a95` | 588115 | [Page](https://chatgpt.com/space/page_c488737701688191b6db972f885e368e) [Page](https://chatgpt.com/space/page_b28c27e9430c8191b52f32c24debe591) [Page](https://chatgpt.com/space/page_e47c7042ad988191af5ac148f0acd160) [Page](https://chatgpt.com/space/page_17b13ded95f481918db1103a5a13ea81) |

No compiler, native workflow, original archive/log, opaque body, or ref action was performed by this authoring lane.
