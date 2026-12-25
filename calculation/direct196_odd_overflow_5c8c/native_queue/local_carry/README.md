# Local carry native queue

This source-only inventory freezes14 modules and36 public endpoints. No gate was launched or accepted proof replayed. BinaryTail is pinned at9c1e4d with four endpoints; the later six-endpoint successor28f8b2c is outside this scope.

| Module | Endpoints | Source commit | Source SHA256 | Audit SHA256 |
|---|---:|---|---|---|
| AZeroAbsorbingHigh | 3 | f29da1dc847f38add6ea044c42272295416af636 | 5377582e4f03fb2efce35e8d44971c6568b385fad691fffdc8933f6fb9622a6c | 6d83adc5da303bfabacc4f56ba0739d265b799793fed757af4ee06aa4720055d |
| AZeroAbsorbingLow | 3 | ce3bb972e0924a1ae1b6d9a65d187684296d2ac9 | 8625d33524180ac4945db061f47a194c541e128120d1b91e8c6d3a4b1681f08c | c6413ddce6a644b50aee242950c651425812c9d02f6db1301b55277ceb9aeffc |
| AZeroActualDualTrap | 2 | 89063592c775eea7be66c1735edf192d68c70f5e | 952f8c545e31e9bdcd99641ed186f40c2a7b27819961abe4cc2c57e8340add19 | 694963130af7e2668b5b8502cee020ddfec8e8775ce35ffb474e647df17d4e76 |
| AZeroThreeRowDelay | 2 | 3971257ff85e0eebe1c89471294ac6296602736a | c37ec1d98a7c95ac0a682a12cb26c5ec9668d44e3c7e4ab601d77be20bcc1276 | 773552334a32de368b85f083179b8bba815209cd29b86837d29a40f02f5c1fc6 |
| AZeroHighCarryStrip | 2 | b7c62e960496e5202d976bc15b1d26ec4db74087 | 2c3b8e3794b741665a5cc6d43fd7d1e317be4b36a2aecaebb2b616863e6194d9 | 2f0719fc386fb4a8f917c073dba58075cb93c51b478d5da898561eae836ba138 |
| AZeroPhysicalCarryDelays | 2 | 7972f39c5317c418fcce7189e8b39bc0a49b3240 | 2900ae7e6d951d07b45920a673abf062a481664b4bd145cbd326aafbeb56a8c6 | 6cdb28d363329dde2df39024cb44dd07b107b206eb59b61094a1692e73659927 |
| AZeroLowCarryPropagation | 2 | 01e8310ab07489caac63c7eca9c571b588cfa904 | 4facd78701cf5164145b282ff89b952a83bc285c6d3bdcff084db47ce6c011e2 | cc074b693b0305a4a449ca1ed0589417fd3bfbd65bd04f724c1f5e576d245725 |
| AZeroHighCarryPropagation | 3 | 8b8df0e7675a9c35168c9f2b01af8044490ff2a3 | 6e4b7cc1bf6f97192d075da80c252d7a96dc2699f91935126f3da596060853d5 | c02394c4e3f49228031362a76cbfb756372adc62c232063a468966363633ed9d |
| AZeroPhysicalCarryPropagation | 2 | 730dbafe2a05c43d782db6cca8b738b6c5b0d291 | 67324ba26bb437883d27e36f0c5f90fe662ed0acee1c6c74dd2ad99d794878b4 | 258f88893e2d743d316874a73c63e0b9ab69f582145ee2b4049cddce0cf0bf32 |
| AZeroTwoGrowthDelay | 4 | d30efbd9fc81a1140a3698c23089522d627baa75 | 99cbb4ff8d808c8cab837de581bc6f459a08e9d406f465dadb4dff726f89d538 | 634f23c579cf1901f7a94780c908cb264616a4a0b9db04038689f7891d77837d |
| AZeroFourRowDelayGap | 2 | 53fe744d72218165bb42763a9cf3826e00279729 | 8400f57bafebd1aa9322d542f3b83d2204a99a5f97c08e64ef1b8323018fff95 | b4693f25468210efa7b8c8b5a3f541a4d4e61fd37893bddae6137665cb5e7cc9 |
| AZeroFourRowIntervals | 4 | 53fe744d72218165bb42763a9cf3826e00279729 | 1a6c7425a04151510fa45341bc799c9d8f28aada90ae231e8098ba265881ce2b | 9dae5a872499007321f6499cd9c59388da01e846c5e48357495880289ac506c8 |
| AZeroPhysicalHalfCut | 1 | 7fa1f46828f2b872105cf156f6367935501c6322 | 3c12383028002f1e7275ad53953fd1412a25a6909215d5c150dd7251f1a5e876 | 276eb9d9568983324cc405d11958b80eb3e5d53ced0cd63d000ba2f2614f2f47 |
| AZeroBinaryTailForcing | 4 | 9c1e4d37602e903def25d5bce78eda8cd769ea0d | 51d4f5c6bf06dcf48e1ca90283724165b86e4cad8f36ded19f36e6274be13630 | f94c7544e972c7b00089f163f5e8ffb84be04aca28b21a82276a9c44f19dd465 |

The JSON includes each exact source/audit repository path, Git blob, SHA256, byte length, import and public name. All28 texts were read from their pinned commits. There are36 expected-type assertions:31 use full forall/@ syntax; the unchanged LowCarryPropagation and HighCarryPropagation audits use5 explicit-parameter examples. All printed axiom names resolve to the intended public names.

## Dependency handling

Agent107TransducerOutput is an original accepted input. FullColumns has four original native actions passed and exact object SHA256 35d3ae685cca891222b112e11aa5bce78a19fee1e2e2b71097425ff2cecf26e9, recovered in5eba778d. Its original receipt and transport pins are included for reuse.

AbsorbingHigh imports AbsorbingPair. The parent has now reported native acceptance in source ad5faa261075c2a3c4953d05a986c6f1b2700c79, run51697887725. The exact Pair object recovery remains with the native owner; the inventory leaves that object hash empty instead of synthesizing one.

Every listed local carry module remains pending native verification. This is a queue inventory, not an active registry or runnable acceptance claim. Existing follower11 sources, audits, controls and scope remain unchanged. There is no new original outgoing-state query or all-width exclusion claim.
