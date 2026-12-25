# Local carry successor: 16 modules / 50 endpoints

Status: **SOURCE_ONLY_QUEUE_NO_ACTIVATION**. All 16 selected mathematical modules remain pending native verification.

This is an explicit successor inventory. The frozen 14-module / 36-endpoint inventory at `085f819946f915eb6697a4ae1b2feb018f61fcda` remains unchanged. The 13 non-Binary source/audit pairs are byte-identical. BinaryTail selects its 14-endpoint additive successor, followed by the two-endpoint OuterDelay and two-endpoint TwoColumn modules.

The inventory pins 32 exact remotely read source/audit files, their Git blobs, byte lengths, SHA-256 hashes, imports, declaration names, axiom-print names, and dependency order. It contains 45 full-forall expected-type assertions and the five original explicit-parameter assertions. No test, Lean process, native replay, original transition query, controller edit, registry edit, or ref mutation was performed for this inventory.

## Audit correction

The original TwoColumn source at `1c40625d9b0c906438fd32f338ccd4f718407216` is unchanged. Its original full2 audit contained both expected-type examples but omitted both axiom-print commands. The selected audit at `56af94a2b99304eceaa92028ab846e3899dfc43e` appends exactly those two commands. Removing that suffix reproduces the original audit byte-for-byte. The mathematical/source review and the exact audit-only delta are preserved in that commit.

The TwoColumn contradiction retains the same intermediate state array across both columns. Its saved-state application requires two physical columns on all participating P-through-E rows, `cut + 1 < width`, plus the literal maps and first-column binary output. It must not be recorded as a one-column dead state.

## Selected source and audit order

| Module | Endpoints | Source/audit commit | Source SHA-256 | Audit SHA-256 |
| --- | ---: | --- | --- | --- |
| AZeroAbsorbingHigh | 3 | `f29da1dc847f38add6ea044c42272295416af636` | `5377582e4f03fb2efce35e8d44971c6568b385fad691fffdc8933f6fb9622a6c` | `6d83adc5da303bfabacc4f56ba0739d265b799793fed757af4ee06aa4720055d` |
| AZeroThreeRowDelay | 2 | `3971257ff85e0eebe1c89471294ac6296602736a` | `c37ec1d98a7c95ac0a682a12cb26c5ec9668d44e3c7e4ab601d77be20bcc1276` | `773552334a32de368b85f083179b8bba815209cd29b86837d29a40f02f5c1fc6` |
| AZeroHighCarryStrip | 2 | `b7c62e960496e5202d976bc15b1d26ec4db74087` | `2c3b8e3794b741665a5cc6d43fd7d1e317be4b36a2aecaebb2b616863e6194d9` | `2f0719fc386fb4a8f917c073dba58075cb93c51b478d5da898561eae836ba138` |
| AZeroLowCarryPropagation | 2 | `01e8310ab07489caac63c7eca9c571b588cfa904` | `4facd78701cf5164145b282ff89b952a83bc285c6d3bdcff084db47ce6c011e2` | `cc074b693b0305a4a449ca1ed0589417fd3bfbd65bd04f724c1f5e576d245725` |
| AZeroTwoGrowthDelay | 4 | `d30efbd9fc81a1140a3698c23089522d627baa75` | `99cbb4ff8d808c8cab837de581bc6f459a08e9d406f465dadb4dff726f89d538` | `634f23c579cf1901f7a94780c908cb264616a4a0b9db04038689f7891d77837d` |
| AZeroFourRowDelayGap | 2 | `53fe744d72218165bb42763a9cf3826e00279729` | `8400f57bafebd1aa9322d542f3b83d2204a99a5f97c08e64ef1b8323018fff95` | `b4693f25468210efa7b8c8b5a3f541a4d4e61fd37893bddae6137665cb5e7cc9` |
| AZeroFourRowIntervals | 4 | `53fe744d72218165bb42763a9cf3826e00279729` | `1a6c7425a04151510fa45341bc799c9d8f28aada90ae231e8098ba265881ce2b` | `9dae5a872499007321f6499cd9c59388da01e846c5e48357495880289ac506c8` |
| AZeroPhysicalHalfCut | 1 | `7fa1f46828f2b872105cf156f6367935501c6322` | `3c12383028002f1e7275ad53953fd1412a25a6909215d5c150dd7251f1a5e876` | `276eb9d9568983324cc405d11958b80eb3e5d53ced0cd63d000ba2f2614f2f47` |
| AZeroBinaryTailForcing | 14 | `f0e5664b0f0ca60fb6c64cd8e678d6be62e30c98` | `1b63e94fcfcdd87b1e13dc21a970ceb4219f3ab018a371e1a05de0aeff08a1e2` | `2cd9b40f01607f4e5833450ea06fa4202efbeff49a0f1c7784fe03ad7c481da4` |
| AZeroAbsorbingLow | 3 | `ce3bb972e0924a1ae1b6d9a65d187684296d2ac9` | `8625d33524180ac4945db061f47a194c541e128120d1b91e8c6d3a4b1681f08c` | `c6413ddce6a644b50aee242950c651425812c9d02f6db1301b55277ceb9aeffc` |
| AZeroPhysicalCarryDelays | 2 | `7972f39c5317c418fcce7189e8b39bc0a49b3240` | `2900ae7e6d951d07b45920a673abf062a481664b4bd145cbd326aafbeb56a8c6` | `6cdb28d363329dde2df39024cb44dd07b107b206eb59b61094a1692e73659927` |
| AZeroHighCarryPropagation | 3 | `8b8df0e7675a9c35168c9f2b01af8044490ff2a3` | `6e4b7cc1bf6f97192d075da80c252d7a96dc2699f91935126f3da596060853d5` | `c02394c4e3f49228031362a76cbfb756372adc62c232063a468966363633ed9d` |
| AZeroActualDualTrap | 2 | `89063592c775eea7be66c1735edf192d68c70f5e` | `952f8c545e31e9bdcd99641ed186f40c2a7b27819961abe4cc2c57e8340add19` | `694963130af7e2668b5b8502cee020ddfec8e8775ce35ffb474e647df17d4e76` |
| AZeroPhysicalCarryPropagation | 2 | `730dbafe2a05c43d782db6cca8b738b6c5b0d291` | `67324ba26bb437883d27e36f0c5f90fe662ed0acee1c6c74dd2ad99d794878b4` | `258f88893e2d743d316874a73c63e0b9ab69f582145ee2b4049cddce0cf0bf32` |
| AZeroBinaryOuterDelay | 2 | `dec5974448f49dc9c71e94e3da4b95d9780368fc` | `b9e8d63f0def609530218bb9e2a94a4b9639178bd4259dbb70a91d70750810e1` | `f87661f0f8868c9cff3492eda33b13e4c24dcefa6f2aed5433542376a9ef36b2` |
| AZeroBinaryTwoColumn | 2 | `56af94a2b99304eceaa92028ab846e3899dfc43e` | `a75b07429df093df8649f5a876f67f74f3c6a303b2ccc489dd2989b57e8e8550` | `110490a5f5c71c90038332f75e7d211807dfe21de5ef400ce772b78874eae501` |

## External accepted inputs

The direct external import set is unchanged: Agent107TransducerOutput, AZeroAbsorbingPair, and AZeroFullColumns. Their entries copied from the original inventory retain their historical provenance and limitations. The native owner must authenticate exact current original objects and receipts before use; this file creates no ledger entry or object claim.

The selected source/audit paths are immutable repository references in `inventory.json`. The current checkout need not already contain all selected versions. No active source or gate is changed by this metadata packet.
