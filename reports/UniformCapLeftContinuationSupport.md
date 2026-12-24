# Accepted sources for isolated uniform-six continuation checks

Status: dependency-source staging only. Main integration remains with f86b97150128.

The six sources below are byte-identical to previously inspected author compile, same-object official replay, and endpoint-audit receipts. This staging commit adds their existing sources and registry coverage to pinned main 92af573a93dc23479019fd189ca711318fb086a1. It does not run a new dependency proof gate, re-prove original52, or establish new mathematics.

| Module | Source SHA256 |
| --- | --- |
| P196.UniformCapLeftTailDynamics.FourthTail | 8b5bbbd487ddc98cbe17dd768f842a30e1f7ffd0f43248a26c8bc21e58d96d80 |
| P196.UniformCapLeftTailDynamics.LeftForwardCheck | d0c109bc88e894bb55ef438fb3acbfd1ede773e7309657e978413f82a1d75a46 |
| P196.UniformCapLeftTailDynamics.OpeningThirdLists | 86630923888ef4983c3994903cfe108c67ca34a2b90a74f91c94e5cf25b64a34 |
| P196.UniformCapLeftTailDynamics.OpeningThirdPhaseOne | 795a1e60c9c901ca1b34bdaeec85efc8357d8d66b330b87a10e718735feae9bd |
| P196.UniformCapLeftTailDynamics.ThirdTail | 6d095bcfc856e153b901ac345bd99b760a9e3cc8d7a7ec72fa3c7e21dc062e50 |
| P196.UniformCapLeftTailDynamics.TripleCountermodel | d06cc50aae9558a72ba2410edd14f9420a8a847621cea3c3e14ba04411856630 |

The selected source closure and historical receipt identities are recorded in [the source manifest](UniformCapLeftContinuationSupport.sources.json). All six retained compile logs match their receipt hashes and contain no warning diagnostics; canonical Lake compatibility still belongs to the future consumer build.

The current main WidthFourFrames source 7842663ed80001f9fa893720c91d851ad7e74b308aa07426fdc82b92bcdcb4bc is unchanged. Independent static migration review 4bf0f088d90571afdbcfa453ba89103dc7ba22e42b6eddc575c60def1d46bcc7 confirms that the original frame data, public definitions, and frames_checked proposition are identical; only its proof was split into 76 kernel-checked leaves. The historical 99940b2a source/object pair is not mixed into the selected closure. See [the migration/source checkpoint](https://github.com/taco-jpg/p196-algorithm/issues/481#issuecomment-8030952388).

Two child branches may check the narrowed OpeningFifth source and the six already-authored width-eight finite leaves independently. Their unchanged tools/verify.py --changed <this commit> invocation selects only new consumer modules and endpoints. Lake can restore or rebuild their imports; that is dependency compatibility work, not new replay credit for the support group. Every result must retain its actual receipt, including incomplete outcomes. No P196 resolution is asserted.
