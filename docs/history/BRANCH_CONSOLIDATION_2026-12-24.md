# Branch consolidation — 2026-12-24

The receipt retains **430 recorded branch names**, including `main`, 和 **53 live refs** at the recorded observation.

Recorded branch tips remain reachable through Git history. Canonical mathematical source bytes match the recorded main snapshot. Historical candidate statuses retain their original meaning.

Snapshot main: `aac9239b7408b7cf26e9f2349c2da48ac94bc526`.

Ref observation: `2026-12-24T18:56:01Z`.

The [exact ref receipt](branch-consolidation-2026-12-24.json) preserves prior observed tips 和 exact run identities for reviewed workflow exceptions.

Recover an original snapshot with `git worktree add --detach <directory> <commit>` or inspect a file with `git show <commit>:<path>`.

## Checkpoint archive integrity

Three action30101 checkpoint sources use `.lean.txt` suffixes while retaining their exact original Git blobs. The receipt records each original path, archived path 和 blob identity. Historical execution logs retain their actual filenames.

Four originally declared empty log streams are retained at their recorded paths; their zero-byte identities match both original manifest 和 reconstruction-receipt pins. Existing checkpoint manifests, sources 和 nonempty execution logs remain byte-identical.

Strict archival validators check supported manifest layouts, retained source/object/archive identities 和 declared provenance. Pending, failed, local-only 和 canonical statuses remain distinct. Metadata validation does not add compiler or canonical module acceptance.

## Ongoing branch retirement

Open same-repository PRs targeting `main` stop history consolidation until their intended content has been reviewed 和 merged or otherwise resolved. The cleanup checks at entry 和 immediately before publication.

The cleanup runs after a merged same-repository PR or a completed same-repository push workflow on a temporary branch. It checks out `main`, preserves fresh source tips, protects active source publishers, 和 retires only exact unchanged refs. Main/preparation/cleanup workflow completions do not recursively trigger cleanup.

## CI tracker disposition

[PR490](https://github.com/taco-jpg/p196-algorithm/pull/490) 和 [PR491](https://github.com/taco-jpg/p196-algorithm/pull/491) were closed as CI-only trackers for branch consolidation. Both latest recorded runs ended in failure; unfinished research continuation remains pending. Their exact heads remain in the preservation set, with run/artifact identities in the receipt. Pending sources retain their original status; closing a tracker does not establish proof acceptance. Existing CI artifacts retain their normal hosting expiry.

## Immutable source snapshots

| Original branch | Immutable source snapshot | Disposition |
| --- | --- | --- |
| branch `ci/4363-fourth53-original-recovery-20261224` | [53b298b95e66](https://github.com/taco-jpg/p196-algorithm/tree/53b298b95e665ffb331d284fac0cc7d4ab11a6fb) | History preserved; candidate status unchanged |
| branch `ci/494839-w20-accepted50-publication-51635424665` | [eb9eacc82540](https://github.com/taco-jpg/p196-algorithm/tree/eb9eacc82540dba8743515d5a201f7d4bb8c37f7) | History preserved; candidate status unchanged |
| branch `ci/494839-w20-post50-23` | [0c20449b6957](https://github.com/taco-jpg/p196-algorithm/tree/0c20449b6957b3602e14b71412baa82521c9a1e3) | History preserved; candidate status unchanged |
| branch `ci/494839-w20-predecessor-retry-51629277338` | [a7842ebfc74b](https://github.com/taco-jpg/p196-algorithm/tree/a7842ebfc74bd383b390c66d07fd2092c1526cfc) | Already in main |
| branch `maintenance/archive-parallel-20261223` | [44888d5be88c](https://github.com/taco-jpg/p196-algorithm/tree/44888d5be88c2c21be288d7c1e38f7c08b7dc35e) | Already in main |
| branch `maintenance/archive-queue-reconcile-20261224` | [3cafe2e0e302](https://github.com/taco-jpg/p196-algorithm/tree/3cafe2e0e302f035ebf3366ca58917d7eb3fdb19) | Already in main |
| branch `maintenance/archive-serial-continuation-20261224` | [927b83e1c385](https://github.com/taco-jpg/p196-algorithm/tree/927b83e1c385024e712102d60ddefb2145c33274) | Already in main |
| branch `maintenance/archive-serial-evidence-20261224` | [a739eee035c8](https://github.com/taco-jpg/p196-algorithm/tree/a739eee035c8afcf9070a390c33f3e0fcd39a7f7) | Already in main |
| branch `maintenance/bind-retained-scope-evidence-20261223` | [b9f5fcd5c048](https://github.com/taco-jpg/p196-algorithm/tree/b9f5fcd5c048405c6911424a2156903131160504) | Already in main |
| branch `maintenance/cfa-corrected-scope-20261223` | [7f20009aa6a8](https://github.com/taco-jpg/p196-algorithm/tree/7f20009aa6a8733109ac593740d57d9a2a535654) | Already in main |
| branch `maintenance/charge-quotient-corrected-scope-20261223` | [efd38cbe1471](https://github.com/taco-jpg/p196-algorithm/tree/efd38cbe147185944f2ee059225ee414b6569be9) | Already in main |
| branch `maintenance/full-active-490-scope-20261223` | [55bc77544ec2](https://github.com/taco-jpg/p196-algorithm/tree/55bc77544ec2d0e22f327e8c07747779175149b5) | Already in main |
| branch `maintenance/full-active-7da82f8-20261223` | [e37729992fc3](https://github.com/taco-jpg/p196-algorithm/tree/e37729992fc3482431d17a7e62b885227d069f47) | Already in main |
| branch `maintenance/full-active-a717-scope-20261223` | [7550153f9480](https://github.com/taco-jpg/p196-algorithm/tree/7550153f94807472bd14f5d9e4dcd6a6d94677b0) | Already in main |
| branch `maintenance/organization-final-20261223` | [3552e7c06c84](https://github.com/taco-jpg/p196-algorithm/tree/3552e7c06c849305909e17ac0a299226905c7dc5) | Already in main |
| branch `maintenance/organization-merge-20261223` | [257aebe19801](https://github.com/taco-jpg/p196-algorithm/tree/257aebe19801cdd724cb967dd090de7b46489902) | Already in main |
| branch `maintenance/organization-recovery-20261223` | [5eb00f0992a1](https://github.com/taco-jpg/p196-algorithm/tree/5eb00f0992a164c868d457678687793ce801e683) | Already in main |
| branch `maintenance/organization-recovery-fb4-20261223` | [997feaffcdd0](https://github.com/taco-jpg/p196-algorithm/tree/997feaffcdd07364bd7372ca5bdf70d159cd3799) | Already in main |
| branch `maintenance/paired-end-corrected-scope-20261223` | [1113e2bf63df](https://github.com/taco-jpg/p196-algorithm/tree/1113e2bf63df862486fbf0240aa79b0db4c7403d) | Already in main |
| branch `organize/p196-archive-evidence-17-7c962da3eee9` | [a176759cbf78](https://github.com/taco-jpg/p196-algorithm/tree/a176759cbf78b15d2275e88fe4ed39b9791174b7) | Already in main |
| branch `organize/p196-audited-80eef-7c962da3eee9` | [f77a8ca5ebdd](https://github.com/taco-jpg/p196-algorithm/tree/f77a8ca5ebdd6f8e2e62f689970eb58b3affcfc9) | Already in main |
| branch `organize/p196-candidate-4caf-7c962da3eee9` | [6d65a8afa21b](https://github.com/taco-jpg/p196-algorithm/tree/6d65a8afa21ba01341beec96df552d2ea03e02ef) | Already in main |
| branch `organize/p196-complete-7c962da3eee9` | [0917dc08877b](https://github.com/taco-jpg/p196-algorithm/tree/0917dc08877b51075682104beba7dcd12ceeb643) | Already in main |
| branch `organize/p196-hosted-completion-15-7c962da3eee9` | [696875511bc5](https://github.com/taco-jpg/p196-algorithm/tree/696875511bc5ab8c0d508d26bcd12e0509f4d6e1) | Already in main |
| branch `organize/p196-hosted-concurrent-publication-696a-7c962da3eee9` | [d1630d4e7d6b](https://github.com/taco-jpg/p196-algorithm/tree/d1630d4e7d6b5db101ec2b876e8ec46a6c67706e) | Already in main |
| branch `organize/p196-hosted-current-head-8653-7c962da3eee9` | [623399bb03ec](https://github.com/taco-jpg/p196-algorithm/tree/623399bb03ec4b88b557b6a2aa50718bfbb208a9) | Already in main |
| branch `organize/p196-hosted-end-head-1ee8-2-7c962da3eee9` | [c8da3aa6597e](https://github.com/taco-jpg/p196-algorithm/tree/c8da3aa6597e3d2c5f5a59351b1344b88a735668) | Already in main |
| branch `organize/p196-hosted-end-head-1ee8-7c962da3eee9` | [d121e9769c82](https://github.com/taco-jpg/p196-algorithm/tree/d121e9769c82c0f5ca9fcef9e6302000a2bcba1e) | Already in main |
| branch `organize/p196-hosted-final-audit-7c962da3eee9` | [661f040f02d6](https://github.com/taco-jpg/p196-algorithm/tree/661f040f02d62fd2ee664e984d1affe1af207601) | Already in main |
| branch `organize/p196-hosted-final-ebec-2-7c962da3eee9` | [7cbdaccf5684](https://github.com/taco-jpg/p196-algorithm/tree/7cbdaccf5684568f13efd7bba5dbf211048020ec) | Already in main |
| branch `organize/p196-hosted-final-ebec-7c962da3eee9` | [6b5bade902cd](https://github.com/taco-jpg/p196-algorithm/tree/6b5bade902cd489d874b59c7b4bc79a27bed91c4) | Already in main |
| branch `organize/p196-hosted-head-reconciliation-6cc-2-7c962da3eee9` | [6614e007658c](https://github.com/taco-jpg/p196-algorithm/tree/6614e007658cf2010c84b64035e48406baf1f441) | Already in main |
| branch `organize/p196-hosted-head-reconciliation-6cc-7c962da3eee9` | [6a3c381d70fa](https://github.com/taco-jpg/p196-algorithm/tree/6a3c381d70fa57ca77c64ea1f93565244eecdca8) | Already in main |
| branch `organize/p196-hosted-integration-0409-7c962da3eee9` | [620d9f703e76](https://github.com/taco-jpg/p196-algorithm/tree/620d9f703e763d36b08500b6d5d06236ea4fc3f2) | Already in main |
| branch `organize/p196-hosted-latest-publication-1f25-7c962da3eee9` | [6769aaf6158f](https://github.com/taco-jpg/p196-algorithm/tree/6769aaf6158f8b2076bb46b674bcffd1d606ed03) | Already in main |
| branch `organize/p196-hosted-maintenance-94b-2-7c962da3eee9` | [e60da7f1d00a](https://github.com/taco-jpg/p196-algorithm/tree/e60da7f1d00a4fb4ac28f7edcfdfcadf95342fc6) | Already in main |
| branch `organize/p196-hosted-maintenance-94b-3-7c962da3eee9` | [7056b3c0924f](https://github.com/taco-jpg/p196-algorithm/tree/7056b3c0924fa06ad486a59f955a355de67c7f6e) | Already in main |
| branch `organize/p196-hosted-maintenance-94b-7c962da3eee9` | [a4477a08cfeb](https://github.com/taco-jpg/p196-algorithm/tree/a4477a08cfeb06ef4ef11a7d998b7af0fd13a052) | Already in main |
| branch `organize/p196-hosted-publication-current-7b16-7c962da3eee9` | [e4c9b0596bfe](https://github.com/taco-jpg/p196-algorithm/tree/e4c9b0596bfe1228117ef4d770d34aa56f8cd79a) | Already in main |
| branch `organize/p196-hosted-publication-tail-e4b-7c962da3eee9` | [fa77bbd5477d](https://github.com/taco-jpg/p196-algorithm/tree/fa77bbd5477d22a98c482058253b5d5385e53818) | Already in main |
| branch `organize/p196-hosted-reconcile-92af-7c962da3eee9` | [59c757628973](https://github.com/taco-jpg/p196-algorithm/tree/59c7576289732b505b1609b5e4c021f2b5bc1be4) | Already in main |
| branch `organize/p196-hosted-review-3ba5-7c962da3eee9` | [f94af8002126](https://github.com/taco-jpg/p196-algorithm/tree/f94af8002126b97d10252ea3d2758688badf8613) | Already in main |
| branch `organize/p196-proof-receipt-15-7c962da3eee9` | [857f31e7c868](https://github.com/taco-jpg/p196-algorithm/tree/857f31e7c868e3e19db56267cd7f758ee66741e1) | Already in main |
| branch `organize/p196-proof-receipt-7-7c962da3eee9` | [b381f50600e0](https://github.com/taco-jpg/p196-algorithm/tree/b381f50600e053e2a72ab4d7daa47851ec87a17e) | Already in main |
| branch `organize/p196-query-receipt-2-7c962da3eee9` | [e1eaada14ba2](https://github.com/taco-jpg/p196-algorithm/tree/e1eaada14ba2bc6d5630fc2a8f3c492d37aafbfd) | Already in main |
| branch `organize/p196-recovery-7c962da3eee9` | [1cb713f76cc2](https://github.com/taco-jpg/p196-algorithm/tree/1cb713f76cc26f2fdddc3b4cb9b81a9a5c54720e) | Already in main |
| branch `research/05cba-column-extraction-15416ed6` | [15416ed69f69](https://github.com/taco-jpg/p196-algorithm/tree/15416ed69f699cd9b6aea08275e6f91d765d9d79) | Already in main |
| branch `research/05cba-general-physical` | [9f2af35ee80c](https://github.com/taco-jpg/p196-algorithm/tree/9f2af35ee80c0aa81aa34cc21baa3ea950467c3d) | Already in main |
| branch `research/05cba-general-physical-retry1` | [986779fa8d56](https://github.com/taco-jpg/p196-algorithm/tree/986779fa8d56bf1b3dbb83d6560408b25dc266ab) | Already in main |
| branch `research/05cba-head-arithmetic-repair1` | [65821d492ece](https://github.com/taco-jpg/p196-algorithm/tree/65821d492ecefc0403bce3205843fd4e77895854) | Already in main |
| branch `research/05cba-head-smallwidth-cloud` | [142ad980b381](https://github.com/taco-jpg/p196-algorithm/tree/142ad980b3811ef172f62a92b29fbf1586a203e9) | Already in main |
| branch `research/05cba-head-smallwidth-retry1` | [fc35b34b5176](https://github.com/taco-jpg/p196-algorithm/tree/fc35b34b51768b47fc50de2d4521bfd05cd46cad) | Already in main |
| branch `research/05cba-head-smallwidth-retry2` | [746b08455ec5](https://github.com/taco-jpg/p196-algorithm/tree/746b08455ec5e33563defba445ee6a0a0796a36c) | Already in main |
| branch `research/05cba-head-smallwidth-retry3` | [6c83cb3b0cc3](https://github.com/taco-jpg/p196-algorithm/tree/6c83cb3b0cc37f6ca2c0c4a5ac0058d24f9d59b4) | Already in main |
| branch `research/05cba-prefix-finite-verification` | [9e9574f7c7ce](https://github.com/taco-jpg/p196-algorithm/tree/9e9574f7c7ce57c4799163df489e5aa1fc84d4b6) | Already in main |
| branch `research/05cba-strongphysical-only` | [73eb45261672](https://github.com/taco-jpg/p196-algorithm/tree/73eb4526167276aa9f33711cf35a7093a136d6b9) | Already in main |
| branch `research/05cba-upper-arithmetic` | [05679296de40](https://github.com/taco-jpg/p196-algorithm/tree/05679296de401bdb680d8c1a0d7e508647188a2f) | Already in main |
| branch `research/05cba-upper-arithmetic-repair1` | [7a641c25927f](https://github.com/taco-jpg/p196-algorithm/tree/7a641c25927f313db40d0b550713ef3ccc022b14) | Already in main |
| branch `research/13b-fourstep-byte-export-20261224` | [dd81060aef06](https://github.com/taco-jpg/p196-algorithm/tree/dd81060aef0651ac86b2aa2ae6f3a2d5943689c9) | Already in main |
| branch `research/13b-neutral-absorbed-inlet-recovery-20261224` | [e9db20ec1341](https://github.com/taco-jpg/p196-algorithm/tree/e9db20ec1341003eb39e206d4819c44bbea92b56) | Already in main |
| branch `research/13b-neutral-absorbed-preimage-recovery-20261224` | [05d45869f400](https://github.com/taco-jpg/p196-algorithm/tree/05d45869f400fb7d2f98e8b933771385d75d4859) | Already in main |
| branch `research/13b-neutral-boundary-clock-recovery-20261224` | [27d0b182ce2b](https://github.com/taco-jpg/p196-algorithm/tree/27d0b182ce2b08eaad45f7b8dd55aa4a03a1cbea) | Already in main |
| branch `research/13b-neutral-entering-transport-recovery-20261224` | [cba084ef9c61](https://github.com/taco-jpg/p196-algorithm/tree/cba084ef9c611d0b36506b8165be5ae40ea71a8f) | History preserved; candidate status unchanged |
| branch `research/13b-neutral-forward-box-recovery-20261224` | [7ba9f94622ac](https://github.com/taco-jpg/p196-algorithm/tree/7ba9f94622ac2b50fef75947704c852a46578a47) | Already in main |
| branch `research/13b-neutral-forward-word-v10-offset2-recovery-20261224` | [dbf8b504ff6e](https://github.com/taco-jpg/p196-algorithm/tree/dbf8b504ff6e333aa121311fcff2e1de3063c7ac) | Already in main |
| branch `research/13b-neutral-forward-word-v10-recovery-20261224` | [9c242e736ed8](https://github.com/taco-jpg/p196-algorithm/tree/9c242e736ed8a0672c35f9aaa099821df3670ad7) | Already in main |
| branch `research/13b-neutral-forward-word-v11-offset0-recovery-20261224` | [7bcf0d0b4c13](https://github.com/taco-jpg/p196-algorithm/tree/7bcf0d0b4c13399691809a66ffe03548686e5706) | History preserved; candidate status unchanged |
| branch `research/13b-neutral-fourstep-neighbor-recovery-20261224` | [3567da894941](https://github.com/taco-jpg/p196-algorithm/tree/3567da89494197ede1c3787864d252fe21c506db) | Already in main |
| branch `research/13b-neutral-gain-three-recovery-20261224` | [b1119a4e882f](https://github.com/taco-jpg/p196-algorithm/tree/b1119a4e882f0a8cb99950050e5424997b667f13) | Already in main |
| branch `research/13b-neutral-gain-two-recovery-20261224` | [e3ec9658789a](https://github.com/taco-jpg/p196-algorithm/tree/e3ec9658789a7e4f9fb09a677d0c518ae5a76006) | Already in main |
| branch `research/13b-neutral-left-opening-recovery-20261224` | [9cb6fb11f4b7](https://github.com/taco-jpg/p196-algorithm/tree/9cb6fb11f4b75b84ac3b4ad8f11ed7d9d321fbea) | Already in main |
| branch `research/13b-neutral-left-recognizer-recovery-20261224` | [d907e5e90deb](https://github.com/taco-jpg/p196-algorithm/tree/d907e5e90debb1848068af1d3ce4bcc14d188767) | Already in main |
| branch `research/13b-neutral-odd-absorption-recovery-20261224` | [06ea0b72a700](https://github.com/taco-jpg/p196-algorithm/tree/06ea0b72a700d8b031769bc98a936e391fae4e69) | Already in main |
| branch `research/13b-neutral-positive-predecessor-recovery-20261224` | [8caab8149961](https://github.com/taco-jpg/p196-algorithm/tree/8caab81499614e359f6fa0341f526c9951575a6e) | Already in main |
| branch `research/13b-neutral-predecessor-boundary-cuts-recovery-20261224` | [a64752ccacef](https://github.com/taco-jpg/p196-algorithm/tree/a64752ccaceff22d9e360bce8ca45f4d9fba7527) | History preserved; candidate status unchanged |
| branch `research/13b-neutral-predecessor-trace-recovery-20261224` | [cec822198007](https://github.com/taco-jpg/p196-algorithm/tree/cec82219800735eb3424bbc6d91e48f6a1e3273e) | Already in main |
| branch `research/13b-neutral-prefix818-consumer-recovery-20261224` | [bddfbbf0871a](https://github.com/taco-jpg/p196-algorithm/tree/bddfbbf0871acf564c769f91c76b50cf9028635d) | Already in main |
| branch `research/13b-neutral-right-width4-recovery-20261224` | [b0f0d1f62ffa](https://github.com/taco-jpg/p196-algorithm/tree/b0f0d1f62ffaffbf806c8d3e0f0311a03827ff94) | Already in main |
| branch `research/13b-neutral-right-width5-recovery-20261224` | [8f3b11b1b9eb](https://github.com/taco-jpg/p196-algorithm/tree/8f3b11b1b9eba6790443858b640dc63bee7d82c1) | Already in main |
| branch `research/13b-neutral-right-width6-recovery-20261224` | [6151debc1cb1](https://github.com/taco-jpg/p196-algorithm/tree/6151debc1cb1a12f01330d6b399fa0b02656ae23) | Already in main |
| branch `research/13b-neutral-right6-data-diagnostic-20261224` | [5b396a09962b](https://github.com/taco-jpg/p196-algorithm/tree/5b396a09962b4bc97932ed90389327c67e2fcc3a) | History preserved; candidate status unchanged |
| branch `research/2fda-eight-width6-recovery` | [2ed203d17370](https://github.com/taco-jpg/p196-algorithm/tree/2ed203d173709b94df666ddf56d37954ab487ecb) | Already in main |
| branch `research/2fda-native-symbolic-checkpoint09` | [8caf256ddd34](https://github.com/taco-jpg/p196-algorithm/tree/8caf256ddd34fde8278008f51763c7289e9607c3) | Already in main |
| branch `research/2fda-native-symbolic-checkpoint10` | [fdef0f74e136](https://github.com/taco-jpg/p196-algorithm/tree/fdef0f74e136addd45dd99653ff2d01f91a8ac5f) | History preserved; candidate status unchanged |
| branch `research/2fda-native-symbolic-hosted05` | [4b259f485f02](https://github.com/taco-jpg/p196-algorithm/tree/4b259f485f025a551a10c86149a54ac038b21df4) | Already in main |
| branch `research/2fda-native-symbolic-hosted06` | [77872d60c9ec](https://github.com/taco-jpg/p196-algorithm/tree/77872d60c9ecd3fa0794a54671f34221e444fc51) | Already in main |
| branch `research/2fda-native-symbolic-hosted07` | [33f0ee554196](https://github.com/taco-jpg/p196-algorithm/tree/33f0ee554196f8045c1b81902835ae5cb77ee518) | Already in main |
| branch `research/2fda-native-symbolic-hosted08` | [6180adc3b323](https://github.com/taco-jpg/p196-algorithm/tree/6180adc3b323ccea57334f6d8905f7fd345123fd) | Already in main |
| branch `research/2fda-native-symbolic-hosted09` | [cb93bb687710](https://github.com/taco-jpg/p196-algorithm/tree/cb93bb6877104bd9c4c69a40ecb92c8f33ef7383) | Already in main |
| branch `research/2fda-native-symbolic-hosted10` | [5dfeced59613](https://github.com/taco-jpg/p196-algorithm/tree/5dfeced5961385a091eb9904a9ff3b29f4b98fc2) | History preserved; candidate status unchanged |
| branch `research/3dd-layered-domain-completeness` | [16875a6e89fe](https://github.com/taco-jpg/p196-algorithm/tree/16875a6e89fe1f0b92e3d6ca30607c5145bbc7cb) | Already in main |
| branch `research/3dd-left-tail-completeness` | [f4306ce80c4e](https://github.com/taco-jpg/p196-algorithm/tree/f4306ce80c4e52327d321559344506c567215a62) | Already in main |
| branch `research/41ada-actual196-anchor-normal-form` | [6cc00339b640](https://github.com/taco-jpg/p196-algorithm/tree/6cc00339b64099331f0b67f751a08ff6ade0cad3) | Already in main |
| branch `research/41ada-actual196-anchor-normal-form-n` | [6eb4bbd112b3](https://github.com/taco-jpg/p196-algorithm/tree/6eb4bbd112b33720132e4c063fcc0eaa5addfddd) | Already in main |
| branch `research/41ada-actual196-boolean-certificate` | [4caf3a4c0df0](https://github.com/taco-jpg/p196-algorithm/tree/4caf3a4c0df09ee679f38b08d32ac9ecd78cfc13) | Already in main |
| branch `research/41ada-actual196-dfa-state-padding` | [f53d96cfc871](https://github.com/taco-jpg/p196-algorithm/tree/f53d96cfc8711d27bf2c3088667bcd0af26a66ed) | Already in main |
| branch `research/41ada-actual196-direct-closure` | [dbd645c8a356](https://github.com/taco-jpg/p196-algorithm/tree/dbd645c8a356faa5be7836da2dff9259a4047954) | Already in main |
| branch `research/41ada-actual196-direct22` | [e9d841331871](https://github.com/taco-jpg/p196-algorithm/tree/e9d8413318711a5b00e2f8883049998558b05ed6) | Already in main |
| branch `research/41ada-actual196-direct23` | [34abffe47c91](https://github.com/taco-jpg/p196-algorithm/tree/34abffe47c911fa90502c80cef7849712dc8859e) | Already in main |
| branch `research/41ada-actual196-direct25` | [48c4d7ce5b0b](https://github.com/taco-jpg/p196-algorithm/tree/48c4d7ce5b0b6acfbb197df04d9b8438dfc395ba) | Already in main |
| branch `research/41ada-actual196-direct27` | [1e9ad2ea25ac](https://github.com/taco-jpg/p196-algorithm/tree/1e9ad2ea25ac96bf792bb5d3bc8ad60d27ac073d) | Already in main |
| branch `research/41ada-actual196-direct35` | [c04722d4151e](https://github.com/taco-jpg/p196-algorithm/tree/c04722d4151e3bf6b1dc68d324c58ace89147270) | History preserved; candidate status unchanged |
| branch `research/41ada-actual196-ice20-actions` | [e6beab3895c5](https://github.com/taco-jpg/p196-algorithm/tree/e6beab3895c505afec0bdcaa1b6bf014917bab81) | Already in main |
| branch `research/41ada-actual196-ice21-continuation` | [35928a26f15e](https://github.com/taco-jpg/p196-algorithm/tree/35928a26f15e4ba6f9368d2785b8ec28d20620eb) | Already in main |
| branch `research/41ada-actual196-ice21-recovery` | [d7ddb7199e05](https://github.com/taco-jpg/p196-algorithm/tree/d7ddb7199e055709656210a5d7d3ebe32220c0fc) | Already in main |
| branch `research/41ada-actual196-minimum-states` | [80eef64a4418](https://github.com/taco-jpg/p196-algorithm/tree/80eef64a4418b9874959b45245dcb8f0c3b42cc1) | Already in main |
| branch `research/41ada-actual196-minimum-twenty-one` | [679f0fd3b831](https://github.com/taco-jpg/p196-algorithm/tree/679f0fd3b83168d6055bae55d3933a1ebafd38e7) | Already in main |
| branch `research/41ada-actual196-native-samples` | [0409bfc07c29](https://github.com/taco-jpg/p196-algorithm/tree/0409bfc07c294fedce1efb1ea9cdbd6d319e76ce) | Already in main |
| branch `research/41ada-actual196-native-suffix-core` | [1ee8e0cb5c5f](https://github.com/taco-jpg/p196-algorithm/tree/1ee8e0cb5c5fd0f4b6820926bdc62013a71bba86) | Already in main |
| branch `research/41ada-actual196-native22-checked` | [e686b6a93c41](https://github.com/taco-jpg/p196-algorithm/tree/e686b6a93c411bddbe807b4f51da0db75adf23de) | Already in main |
| branch `research/41ada-actual196-native22-reduction-diagnostic` | [4c4ebda2aa7c](https://github.com/taco-jpg/p196-algorithm/tree/4c4ebda2aa7cee0cdc5e5bfb2489c64daa595567) | Already in main |
| branch `research/41ada-actual196-native22-reduction-stack256` | [530902c86a2c](https://github.com/taco-jpg/p196-algorithm/tree/530902c86a2c0b131318eaccb8f834114b009743) | Already in main |
| branch `research/41ada-actual196-native22-refutation` | [e5429e10fbb1](https://github.com/taco-jpg/p196-algorithm/tree/e5429e10fbb1a608c631d5bdef8c71547724d5c9) | Already in main |
| branch `research/41ada-actual196-native22-trace-data` | [f698fbfd9619](https://github.com/taco-jpg/p196-algorithm/tree/f698fbfd9619b83d250bab302ea1787f2748d472) | Already in main |
| branch `research/41ada-actual196-observations` | [a3142f0c8d4b](https://github.com/taco-jpg/p196-algorithm/tree/a3142f0c8d4b6c71052fbe5fbf3c3313e508e967) | Already in main |
| branch `research/41ada-actual196-positive-samples` | [ebecf62e0830](https://github.com/taco-jpg/p196-algorithm/tree/ebecf62e083034c8faae625e69c190530974ed38) | Already in main |
| branch `research/41ada-actual196-query-assignments` | [120654292790](https://github.com/taco-jpg/p196-algorithm/tree/120654292790a5aa424a0a1052594cfe6ac83430) | Already in main |
| branch `research/41ada-actual196-universal-constraint` | [8c0ff1eabb09](https://github.com/taco-jpg/p196-algorithm/tree/8c0ff1eabb09fd1cbbb7eb8fdb401fbab9a63be6) | Already in main |
| branch `research/41ada-canonical-certificate-completeness` | [e4b55a89c9b4](https://github.com/taco-jpg/p196-algorithm/tree/e4b55a89c9b44d6113286f0e20449848e0c7d1a0) | Already in main |
| branch `research/41ada-direct22-preparation-readback` | [63d7936ff208](https://github.com/taco-jpg/p196-algorithm/tree/63d7936ff208bd71e38a29463f94b64c28645d5e) | Already in main |
| branch `research/41ada-direct22-proof-readback` | [ee10fb7f2714](https://github.com/taco-jpg/p196-algorithm/tree/ee10fb7f271492b4dd714b695bf6c35349e1a3e5) | Already in main |
| branch `research/41ada-direct23-proof-readback` | [a43e54d43dd9](https://github.com/taco-jpg/p196-algorithm/tree/a43e54d43dd9db47c2d58902ee296ca1fa722489) | Already in main |
| branch `research/41ada-direct25-unknown-readback` | [4a6ef435a426](https://github.com/taco-jpg/p196-algorithm/tree/4a6ef435a4260bbfb04d7fbf390dd14138c2b039) | Already in main |
| branch `research/41ada-direct27-unknown-readback` | [bee535d83a18](https://github.com/taco-jpg/p196-algorithm/tree/bee535d83a18b4213177d0c9a24789c7f1dc03eb) | Already in main |
| branch `research/41ada-ice20-artifact-recovery` | [f59c5243a549](https://github.com/taco-jpg/p196-algorithm/tree/f59c5243a54923a88eaa68bf5638a68f2c44afd5) | Already in main |
| branch `research/41ada-lean419-runtime-export` | [93de7115cd30](https://github.com/taco-jpg/p196-algorithm/tree/93de7115cd3005800b0daf5183dd2c0b450e81e7) | Already in main |
| branch `research/41ada-native-closure-factoring` | [c59f068b4c8f](https://github.com/taco-jpg/p196-algorithm/tree/c59f068b4c8fb054de518e8cdaf009494ec62876) | Already in main |
| branch `research/41ada-native-closure-factoring-five` | [8e4a8f3d473a](https://github.com/taco-jpg/p196-algorithm/tree/8e4a8f3d473ae45a01da88a185e617ba1877b4d6) | History preserved; candidate status unchanged |
| branch `research/41ada-native-cnf-clause-completeness` | [7b16b676a887](https://github.com/taco-jpg/p196-algorithm/tree/7b16b676a887cc04a4eef76baf61eee4e063b07e) | Already in main |
| branch `research/41ada-native-encoding-closure-completeness` | [8653bd568362](https://github.com/taco-jpg/p196-algorithm/tree/8653bd568362d4fd2a7a24b14aee5a7453086685) | Already in main |
| branch `research/41ada-native-encoding-safety-completeness` | [1f25df2be667](https://github.com/taco-jpg/p196-algorithm/tree/1f25df2be667bbc9b971016fb356514ea62d5dd8) | Already in main |
| branch `research/41ada-native-source-union-factoring` | [8d66fc9bba28](https://github.com/taco-jpg/p196-algorithm/tree/8d66fc9bba28d271565074de07e5624931c19b44) | Already in main |
| branch `research/41ada-native-vendor-closure-completeness` | [8de09b79c55f](https://github.com/taco-jpg/p196-algorithm/tree/8de09b79c55f3ea0921f434b46855cb6280c5e1d) | Already in main |
| branch `research/41ada-native-vendor-diagnostics` | [a756857cb55b](https://github.com/taco-jpg/p196-algorithm/tree/a756857cb55bc36bb909819861fc36b81e125022) | Already in main |
| branch `research/41ada-native22-canonical-import-recovery` | [97c3d246bd7b](https://github.com/taco-jpg/p196-algorithm/tree/97c3d246bd7bc25abe3897741bc5dc1afb2f2b68) | Already in main |
| branch `research/41ada-native22-clause-binding` | [a92c73d7dc2e](https://github.com/taco-jpg/p196-algorithm/tree/a92c73d7dc2e22ddcfe2d2324a1a93283c28473e) | History preserved; candidate status unchanged |
| branch `research/41ada-native22-core-facts` | [a919609a6192](https://github.com/taco-jpg/p196-algorithm/tree/a919609a6192f8bd14d74a39786d92c21dfc001c) | History preserved; candidate status unchanged |
| branch `research/41ada-native22-rup-composition` | [b97518312d99](https://github.com/taco-jpg/p196-algorithm/tree/b97518312d99b800d77dc0a476a9e1b88025a173) | Already in main |
| branch `research/41ada-native22-rup-transport` | [5da557b2c1ce](https://github.com/taco-jpg/p196-algorithm/tree/5da557b2c1ce78e86e271a7fe8e60def3d960989) | History preserved; candidate status unchanged |
| branch `research/41ada-native22-shared-data` | [581e81017b95](https://github.com/taco-jpg/p196-algorithm/tree/581e81017b950f004abbb347fd427ec31672ddfe) | Already in main |
| branch `research/41ada-recovered1870-suffix-delta` | [f0e019e025ab](https://github.com/taco-jpg/p196-algorithm/tree/f0e019e025abd15140e422a761f528a262f1ab00) | Already in main |
| branch `research/41ada-saved-cnf21-readback` | [e47f6e256bc2](https://github.com/taco-jpg/p196-algorithm/tree/e47f6e256bc296b0f937af2b5c79c4fba6da69ea) | Already in main |
| branch `research/41ada-universal-manifest-compatibility` | [56e192fe259b](https://github.com/taco-jpg/p196-algorithm/tree/56e192fe259b8be1ca12b9601842a6c4fbcdfeb4) | Already in main |
| branch `research/4363-epoch3-route-audit` | [15e4713dba6a](https://github.com/taco-jpg/p196-algorithm/tree/15e4713dba6a291f8d7f7b57b9a776407c89a233) | Already in main |
| branch `research/4363-fifth-scc-review` | [b2d3bab96dc3](https://github.com/taco-jpg/p196-algorithm/tree/b2d3bab96dc3cb978a66ffce1c5383c1912a5b24) | Already in main |
| branch `research/4363-fifth-transfer-review` | [dd778c206158](https://github.com/taco-jpg/p196-algorithm/tree/dd778c2061582e9c1079b6175c13a4b95b08d855) | Already in main |
| branch `research/4363-joint53-bit-projection` | [499af6739bf9](https://github.com/taco-jpg/p196-algorithm/tree/499af6739bf946cc8ae814990c901d0a8fd5059b) | Already in main |
| branch `research/4363-labelled21-manifest-repair` | [cc713a251ed6](https://github.com/taco-jpg/p196-algorithm/tree/cc713a251ed6e2430fbadccc0842a7d8e6a734ab) | Already in main |
| branch `research/4363-outer-fourth53` | [f900e5749cd6](https://github.com/taco-jpg/p196-algorithm/tree/f900e5749cd6e0aba38e1f34936fe3a3fb3d20a1) | History preserved; candidate status unchanged |
| branch `research/4363-outer-joint53-61` | [a7665f7bb60e](https://github.com/taco-jpg/p196-algorithm/tree/a7665f7bb60e7aad973a9381e9bfc01f53bebb62) | Already in main |
| branch `research/4363-outer-second53` | [94b921834d08](https://github.com/taco-jpg/p196-algorithm/tree/94b921834d08a668fdba67f352c8781d37457b70) | Already in main |
| branch `research/4363-outer-second57-window` | [5e10d26d126e](https://github.com/taco-jpg/p196-algorithm/tree/5e10d26d126e7c19fb3a3a5d639d77859c4428a0) | Already in main |
| branch `research/4363-outer-second61` | [1aac69b7aed1](https://github.com/taco-jpg/p196-algorithm/tree/1aac69b7aed15b67a7ae075e9360dd56dd393cdb) | Already in main |
| branch `research/4363-outer-third49` | [40851a9c3ef2](https://github.com/taco-jpg/p196-algorithm/tree/40851a9c3ef23e775739a109646ff48a26d58b90) | Already in main |
| branch `research/4363-outer-third51` | [dd106cd8c887](https://github.com/taco-jpg/p196-algorithm/tree/dd106cd8c8873e38494b5f844541bc37a31ba803) | Already in main |
| branch `research/4363-outer53-consequences` | [5e2c65788a84](https://github.com/taco-jpg/p196-algorithm/tree/5e2c65788a842d3848ce9f3319e04894f2a3d1cb) | Already in main |
| branch `research/4363-t240-acceptance` | [fb4abfdf4e63](https://github.com/taco-jpg/p196-algorithm/tree/fb4abfdf4e63f6650a273a033c53ba3655593bf0) | Already in main |
| branch `research/4363-t240-charge-quotient` | [e89197caefb9](https://github.com/taco-jpg/p196-algorithm/tree/e89197caefb9cf582d85de68a9eca6712e29a28f) | Already in main |
| branch `research/4363-t240-fifth-domains` | [c326b93216cd](https://github.com/taco-jpg/p196-algorithm/tree/c326b93216cd8674fe71f18b1da9e65af77b9a14) | Already in main |
| branch `research/4363-t240-fifth-physical` | [9c8e9ba43ba4](https://github.com/taco-jpg/p196-algorithm/tree/9c8e9ba43ba456f990ae94fceb122184cba15e08) | Already in main |
| branch `research/4363-t240-fifth-rank` | [03e9672dab81](https://github.com/taco-jpg/p196-algorithm/tree/03e9672dab81b6b96ac915f581808584516de6e3) | Already in main |
| branch `research/4363-t240-fourth-column` | [ea9e7f0847c2](https://github.com/taco-jpg/p196-algorithm/tree/ea9e7f0847c2bcb7d2a96fc129c85890b084a721) | Already in main |
| branch `research/4363-t240-inner-publication` | [a65672f05b34](https://github.com/taco-jpg/p196-algorithm/tree/a65672f05b346e41bc05ef7fe42642670a380780) | Already in main |
| branch `research/4363-t240-paired-domains` | [4b8b62761b85](https://github.com/taco-jpg/p196-algorithm/tree/4b8b62761b8542d4ff9657f105fb870eafebecd8) | Already in main |
| branch `research/4363-t240-penultimate` | [f5ea9498e505](https://github.com/taco-jpg/p196-algorithm/tree/f5ea9498e5056b0082499abb8cb1f2e69b3abc7d) | Already in main |
| branch `research/4363-t240-scalar-suffix` | [becb5246df58](https://github.com/taco-jpg/p196-algorithm/tree/becb5246df580cdf1a108cacb4d5fcd212b1276e) | Already in main |
| branch `research/4363-t240-third-column` | [3738dfebe8dc](https://github.com/taco-jpg/p196-algorithm/tree/3738dfebe8dce5fa7331105654ab166bf67f920a) | Already in main |
| branch `research/4363-t72-numeric-return` | [dddad413e379](https://github.com/taco-jpg/p196-algorithm/tree/dddad413e379cf31f215c58509723a573d625a8a) | Already in main |
| branch `research/4363-t72-publication` | [2444c69616bf](https://github.com/taco-jpg/p196-algorithm/tree/2444c69616bf22aed70d623b2cbc2ec0b98e368b) | Already in main |
| branch `research/4363-t72-recovery-audit` | [1d8b451ae0e1](https://github.com/taco-jpg/p196-algorithm/tree/1d8b451ae0e169674a20ce22ad2cbd2ee9fffeaf) | Already in main |
| branch `research/4363-w20-candidate-blocks` | [2d9b650d4d02](https://github.com/taco-jpg/p196-algorithm/tree/2d9b650d4d024e70538c92f19e7246cd2fa02533) | Already in main |
| branch `research/4363-w20-cloud-progress` | [b02648ff2805](https://github.com/taco-jpg/p196-algorithm/tree/b02648ff2805f768054a3284ae4f054132826e53) | Already in main |
| branch `research/4363-w20-gauge-publication` | [fdbc16f0eee0](https://github.com/taco-jpg/p196-algorithm/tree/fdbc16f0eee042a8b7633e38ebad4466c6a4b468) | Already in main |
| branch `research/4363-w20-inner-fourth` | [103234e6d918](https://github.com/taco-jpg/p196-algorithm/tree/103234e6d91869fa76d4da95d3d354b45e49dcbf) | Already in main |
| branch `research/4363-w20-mass-publication` | [3c4b34f0ab86](https://github.com/taco-jpg/p196-algorithm/tree/3c4b34f0ab864c128350d0c3ded26a6cc75b3b70) | Already in main |
| branch `research/4363-w20-phase-mass-publication` | [1102350db5ca](https://github.com/taco-jpg/p196-algorithm/tree/1102350db5ca16b0b680ef6a19a97270f796dd0c) | Already in main |
| branch `research/4363-w20-scalar-gauge` | [8b1740dd7408](https://github.com/taco-jpg/p196-algorithm/tree/8b1740dd74088fb3914d0c55c99989b19e661767) | Already in main |
| branch `research/4363-w20-scalar-t240` | [c7afaf299b3c](https://github.com/taco-jpg/p196-algorithm/tree/c7afaf299b3c3bd110763f0c832916463bc0f683) | Already in main |
| branch `research/4363-w23-fifth-review` | [83e74a756973](https://github.com/taco-jpg/p196-algorithm/tree/83e74a7569734be84f3da0da96c9b1ae0baea332) | Already in main |
| branch `research/4363-w23-mod11-preparation` | [8e0a9a2c9f03](https://github.com/taco-jpg/p196-algorithm/tree/8e0a9a2c9f03db70fbc4b023ec6ab7eae35a7e6e) | Already in main |
| branch `research/494839-current-prefix-control` | [2d5dbe450d2b](https://github.com/taco-jpg/p196-algorithm/tree/2d5dbe450d2b69b80eaf2a1e4dd4a598e11b4e4f) | Already in main |
| branch `research/494839-forward-edge-control` | [83d7788bd0d2](https://github.com/taco-jpg/p196-algorithm/tree/83d7788bd0d259b4573a90fd9014f5b87d6d928c) | Already in main |
| branch `research/494839-forward-profile-control` | [de902e559b4d](https://github.com/taco-jpg/p196-algorithm/tree/de902e559b4d63a4754cccf54a80b51b8fbf6e92) | Already in main |
| branch `research/494839-generic-cache-intake` | [41d96d610937](https://github.com/taco-jpg/p196-algorithm/tree/41d96d610937d22f765216900e8850451f0a0258) | Already in main |
| branch `research/494839-p8-return-reachability` | [176aec86de8f](https://github.com/taco-jpg/p196-algorithm/tree/176aec86de8fc458671e44bfc73cbb11d6b70888) | Already in main |
| branch `research/494839-two-end-support-control` | [6797605104e2](https://github.com/taco-jpg/p196-algorithm/tree/6797605104e22735186e3abd7d2f7f5e1b5251ba) | Already in main |
| branch `research/494839-w20-assembly` | [4901050eb671](https://github.com/taco-jpg/p196-algorithm/tree/4901050eb671f0c420a08b306067d17a4a545f8f) | Already in main |
| branch `research/494839-w20-charge-checkpoint` | [7da82f805fb6](https://github.com/taco-jpg/p196-algorithm/tree/7da82f805fb6e812cc713d81e3aacfa6a2245534) | Already in main |
| branch `research/494839-w20-downstream` | [8d05de82871c](https://github.com/taco-jpg/p196-algorithm/tree/8d05de82871ca7f494be38ad18a9ea26d237f52b) | Already in main |
| branch `research/494839-w20-joint44` | [6bfd23fd0fe3](https://github.com/taco-jpg/p196-algorithm/tree/6bfd23fd0fe3fe4648a942076a1d526ad2e1c8f9) | Already in main |
| branch `research/494839-w20-mod11-control` | [8b77db37fbf7](https://github.com/taco-jpg/p196-algorithm/tree/8b77db37fbf7375a826102b3a07f01430f1fb125) | Already in main |
| branch `research/494839-w20-nine-tail` | [d72e85c121e6](https://github.com/taco-jpg/p196-algorithm/tree/d72e85c121e6f15da095c3b18c9411df2d3555f8) | Already in main |
| branch `research/494839-w20-outer-head` | [e90b4aa665b5](https://github.com/taco-jpg/p196-algorithm/tree/e90b4aa665b53ed9d215c5327150278fee803a95) | Already in main |
| branch `research/494839-w20-paired-ends` | [df040211b2bf](https://github.com/taco-jpg/p196-algorithm/tree/df040211b2bfb2d518ac6ef309928368ec0a9bc9) | Already in main |
| branch `research/494839-w20-predecessor` | [2e63c0020354](https://github.com/taco-jpg/p196-algorithm/tree/2e63c00203543fd28ec3bffc0d5a44b1d162de0f) | Already in main |
| branch `research/494839-w20-prefix` | [c3a1d0aaa473](https://github.com/taco-jpg/p196-algorithm/tree/c3a1d0aaa4736b3d017e3f919722fba2acfc0b2c) | Already in main |
| branch `research/494839-w20-temporal-cuts` | [65cb8de13ad8](https://github.com/taco-jpg/p196-algorithm/tree/65cb8de13ad827a40da7b274e52027d899058864) | Already in main |
| branch `research/494839-w20-triple-checkpoint` | [d96e2ecdf2d3](https://github.com/taco-jpg/p196-algorithm/tree/d96e2ecdf2d3f3df2d2356a574acba162714f756) | Already in main |
| branch `research/494839-w20-verification-intake` | [2e33626720e4](https://github.com/taco-jpg/p196-algorithm/tree/2e33626720e41697bad7245e38bf6d86cac40572) | Already in main |
| branch `research/494839-w20-window-profile` | [205219b2fab5](https://github.com/taco-jpg/p196-algorithm/tree/205219b2fab52535a9e99432fc9f080757d4a296) | Already in main |
| branch `research/494839-w20-window45` | [994dc301e1c1](https://github.com/taco-jpg/p196-algorithm/tree/994dc301e1c169a916224a01116efea0992e0e09) | Already in main |
| branch `research/aaec-canonical-right-constraints-20261224` | [3f9c7b11fd03](https://github.com/taco-jpg/p196-algorithm/tree/3f9c7b11fd03445bef34094afc33fdd6512778e1) | History preserved; candidate status unchanged |
| branch `research/aaec-right228-native-continuation-20261224` | [bb424119b856](https://github.com/taco-jpg/p196-algorithm/tree/bb424119b856328e1d0349539501292a24923157) | Already in main |
| branch `research/aaec-spatial-coherence-recovery-20261224` | [8df6355aaf20](https://github.com/taco-jpg/p196-algorithm/tree/8df6355aaf205402e47f86bcb6fd4283c4a58743) | Already in main |
| branch `research/adb-transparent-offline-20261224` | [428ff1d2de1b](https://github.com/taco-jpg/p196-algorithm/tree/428ff1d2de1b34404ee32a9474398f173da17bb0) | Already in main |
| branch `research/ae709-cylinder10-recovery` | [2b202b49f3d6](https://github.com/taco-jpg/p196-algorithm/tree/2b202b49f3d69ad4c6b8b4064a428934a70f8f24) | Already in main |
| branch `research/ae709-cylinder10-verified` | [2b202b49f3d6](https://github.com/taco-jpg/p196-algorithm/tree/2b202b49f3d69ad4c6b8b4064a428934a70f8f24) | Already in main |
| branch `research/d13-coherent-fourth-ci` | [5e790bc6454c](https://github.com/taco-jpg/p196-algorithm/tree/5e790bc6454c6a2529db6003b95e1b39c113cff0) | Already in main |
| branch `research/d13-continuation-20261224-1431` | [1ab8f92388c2](https://github.com/taco-jpg/p196-algorithm/tree/1ab8f92388c29cbaac331181bd449693b03dce09) | Already in main |
| branch `research/d13-continuation-20261224-1459` | [12d114d48f36](https://github.com/taco-jpg/p196-algorithm/tree/12d114d48f36159bf5436b2feafc25177a892165) | Already in main |
| branch `research/d13-eight-shared-ci` | [1008d5f93a3d](https://github.com/taco-jpg/p196-algorithm/tree/1008d5f93a3d4f77b172f6e3acfcd10d0c2c48c5) | Already in main |
| branch `research/d13-eight-twelve-ci` | [4c2230e6d899](https://github.com/taco-jpg/p196-algorithm/tree/4c2230e6d899c85c130c0c3e545aa4b41857530e) | History preserved; candidate status unchanged |
| branch `research/d13-eight16-ports-ci` | [d439a7427b9f](https://github.com/taco-jpg/p196-algorithm/tree/d439a7427b9fa02079c0460c97415de6aa52881d) | History preserved; candidate status unchanged |
| branch `research/d13-even-four-six-ci` | [44bbb0fee0b7](https://github.com/taco-jpg/p196-algorithm/tree/44bbb0fee0b780a70a5f92397b8ccfbea0bb4a34) | Already in main |
| branch `research/d13-even-nine-five-ci` | [c3bbd08bf977](https://github.com/taco-jpg/p196-algorithm/tree/c3bbd08bf977116aa9d915ad949d95dac28b91cf) | Already in main |
| branch `research/d13-even-nine-interval-ci` | [348579ef6500](https://github.com/taco-jpg/p196-algorithm/tree/348579ef6500c3fbc5f3a56820a1d4c814374ff8) | Already in main |
| branch `research/d13-even-small-jump-ci` | [534dedfef4bd](https://github.com/taco-jpg/p196-algorithm/tree/534dedfef4bd37a59f635205f31a71a3a40afbb2) | Already in main |
| branch `research/d13-even-small-jump-seed` | [f9e2e996a449](https://github.com/taco-jpg/p196-algorithm/tree/f9e2e996a4497457446f234c490ce034a146a69e) | Already in main |
| branch `research/d13-even-ten-ten-zero` | [c15d772c79e4](https://github.com/taco-jpg/p196-algorithm/tree/c15d772c79e4e255356656014a4ecac6d9c772b0) | Already in main |
| branch `research/d13-even-zero-envelope` | [8ca5e5b015e3](https://github.com/taco-jpg/p196-algorithm/tree/8ca5e5b015e35cd972cfdc231f32deb6b82a0d0c) | Already in main |
| branch `research/d13-even-zero-inlet-ci` | [5064d03bf649](https://github.com/taco-jpg/p196-algorithm/tree/5064d03bf649cf59f8aa4212e44fb20c943b07e5) | Already in main |
| branch `research/d13-filtered-cycle-ci` | [becc671734ca](https://github.com/taco-jpg/p196-algorithm/tree/becc671734caa1d5ec79c6a6dfeba57eefa5796d) | Already in main |
| branch `research/d13-finite-physical-triple-ci` | [0e6a98f4026a](https://github.com/taco-jpg/p196-algorithm/tree/0e6a98f4026ad51c864318210a56b14d476b8790) | History preserved; candidate status unchanged |
| branch `research/d13-first-cell-boundary` | [9f3057e67f5c](https://github.com/taco-jpg/p196-algorithm/tree/9f3057e67f5c57bee3fb591f518f4ea9919f631b) | Already in main |
| branch `research/d13-first228-diagnostic` | [dc4b863121dc](https://github.com/taco-jpg/p196-algorithm/tree/dc4b863121dcf7860210db59050afa194c1305dc) | Already in main |
| branch `research/d13-first228-fields-ci` | [338cef0a8b02](https://github.com/taco-jpg/p196-algorithm/tree/338cef0a8b02878359ccee612c9767b19551f184) | Already in main |
| branch `research/d13-four-step-turn-ci` | [db6b1b08e4d3](https://github.com/taco-jpg/p196-algorithm/tree/db6b1b08e4d32106f3ad9622179aa36014de348a) | Already in main |
| branch `research/d13-fourstep-object-publication` | [9d6fff7c7eaf](https://github.com/taco-jpg/p196-algorithm/tree/9d6fff7c7eaf84e1f6a6566ae450ba94583311ac) | Already in main |
| branch `research/d13-high-inlet-literal-ci` | [89eed39d653b](https://github.com/taco-jpg/p196-algorithm/tree/89eed39d653bd3a67c7afaff2baa41cfe9f03f6d) | History preserved; candidate status unchanged |
| branch `research/d13-nine-pair-boundary` | [74e190bbac00](https://github.com/taco-jpg/p196-algorithm/tree/74e190bbac0089c3ddb9f4f3553687121dbba238) | Already in main |
| branch `research/d13-nine-pair-ci` | [461875326ad9](https://github.com/taco-jpg/p196-algorithm/tree/461875326ad952beafceb7d8b1cd2a838c54373d) | Already in main |
| branch `research/d13-path-left13-integration` | [ad1d9423c15e](https://github.com/taco-jpg/p196-algorithm/tree/ad1d9423c15ee8d83b6d5d8b3b00d42006daa8de) | Already in main |
| branch `research/d13-predecessor-ports-ci` | [6679e2929d76](https://github.com/taco-jpg/p196-algorithm/tree/6679e2929d7611cb9d4bd783bef81be9317d5238) | History preserved; candidate status unchanged |
| branch `research/d13-shared-predecessor` | [d905ea070fc8](https://github.com/taco-jpg/p196-algorithm/tree/d905ea070fc8f8a5e812ca84d95923c7770ee715) | Already in main |
| branch `research/d13-six-row-hosted-ci` | [680d6dadeb7d](https://github.com/taco-jpg/p196-algorithm/tree/680d6dadeb7d48667e3c60fdb31822280999c57f) | Already in main |
| branch `research/d13-spatial4-left-main-ci` | [c9c8b5ccae35](https://github.com/taco-jpg/p196-algorithm/tree/c9c8b5ccae35a970c5109e6a4d5edcc5581427ca) | Already in main |
| branch `research/d13-spatial4-local-replay` | [6266297a47ac](https://github.com/taco-jpg/p196-algorithm/tree/6266297a47ac908998533a0c0f3ab554a4d0980d) | Already in main |
| branch `research/d13-spatial4-phase45-ci` | [ca5bcfcfcb64](https://github.com/taco-jpg/p196-algorithm/tree/ca5bcfcfcb64e1d7127a2552a8e13760b4e266ea) | Already in main |
| branch `research/d13-stationary-triple-ci` | [679caa801db3](https://github.com/taco-jpg/p196-algorithm/tree/679caa801db3ecbd3ba83818b6d5168efa4a6003) | Already in main |
| branch `research/d64b-173-combined-gates` | [fb97c3a45929](https://github.com/taco-jpg/p196-algorithm/tree/fb97c3a45929884ab6883676d0530749b93bbb14) | Already in main |
| branch `research/d64b-173-fifth-alphabet` | [1a4fe756c702](https://github.com/taco-jpg/p196-algorithm/tree/1a4fe756c70241504d49a52ffee7bea54a85cb7c) | Already in main |
| branch `research/d64b-173-fifth-alphabet-artifact-validation` | [8bb15378deb7](https://github.com/taco-jpg/p196-algorithm/tree/8bb15378deb764246ab25522b09eae507c1e6e06) | Already in main |
| branch `research/d64b-173-fifth-cuts` | [8992031ede27](https://github.com/taco-jpg/p196-algorithm/tree/8992031ede27940efe7bc4bcc2d86b36f8a8d673) | Already in main |
| branch `research/d64b-173-fifth-cuts-artifact-validation` | [06af1adde22f](https://github.com/taco-jpg/p196-algorithm/tree/06af1adde22feeae8ddf3cddba15d3d78610dbc7) | Already in main |
| branch `research/d64b-173-odd-fourths-evidence` | [44520b6417e6](https://github.com/taco-jpg/p196-algorithm/tree/44520b6417e61d0f94859147f3da797b84dcad80) | Already in main |
| branch `research/d64b-173-odd-fourths-gates` | [f9883bc10d6d](https://github.com/taco-jpg/p196-algorithm/tree/f9883bc10d6da103bc6926d45f8b8076b8d8a455) | Already in main |
| branch `research/d64b-173-refined-alphabet` | [06c435d89465](https://github.com/taco-jpg/p196-algorithm/tree/06c435d894656497b923f80a86f185a16f0d0e36) | Already in main |
| branch `research/d64b-173-refined65-alphabet` | [f4112e181f76](https://github.com/taco-jpg/p196-algorithm/tree/f4112e181f7688f3eea212a598c062d92a56ecab) | Already in main |
| branch `research/d64b-173-refined65-alphabet-artifact-validation` | [2bb7f3c236d1](https://github.com/taco-jpg/p196-algorithm/tree/2bb7f3c236d1f5cd36360df135d83602a3537cd8) | Already in main |
| branch `research/d64b-173-seven-pairs` | [a140b36a2cf5](https://github.com/taco-jpg/p196-algorithm/tree/a140b36a2cf574c679d578e1b868fb1af1b301b2) | Already in main |
| branch `research/d64b-173-seven-pairs-evidence` | [6ab3a7d7a91e](https://github.com/taco-jpg/p196-algorithm/tree/6ab3a7d7a91e4fce53b4ea10eb0ed124e87f3293) | Already in main |
| branch `research/d64b-173-six-lower-boundary` | [bd7e77274475](https://github.com/taco-jpg/p196-algorithm/tree/bd7e772744759a1f789a003dfe96fe5b508c8e24) | Already in main |
| branch `research/d64b-173-six-lower-boundary-artifact-validation` | [fb32b3200f33](https://github.com/taco-jpg/p196-algorithm/tree/fb32b3200f33a88c11610ebf74df41d8a998f811) | Already in main |
| branch `research/d64b-173-sixth` | [e9020acf5570](https://github.com/taco-jpg/p196-algorithm/tree/e9020acf55704ded2204ce3b582cf3039c1e2dcf) | Already in main |
| branch `research/d64b-173-sixth-all-widths` | [5d3bb852a214](https://github.com/taco-jpg/p196-algorithm/tree/5d3bb852a2149c22304a5b0c4672889c66f65633) | Already in main |
| branch `research/d64b-173-sixth-alphabet` | [82f9df7820ac](https://github.com/taco-jpg/p196-algorithm/tree/82f9df7820ac3ee6eabc6ea4e84e7bcaca33311a) | Already in main |
| branch `research/d64b-173-sixth-artifact-validation` | [753b55480011](https://github.com/taco-jpg/p196-algorithm/tree/753b55480011825b20603bd6b4fcf731b43ff8a7) | Already in main |
| branch `research/d64b-173-sixth-coupled` | [12b47fada5af](https://github.com/taco-jpg/p196-algorithm/tree/12b47fada5afd309810acc223b7e470d15fd3e9c) | Already in main |
| branch `research/d64b-173-sixth-coupled-artifact-validation` | [7253c388ff78](https://github.com/taco-jpg/p196-algorithm/tree/7253c388ff7852a24e7e89a52d1cbce56711fcfd) | Already in main |
| branch `research/d64b-173-sixth-six` | [900c9b31d10c](https://github.com/taco-jpg/p196-algorithm/tree/900c9b31d10ce820be8b998a79785ec74197b1b8) | Already in main |
| branch `research/d64b-173-sixth-six-all-widths` | [84b8ab86933e](https://github.com/taco-jpg/p196-algorithm/tree/84b8ab86933e4d3f62a5c12fcfe7862fab53dba2) | Already in main |
| branch `research/d64b-173-sixth-six-all-widths-artifact-validation` | [918b2d31c9f4](https://github.com/taco-jpg/p196-algorithm/tree/918b2d31c9f439b82a4e986695b99a5ac0ff6be8) | Already in main |
| branch `research/d64b-173-sixth-six-artifact-validation` | [6d9c620abb35](https://github.com/taco-jpg/p196-algorithm/tree/6d9c620abb3523c5a0d5718300f167a4e271f3ca) | Already in main |
| branch `research/d64b-817-evidence-recovery` | [d237970ee0f6](https://github.com/taco-jpg/p196-algorithm/tree/d237970ee0f68b24ced46e4ecf4dc64f1a138b81) | Already in main |
| branch `research/d64b-carry-prefix-gates-cfa00c67` | [d5ee85861857](https://github.com/taco-jpg/p196-algorithm/tree/d5ee858618573ea980238c14a4651a2cc8ab4bed) | Already in main |
| branch `research/d64b-closing173-fifths` | [7653a00208c2](https://github.com/taco-jpg/p196-algorithm/tree/7653a00208c21a941a4730bd852a5534e82e2a8a) | Already in main |
| branch `research/d64b-closing174` | [1762c16ce2a4](https://github.com/taco-jpg/p196-algorithm/tree/1762c16ce2a43ddc1fda3a74f8e61d50123714f8) | Already in main |
| branch `research/d64b-closing174-fifth-even` | [b8ffe52c9723](https://github.com/taco-jpg/p196-algorithm/tree/b8ffe52c9723fcaa1200329e94db9c1350862df8) | Already in main |
| branch `research/d64b-closing174-five-residual` | [5629f6a465b7](https://github.com/taco-jpg/p196-algorithm/tree/5629f6a465b7dd03281eae83217ab9ffeb2d3d05) | Already in main |
| branch `research/d64b-closing174-five-residual-artifact-validation` | [c206d5c593eb](https://github.com/taco-jpg/p196-algorithm/tree/c206d5c593ebaf772dd2547636702b4ccfaa90b1) | Already in main |
| branch `research/d64b-closing174-minimal-even` | [c6f4ee819a42](https://github.com/taco-jpg/p196-algorithm/tree/c6f4ee819a42cf4ceb57ba4abe569b1392797522) | Already in main |
| branch `research/d64b-closing174-minimal-even-artifact-validation` | [887a28fd4245](https://github.com/taco-jpg/p196-algorithm/tree/887a28fd42451786ad6b41ca6bda7ee97fed66ec) | Already in main |
| branch `research/d64b-closing174-odd-next` | [19c36b3b55cf](https://github.com/taco-jpg/p196-algorithm/tree/19c36b3b55cf43f04f1219b294708c9fd2a31234) | Already in main |
| branch `research/d64b-closing174-odd-next-artifact-validation` | [e084aa7eff00](https://github.com/taco-jpg/p196-algorithm/tree/e084aa7eff00c3622d22f99ca2ea3e52588f5db0) | Already in main |
| branch `research/d64b-closing174-odd-strict` | [b49cd4084c39](https://github.com/taco-jpg/p196-algorithm/tree/b49cd4084c395257327dfd1fa29d096bf2add0e1) | Already in main |
| branch `research/d64b-closing174-odd-strict-artifact-validation` | [506449521fe8](https://github.com/taco-jpg/p196-algorithm/tree/506449521fe84f0299a5d05b552d22347acc7cfd) | Already in main |
| branch `research/d64b-closing174-strict-even` | [0c093a1c0158](https://github.com/taco-jpg/p196-algorithm/tree/0c093a1c0158408688dff50552eef6cf18490bf1) | Already in main |
| branch `research/d64b-closing174-strict-even-artifact-validation` | [cfd4555ad3ee](https://github.com/taco-jpg/p196-algorithm/tree/cfd4555ad3eea2a6d8d4e3bccec7e2e6467709c5) | Already in main |
| branch `research/d64b-closing856-eight-edges` | [d056591ba09e](https://github.com/taco-jpg/p196-algorithm/tree/d056591ba09ea75ae5831b4ff340eecc5c378da2) | History preserved; candidate status unchanged |
| branch `research/d64b-closing856-eight-edges-artifact-validation` | [88411fbaf7ea](https://github.com/taco-jpg/p196-algorithm/tree/88411fbaf7ea78af507ce3fa3a8c647b826aeec7) | History preserved; candidate status unchanged |
| branch `research/d64b-closing856-fifth` | [9d7ca2c1c51d](https://github.com/taco-jpg/p196-algorithm/tree/9d7ca2c1c51d4572cc10f7da3a7f6d70fcec13d1) | Already in main |
| branch `research/d64b-closing856-fifth-artifact-validation` | [7a386617dd93](https://github.com/taco-jpg/p196-algorithm/tree/7a386617dd93229471cfeec8080807a89a31f09a) | Already in main |
| branch `research/d64b-closing856-four-edges` | [100e33914bd8](https://github.com/taco-jpg/p196-algorithm/tree/100e33914bd85cd385305e99c236c3ce4d94034c) | Already in main |
| branch `research/d64b-closing856-four-edges-artifact-validation` | [f3bf594d277d](https://github.com/taco-jpg/p196-algorithm/tree/f3bf594d277d339874f0fdb87cd240b460222c8b) | Already in main |
| branch `research/d64b-closing856-six-edges` | [45933d56faad](https://github.com/taco-jpg/p196-algorithm/tree/45933d56faaddacade450879e670f7a6c563c488) | History preserved; candidate status unchanged |
| branch `research/d64b-closing856-six-edges-artifact-validation` | [4ec2019837a6](https://github.com/taco-jpg/p196-algorithm/tree/4ec2019837a660e7bb29a55a579c9cd273a94f4e) | History preserved; candidate status unchanged |
| branch `research/d64b-head18-pair-gates` | [c3b507568b13](https://github.com/taco-jpg/p196-algorithm/tree/c3b507568b137723f8f0f5c16dcd2c12cee039cf) | Already in main |
| branch `research/d64b-head18-width-five` | [512a09daa7ec](https://github.com/taco-jpg/p196-algorithm/tree/512a09daa7ec7a40f14c756455ea0cf610a77487) | Already in main |
| branch `research/d64b-head18-width-five-artifact-validation` | [a544cd2cdf91](https://github.com/taco-jpg/p196-algorithm/tree/a544cd2cdf913ac41b817cf7298e05c79e81fc89) | History preserved; candidate status unchanged |
| branch `research/d64b-head18-width-four` | [599d8a134a7a](https://github.com/taco-jpg/p196-algorithm/tree/599d8a134a7a4c494821c7d4eae6b41fc18271e9) | Already in main |
| branch `research/d64b-head18-width-four-artifact-validation` | [f413370e284c](https://github.com/taco-jpg/p196-algorithm/tree/f413370e284c787aca4c23418e260eaf1d40cf86) | Already in main |
| branch `research/d64b-paired-row-runtime` | [1aaa43f7fd53](https://github.com/taco-jpg/p196-algorithm/tree/1aaa43f7fd53ae80d44247d236d7ced5eb55d1f6) | Already in main |
| branch `research/d64b-paired-row-support` | [4c9d15c1674c](https://github.com/taco-jpg/p196-algorithm/tree/4c9d15c1674ceb83f66ae0a158a1d8dacc60498f) | Already in main |
| branch `research/d64b-prefix1741311-reuse` | [485720f4bb06](https://github.com/taco-jpg/p196-algorithm/tree/485720f4bb06d52e37380827a1ec0365df5a8683) | History preserved; candidate status unchanged |
| branch `research/d64b-prefix1741311-reuse-artifact-validation` | [bf3d5e63839e](https://github.com/taco-jpg/p196-algorithm/tree/bf3d5e63839e0525e97a4cabfac9e31df1955f0f) | History preserved; candidate status unchanged |
| branch `research/d64b-prefix1741312-reuse` | [d984cf14bcab](https://github.com/taco-jpg/p196-algorithm/tree/d984cf14bcab279c0c048bc3c48672d0dadd4e19) | History preserved; candidate status unchanged |
| branch `research/d64b-prefix1741313-reuse` | [b0fff9493bbd](https://github.com/taco-jpg/p196-algorithm/tree/b0fff9493bbdfcef129c4a0b54a754b2d5886cf5) | History preserved; candidate status unchanged |
| branch `research/d64b-prefix1741313-reuse-artifact-validation` | [f760e7cad4e0](https://github.com/taco-jpg/p196-algorithm/tree/f760e7cad4e0f648186dcc1d28300b05e8f280cb) | History preserved; candidate status unchanged |
| branch `research/d64b-prefix174131418` | [5bf7b54851cf](https://github.com/taco-jpg/p196-algorithm/tree/5bf7b54851cfb127c3f49ec8c786c898410a36ad) | History preserved; candidate status unchanged |
| branch `research/d64b-prefix174131418-artifact-validation` | [5f48e32cc598](https://github.com/taco-jpg/p196-algorithm/tree/5f48e32cc598afb8ecb6ba60d502eb32edbe0a93) | History preserved; candidate status unchanged |
| branch `research/d64b-prefix174139-evidence` | [07974e839154](https://github.com/taco-jpg/p196-algorithm/tree/07974e8391548234fa2ab23d82b98ecc0a492d68) | Already in main |
| branch `research/d64b-prefix174139-gates` | [57e2df84de09](https://github.com/taco-jpg/p196-algorithm/tree/57e2df84de09c3709393503a429017c8b4abac8d) | Already in main |
| branch `research/d64b-prefix818-artifact-validation` | [5b3bbec973c3](https://github.com/taco-jpg/p196-algorithm/tree/5b3bbec973c3899b80f222e35bd07eb4464e803d) | Already in main |
| branch `research/d64b-prefix818-diagnostic-51578825036` | [34adc2915950](https://github.com/taco-jpg/p196-algorithm/tree/34adc2915950a01cbf98d760d0090563d87874b0) | Already in main |
| branch `research/d64b-prefix818-failed-module-diagnostics` | [2162c8900cd4](https://github.com/taco-jpg/p196-algorithm/tree/2162c8900cd456ac1c416ef9aa620dfd44c77cff) | Already in main |
| branch `research/d64b-prefix818-gates` | [3d371518700d](https://github.com/taco-jpg/p196-algorithm/tree/3d371518700d57d38bb72b85242fc3a4f616e8e9) | Already in main |
| branch `research/d64b-prefix856744545-artifact-validation` | [388b002eecd2](https://github.com/taco-jpg/p196-algorithm/tree/388b002eecd20ab13e7af27bdaff9b93e368dc81) | Already in main |
| branch `research/d64b-prefix856744545-gates` | [cc8c5a7abb2a](https://github.com/taco-jpg/p196-algorithm/tree/cc8c5a7abb2ae830d0dade78f451d7bd149465ae) | Already in main |
| branch `research/direct196-a-consumer-5c8c105226cc` | [b22aec9e3fb2](https://github.com/taco-jpg/p196-algorithm/tree/b22aec9e3fb24a372f956535e3ce1804ea1648ae) | Already in main |
| branch `research/direct196-b-consumer-5c8c105226cc` | [893961c2f0c6](https://github.com/taco-jpg/p196-algorithm/tree/893961c2f0c6c94d58d3ccc1660148dd6805d317) | Already in main |
| branch `research/direct196-b-gate2-5c8c105226cc` | [49f57e72430a](https://github.com/taco-jpg/p196-algorithm/tree/49f57e72430a399a41c66d2f1700127838514928) | History preserved; candidate status unchanged |
| branch `research/direct196-odd-intake-5c8c105226cc` | [313da1b0c928](https://github.com/taco-jpg/p196-algorithm/tree/313da1b0c928dfe5eefff9d28fc48ac92f30eae6) | Already in main |
| branch `research/direct196-odd-overflow-5c8c105226cc` | [d822342e4670](https://github.com/taco-jpg/p196-algorithm/tree/d822342e4670dc0c40f40fa6c816969b565d3725) | Already in main |
| branch `research/direct196-overflow-e764` | [3be5df40d01b](https://github.com/taco-jpg/p196-algorithm/tree/3be5df40d01b1b7a2583097fac19ecb983d4adf2) | Already in main |
| branch `research/e8-eight-head-recovery` | [e60d5c7cf10a](https://github.com/taco-jpg/p196-algorithm/tree/e60d5c7cf10a0acf04f386a4697409d1cc27a104) | Already in main |
| branch `research/e8-native-certificates` | [e49ad3290fe6](https://github.com/taco-jpg/p196-algorithm/tree/e49ad3290fe6b9f174b0b06c6831ed0a0ed69baa) | History preserved; candidate status unchanged |
| branch `research/e8-prefix-certificate-recovery` | [e784ea48d440](https://github.com/taco-jpg/p196-algorithm/tree/e784ea48d44000e133e8ad202c1ad2782fb73454) | History preserved; candidate status unchanged |
| branch `research/e8-prefix-lift` | [8a4befbde3cb](https://github.com/taco-jpg/p196-algorithm/tree/8a4befbde3cb808e83ac470d0ae6cdf4e139331d) | Already in main |
| branch `research/e8-prefix304` | [48622bc8a47e](https://github.com/taco-jpg/p196-algorithm/tree/48622bc8a47e70c380290c23343fda859cbda416) | Already in main |
| branch `research/e8-runtime-artifact-parts` | [65f6a00d8c89](https://github.com/taco-jpg/p196-algorithm/tree/65f6a00d8c896cb4b0bfdda6dbed04e668cd1b16) | Already in main |
| branch `research/e8-runtime-checkout-export` | [64b33f91b120](https://github.com/taco-jpg/p196-algorithm/tree/64b33f91b1209f786f9252980b3fabf8b201c6f8) | Already in main |
| branch `research/e8-saved-rank-source-export` | [692d8a131b10](https://github.com/taco-jpg/p196-algorithm/tree/692d8a131b1009d21e4c3693e2e8c7be453787c6) | Already in main |
| branch `research/f86-6af-checkpoint-source-recovery-20261224` | [5040f2de6438](https://github.com/taco-jpg/p196-algorithm/tree/5040f2de6438db10d2f9415164d3902ab083e620) | History preserved; candidate status unchanged |
| branch `research/f86-base3552-review-20261224` | [3fa212e2f1ce](https://github.com/taco-jpg/p196-algorithm/tree/3fa212e2f1ce5cb75dd1bc2d5cd7b4e0a6270627) | Already in main |
| branch `research/f86-cap-dynamics-width-20261224` | [6e319fd4ab9a](https://github.com/taco-jpg/p196-algorithm/tree/6e319fd4ab9a2e3304c352292c1ef65419094be3) | Already in main |
| branch `research/f86-cap-evidence-readback-20261224` | [6e8c0170adc8](https://github.com/taco-jpg/p196-algorithm/tree/6e8c0170adc850a32a3e266dbba2dd77f03f9e46) | Already in main |
| branch `research/f86-cap-fixed-source-20261224` | [4ad466e03574](https://github.com/taco-jpg/p196-algorithm/tree/4ad466e035741df9de6412af6dc5e429517884b5) | History preserved; candidate status unchanged |
| branch `research/f86-cap-outcomes-readback-20261224` | [653b74956c39](https://github.com/taco-jpg/p196-algorithm/tree/653b74956c3918b9f245cb24b6fea7a0f30d0d34) | Already in main |
| branch `research/f86-cap-readback-evidence-20261224` | [942e881956aa](https://github.com/taco-jpg/p196-algorithm/tree/942e881956aae5d149b98593b2b51bb7795a4f28) | Already in main |
| branch `research/f86-cap-structural-20261224` | [3f5582214dcf](https://github.com/taco-jpg/p196-algorithm/tree/3f5582214dcf6f1de7cf2fd52ed630ad64f7bd50) | Already in main |
| branch `research/f86-cap-structural-repair-20261224` | [ecfabd96aa9f](https://github.com/taco-jpg/p196-algorithm/tree/ecfabd96aa9ff9c725395cefe929617ae7c60752) | Already in main |
| branch `research/f86-cap-structural-repair2-20261224` | [9d3a12caec9e](https://github.com/taco-jpg/p196-algorithm/tree/9d3a12caec9eacc3d1dc7ab1a2e8d1edff3edce8) | Already in main |
| branch `research/f86-closing-failed-source-evidence-20261224` | [0209e791b8eb](https://github.com/taco-jpg/p196-algorithm/tree/0209e791b8eb1763feb513e55b76d068636b0d9d) | Already in main |
| branch `research/f86-closing-failure-readback-20261224` | [a1840fed7b7e](https://github.com/taco-jpg/p196-algorithm/tree/a1840fed7b7e0c8627ced6b23fd020480c5d5eb7) | Already in main |
| branch `research/f86-continuation-checkpoint-v11-20261224` | [23cbed40fe72](https://github.com/taco-jpg/p196-algorithm/tree/23cbed40fe72d73a69327c8a29aef075eeb25229) | Already in main |
| branch `research/f86-continuation-checkpoint-v12-20261224` | [fc341622a26a](https://github.com/taco-jpg/p196-algorithm/tree/fc341622a26a5c831fd0a3194f73a3d200defc06) | Already in main |
| branch `research/f86-continuation-checkpoint-v13-20261224` | [dc55dfae2930](https://github.com/taco-jpg/p196-algorithm/tree/dc55dfae2930b42fbb222970f062ece4c9361811) | Already in main |
| branch `research/f86-full684-pair-countercycle-gate-20261224` | [4ab39f033f44](https://github.com/taco-jpg/p196-algorithm/tree/4ab39f033f4460e769293ae9b668443da6088d72) | Already in main |
| branch `research/f86-full684-pair-prefix-evidence-20261224` | [b899498f7491](https://github.com/taco-jpg/p196-algorithm/tree/b899498f7491cacb0e410b64736a9837638f3f5e) | Already in main |
| branch `research/f86-independent-evidence-audit-20261224` | [c7ffce97ded0](https://github.com/taco-jpg/p196-algorithm/tree/c7ffce97ded089c9cd6b6cfa3565827366eb00aa) | Already in main |
| branch `research/f86-left-five-exclusion-20261224` | [a1d1a331d8cf](https://github.com/taco-jpg/p196-algorithm/tree/a1d1a331d8cf4ec2c9cf75fc95f07f1f824b6ef6) | Already in main |
| branch `research/f86-left-head-nine-20261224` | [094ef1239b36](https://github.com/taco-jpg/p196-algorithm/tree/094ef1239b3605840473bf7260c680114d89de56) | Already in main |
| branch `research/f86-left-prefix818-reuse-20261224` | [4d0af02913ee](https://github.com/taco-jpg/p196-algorithm/tree/4d0af02913ee3ea58b8e1fb1660b14eb4049fc59) | Already in main |
| branch `research/f86-left-prefix818-reuse-repair1-20261224` | [03435881d2b1](https://github.com/taco-jpg/p196-algorithm/tree/03435881d2b14d2d17ba54a385e5be6e7750324e) | Already in main |
| branch `research/f86-left-sixteen-width-20261224` | [b7e4ada4789d](https://github.com/taco-jpg/p196-algorithm/tree/b7e4ada4789d47c9209004d5e95c58ac6f764a15) | Already in main |
| branch `research/f86-left-sixteen-width-repair1-20261224` | [2e70128ec8d7](https://github.com/taco-jpg/p196-algorithm/tree/2e70128ec8d78699d8f6b46a99c091c9eb0931ed) | Already in main |
| branch `research/f86-left5-s0h8-calibration-20261224` | [02fe61b21069](https://github.com/taco-jpg/p196-algorithm/tree/02fe61b21069b44d9c97080194dcde100df28e2c) | Already in main |
| branch `research/f86-left5-s0h8-calibration-repair1-20261224` | [9929308516f9](https://github.com/taco-jpg/p196-algorithm/tree/9929308516f94d1a8a168154ecd4d8bcb36ef82d) | Already in main |
| branch `research/f86-left5-s0h8-calibration-repair2-20261224` | [92e24a4b6a22](https://github.com/taco-jpg/p196-algorithm/tree/92e24a4b6a228f71a5abdfa21080ca65dffe8fa7) | Already in main |
| branch `research/f86-left9-right23-publication-resume-20261224` | [37613081f8aa](https://github.com/taco-jpg/p196-algorithm/tree/37613081f8aaee0fdba61f9f45ff22984f0168a8) | Already in main |
| branch `research/f86-middle-lap-20261224` | [80d7c0b75741](https://github.com/taco-jpg/p196-algorithm/tree/80d7c0b757415c657b6678225a7f57158b365359) | Already in main |
| branch `research/f86-offline-recovery-20261224` | [fe0ea07c4a87](https://github.com/taco-jpg/p196-algorithm/tree/fe0ea07c4a87bbada61c2bf3ac507e5bcfd4e074) | Already in main |
| branch `research/f86-periodic-return-20261224` | [48a979dae930](https://github.com/taco-jpg/p196-algorithm/tree/48a979dae930eec1b7928800d04e19d2362f6332) | Already in main |
| branch `research/f86-quad-hosted-20261224` | [1f69f31ab490](https://github.com/taco-jpg/p196-algorithm/tree/1f69f31ab490055706f831fcf9c272fc4d527488) | History preserved; candidate status unchanged |
| branch `research/f86-quad-outcome-readback-20261224` | [b2e37360b799](https://github.com/taco-jpg/p196-algorithm/tree/b2e37360b799e850357f558e6fa19ec383111770) | History preserved; candidate status unchanged |
| branch `research/f86-right-closing-combined-20261224` | [fc535c5e28ba](https://github.com/taco-jpg/p196-algorithm/tree/fc535c5e28ba9de5b3b4aae8e016fc881a71df79) | Already in main |
| branch `research/f86-right-closing-repair1-gate-20261224` | [d0fd43c56a13](https://github.com/taco-jpg/p196-algorithm/tree/d0fd43c56a13228cfaadacb3d3a68e0ea72a03a6) | Already in main |
| branch `research/f86-right-closing-repair2-gate-20261224` | [164bd1eb1cf9](https://github.com/taco-jpg/p196-algorithm/tree/164bd1eb1cf91acc8207a9cdb83943133154f9e9) | Already in main |
| branch `research/f86-right-eight-failure-evidence-20261224` | [7ac8cd804b0e](https://github.com/taco-jpg/p196-algorithm/tree/7ac8cd804b0e84d6f53e138d2b715efa01c31c78) | Already in main |
| branch `research/f86-right-eight-repair-evidence-20261224` | [e6bc9d428885](https://github.com/taco-jpg/p196-algorithm/tree/e6bc9d4288851e50524f954ece8da5cca5460d57) | Already in main |
| branch `research/f86-right-exterior-20261224` | [16cb6e4b64a7](https://github.com/taco-jpg/p196-algorithm/tree/16cb6e4b64a716483dccb1caccbea9b4bd026d74) | Already in main |
| branch `research/f86-right-exterior-evidence-20261224` | [c9601a420643](https://github.com/taco-jpg/p196-algorithm/tree/c9601a42064352c4e8291feb287365b8a2d173b9) | Already in main |
| branch `research/f86-right-exterior-repair1-20261224` | [92ee5e33c051](https://github.com/taco-jpg/p196-algorithm/tree/92ee5e33c05131325b369eaad09579bfdd46912e) | Already in main |
| branch `research/f86-right-exterior-repair3-20261224` | [c68f80fe4bfe](https://github.com/taco-jpg/p196-algorithm/tree/c68f80fe4bfe4931d7f7dc2260ffb52394179473) | Already in main |
| branch `research/f86-right-sixteen-evidence-20261224` | [f7dbfa2cc846](https://github.com/taco-jpg/p196-algorithm/tree/f7dbfa2cc846f51a79d268e428acfae5bd172751) | Already in main |
| branch `research/f86-root-pair-two-20261224` | [cdf2f24cf020](https://github.com/taco-jpg/p196-algorithm/tree/cdf2f24cf0205d1c19700f3314e4067f48974aa0) | Already in main |
| branch `research/f86-source-recovery-20261224` | [29c729009276](https://github.com/taco-jpg/p196-algorithm/tree/29c729009276850a5980c6db61bc73e055a08a5a) | Already in main |
| branch `research/f86-spatial-bulk-20261224` | [5da6425f2877](https://github.com/taco-jpg/p196-algorithm/tree/5da6425f2877ae16df81fa79fab9577268a43a24) | Already in main |
| branch `research/f86-spatial-three-charge-20261224` | [43d837c4e89f](https://github.com/taco-jpg/p196-algorithm/tree/43d837c4e89fd8dfb363416418f186176c45f193) | Already in main |
| branch `research/f86-spatial-three-charges-evidence-20261224` | [671ea6815da6](https://github.com/taco-jpg/p196-algorithm/tree/671ea6815da6b9be63392cd35fd71fae3fe7c398) | Already in main |
| branch `research/f86-spatial-three-charges-repair-20261224` | [ada66440790d](https://github.com/taco-jpg/p196-algorithm/tree/ada66440790d0954522e925c8c516282340e3ef7) | Already in main |
| branch `research/f86-spatial-three-left-charge-20261224` | [0a8f81e5003f](https://github.com/taco-jpg/p196-algorithm/tree/0a8f81e5003f893904a9ecfa97de3620866de88d) | Already in main |
| branch `research/f86-spatial-three-right-root-eight-20261224` | [135cb6f30e42](https://github.com/taco-jpg/p196-algorithm/tree/135cb6f30e4217f07cf6982669c10916c72e78c9) | Already in main |
| branch `research/f86-spatial-three-right-root-eight-repair-20261224` | [72e07003a3a3](https://github.com/taco-jpg/p196-algorithm/tree/72e07003a3a3e529fca1620f2ab6c636de50ff9f) | Already in main |
| branch `research/f86-spatial-three-right-root-sixteen-20261224` | [b59d76dc4e51](https://github.com/taco-jpg/p196-algorithm/tree/b59d76dc4e513b17d46d46e3a5e78904b60c8e34) | Already in main |
| branch `research/f86-spatial-three-right-root-twentythree-20261224` | [fb9bac053f25](https://github.com/taco-jpg/p196-algorithm/tree/fb9bac053f25708c6e6369ee57802dc41494c4fe) | Already in main |
| branch `research/f86-spatial684-left7-20261224` | [3176a7c7f46c](https://github.com/taco-jpg/p196-algorithm/tree/3176a7c7f46cf7a91c0aa7ddf774a515c398a12d) | Already in main |
| branch `research/f86-spatial684-left8-20261224` | [0bfa43db0cc6](https://github.com/taco-jpg/p196-algorithm/tree/0bfa43db0cc6276df102c65294c010da519bcef2) | Already in main |
| branch `research/f86-spatial684-right24-synthesis-20261224` | [6fe9074e0407](https://github.com/taco-jpg/p196-algorithm/tree/6fe9074e040776f2a3c91ba7bbb3fe0d84345905) | Already in main |
| branch `research/f86-spatial684-right8-20261224` | [ad22eb9e86b9](https://github.com/taco-jpg/p196-algorithm/tree/ad22eb9e86b99592e08d1524fb396d9c891b96fc) | Already in main |
| branch `research/f86-spatial684-right9-20261224` | [3df2a2402c1f](https://github.com/taco-jpg/p196-algorithm/tree/3df2a2402c1f29cb7060991b3a4907ad9663d997) | Already in main |
| branch `research/f86-structural-diagnostics-20261224` | [8bf27081d5d7](https://github.com/taco-jpg/p196-algorithm/tree/8bf27081d5d7eaddccc3ab0129665f32ef164750) | Already in main |
| branch `research/f86-uniform-caps-20261223` | [292d14199e9a](https://github.com/taco-jpg/p196-algorithm/tree/292d14199e9a60ab09cc84352945e3e558b1d746) | Already in main |
| branch `research/ffba-closing-four-and-witness-20261224` | [6195b654825a](https://github.com/taco-jpg/p196-algorithm/tree/6195b654825af85ef0f085e1708a91fb7c7709fd) | History preserved; candidate status unchanged |
| branch `research/ffba-closing-two-repair1-20261224` | [3bbe369ad406](https://github.com/taco-jpg/p196-algorithm/tree/3bbe369ad406a9e9ee02f06cecf2a8cf81e17ca0) | History preserved; candidate status unchanged |
| branch `research/ffba-common-sixth-edges-20261224` | [148506f31901](https://github.com/taco-jpg/p196-algorithm/tree/148506f31901358308930e01f84e15494901138f) | Already in main |
| branch `research/ffba-exact222-gzip-20261224` | [1ab0e2bb465b](https://github.com/taco-jpg/p196-algorithm/tree/1ab0e2bb465b317808f9ddeee4e9092bb8cdbe0d) | Already in main |
| branch `research/ffba-exact222-inventory-20261224` | [f378618439ba](https://github.com/taco-jpg/p196-algorithm/tree/f378618439bab1a9a578255dfc455d96ccd2e58a) | Already in main |
| branch `research/ffba-exact224-new17-20261224` | [970f46317be2](https://github.com/taco-jpg/p196-algorithm/tree/970f46317be27071e5d467d9728f93a947dc2ae9) | Already in main |
| branch `research/ffba-exact224-reuse-new17-20261224` | [191f72494e63](https://github.com/taco-jpg/p196-algorithm/tree/191f72494e6354c89084326fd048f6b32820ef04) | Already in main |
| branch `research/ffba-exact235-reuse-new25-20261224` | [401d5f05fb13](https://github.com/taco-jpg/p196-algorithm/tree/401d5f05fb1356eb13e74bca35670818b0f31262) | Already in main |
| branch `research/ffba-further-tail-arithmetic-20261224` | [ec63adbe3f27](https://github.com/taco-jpg/p196-algorithm/tree/ec63adbe3f27ae5668785ab1e69f6e98bb4039e9) | Already in main |
| branch `research/ffba-left-forward-intake-20261224` | [76ef8c0429e3](https://github.com/taco-jpg/p196-algorithm/tree/76ef8c0429e37b095f9e56fef8edded92f6ff4cc) | Already in main |
| branch `research/ffba-left-tail-offline-recovery-20261224-0826` | [0faa425d19e6](https://github.com/taco-jpg/p196-algorithm/tree/0faa425d19e6612eb0f43cb04fcd23527f03d94b) | Already in main |
| branch `research/ffba-left-tail-verified52-20261224` | [956d02b111f3](https://github.com/taco-jpg/p196-algorithm/tree/956d02b111f3f248ef9ad2e9c9f63a6eeb954e24) | Already in main |
| branch `research/ffba-native-runtime-export-20261224` | [ecf0c4e4eb1a](https://github.com/taco-jpg/p196-algorithm/tree/ecf0c4e4eb1a2114f737eb219dfb012f9f46db34) | Already in main |
| branch `research/ffba-opening-fifth-20261224` | [1c4c72328337](https://github.com/taco-jpg/p196-algorithm/tree/1c4c7232833795f3880f77aa6bae877bee5a61f3) | Already in main |
| branch `research/ffba-phase-four-eleven-20261224` | [52caa9dc0d82](https://github.com/taco-jpg/p196-algorithm/tree/52caa9dc0d82fd49e4b7bd98900cd92290562758) | Already in main |
| branch `research/ffba-phase-six-zero-prefix-20261224` | [94f34e1cf86f](https://github.com/taco-jpg/p196-algorithm/tree/94f34e1cf86f40a5499f9542024fb227af4d1f2b) | Already in main |
| branch `research/ffba-prefix-carry-lifts-20261224` | [a6fac3419dfc](https://github.com/taco-jpg/p196-algorithm/tree/a6fac3419dfccffac4472be4773dce1b90e5b493) | Already in main |
| branch `research/ffba-repaired16-20261224` | [f37ba8eb70bb](https://github.com/taco-jpg/p196-algorithm/tree/f37ba8eb70bbd9153051db4803b62ab4a7dda6fc) | History preserved; candidate status unchanged |
| branch `research/ffba-root-third-arithmetic-20261224-0933` | [4fce486a61c8](https://github.com/taco-jpg/p196-algorithm/tree/4fce486a61c8850cff56c2ed31ce8fbc7888c272) | Already in main |
| branch `research/ffba-sixth-arithmetic-20261224-1020` | [c1ed3d631c53](https://github.com/taco-jpg/p196-algorithm/tree/c1ed3d631c53099fd03417b5f4a8854dba467d4a) | Already in main |
| branch `research/ffba-width-eight-leaves-20261224` | [5ee10bfbd685](https://github.com/taco-jpg/p196-algorithm/tree/5ee10bfbd685ab0fd62bf470fa226167d53fac52) | Already in main |
| branch `research/ffba-width8-continuation-20261224` | [acc9cd8006ce](https://github.com/taco-jpg/p196-algorithm/tree/acc9cd8006ce86949c656190fa2b3aea40f5ded4) | History preserved; candidate status unchanged |
| branch `research/periodic-bulk-29b06170619e` | [11ebe0a70403](https://github.com/taco-jpg/p196-algorithm/tree/11ebe0a704032335ad923a54fc8c1afb23370cd1) | Already in main |
| branch `research/periodic-bulk-29b06170619e-validation` | [b5dc2af81617](https://github.com/taco-jpg/p196-algorithm/tree/b5dc2af81617250655f06616f484ad93965af774) | Already in main |
| branch `research/serotine12-left20-literal-ci-20261224` | [41f8b3d98cd0](https://github.com/taco-jpg/p196-algorithm/tree/41f8b3d98cd04f463a7f071eadd674582978d471) | History preserved; candidate status unchanged |
| branch `research/serotine17-000-adjacency-verify-20261224` | [c8cf42b01cf6](https://github.com/taco-jpg/p196-algorithm/tree/c8cf42b01cf6f21ff19028106d30c2d104460b4f) | History preserved; candidate status unchanged |
| branch `research/serotine3-stationary-coverage-20261224` | [8befdaa8085f](https://github.com/taco-jpg/p196-algorithm/tree/8befdaa8085f97551656158437787450fac07030) | History preserved; candidate status unchanged |
| branch `research/serotine4-stationary-pathlift-ci` | [d32a08afe08c](https://github.com/taco-jpg/p196-algorithm/tree/d32a08afe08c6194efec922c26955c2fe84fcd9c) | Already in main |
| branch `research/serotine8-nongrowth-verify` | [b6761ede93e2](https://github.com/taco-jpg/p196-algorithm/tree/b6761ede93e2842df87e54a0f508b15663748d77) | History preserved; candidate status unchanged |
| branch `research/serotine9-neutral-left20-leaving-ci-20261224` | [ba9a47fb894c](https://github.com/taco-jpg/p196-algorithm/tree/ba9a47fb894c45e41265878235980cf599aeb4d9) | History preserved; candidate status unchanged |
| branch `research/strict456-k4-target-recovery-20261224-adb700` | [9429ecf3ec5c](https://github.com/taco-jpg/p196-algorithm/tree/9429ecf3ec5c6c8caa9656d2dec556d332e16887) | Already in main |
| branch `research/strict456-offline-recovery-20261223-adb700` | [f02263319378](https://github.com/taco-jpg/p196-algorithm/tree/f0226331937874c910faa84d6bf48c4f426e94a3) | Already in main |
| branch `research/v3-late-refill-e764` | [48aaf16d3595](https://github.com/taco-jpg/p196-algorithm/tree/48aaf16d3595e5cc262c6d53e906f4fd78814932) | Already in main |
| branch `research/v3-verified-62-e764` | [a23f43ceea2e](https://github.com/taco-jpg/p196-algorithm/tree/a23f43ceea2e8829d5357a18f27b9d5611628698) | Already in main |
| branch `research/v3-verified-80-e764` | [4c11ae5c84be](https://github.com/taco-jpg/p196-algorithm/tree/4c11ae5c84be359cc9ebf97ae93919eec5d7fc38) | Already in main |
| branch `research/x07-accepted-intake-5c8c105226cc` | [43989a713dc0](https://github.com/taco-jpg/p196-algorithm/tree/43989a713dc04d28eb62d2400f278d0ec4b2154e) | Already in main |
| branch `research/x07-adaptive-zeros-5c8c105226cc` | [e1be445bb119](https://github.com/taco-jpg/p196-algorithm/tree/e1be445bb119844c9fa59db8006e620d993afaac) | Already in main |
| branch `research/x07-catalog-5c8c105226cc` | [7adb335a41b8](https://github.com/taco-jpg/p196-algorithm/tree/7adb335a41b8294c977843b2a42affe1e829ceba) | Already in main |
| branch `research/x07-finite-accepted-5c8c105226cc` | [17893bac4012](https://github.com/taco-jpg/p196-algorithm/tree/17893bac401246bc89a8a2eecbf0d251e9e3ad53) | Already in main |
| branch `research/x07-finite-aggregate-5c8c105226cc` | [d524703d7e1b](https://github.com/taco-jpg/p196-algorithm/tree/d524703d7e1ba8f9c37f9aacbf4741d04dc43f81) | Already in main |
| branch `research/x07-finite-certificates-5c8c105226cc` | [73399d4df9ba](https://github.com/taco-jpg/p196-algorithm/tree/73399d4df9baa37f933f2bf4f3289ab1ee5103aa) | Already in main |
| branch `research/x07-finite-intake-5c8c105226cc` | [a67ad6d94456](https://github.com/taco-jpg/p196-algorithm/tree/a67ad6d94456b1c284560ccd7c3d440fd82de247) | Already in main |
| branch `research/x07-finite-kernel-probe-5c8c` | [032d1f09b5b4](https://github.com/taco-jpg/p196-algorithm/tree/032d1f09b5b4377fff8282e19825ddb602dbb58b) | Already in main |
| branch `research/x07-history-checkpoints-5c8c105226cc` | [9c2d3091b49a](https://github.com/taco-jpg/p196-algorithm/tree/9c2d3091b49a138178f1996080b61b173df08126) | Already in main |
| branch `research/x07-recovery-export-5c8c105226cc` | [62f201641519](https://github.com/taco-jpg/p196-algorithm/tree/62f201641519b665a2fe85c678bd85e60a08d405) | Already in main |
| branch `research/x07-zero-padding-5c8c105226cc` | [e1be445bb119](https://github.com/taco-jpg/p196-algorithm/tree/e1be445bb119844c9fa59db8006e620d993afaac) | Already in main |
