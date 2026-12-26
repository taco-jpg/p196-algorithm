# Original213: two ordinary Lean proof repairs

Status: SOURCE_ONLY_NATIVE_PENDING. Two complete repaired source files are saved with exact readbacks. The original failure is preserved. No native execution, controller edit, provider acquisition, artifact read, reference mutation, or finite census was performed.

## Exact source selection

| Module | Original source | Repaired source | Selected bytes |
|---|---|---|---:|
| ZeroGapNineFifteenDoubleGrowthCertificates | bdc16e6865fd9f93fe87a2355ce33d42411353db | dec2fcc3358dbc7ca0fbaa8f3e4d8043d9ca4338 | 1177346 |
| ZeroGapOuterFiveSecondGrowth | e1b6189e7b58051c7d0973feab09d472106ffebf | 248339fbb01ee28788556f5d7aef1d7b2644f3a1 | 19201 |

The whole-file forward/reverse journal61c7ee5417d0e1deb1dd9b15f232939f84d90bad contains two files, two stages, 和two exact source locations. All bytes outside those spans remain exact.

## Original diagnostics

The sole original log is b72778aec88350f96e7c912985275b6f477ce55c,72071 bytes. It records run51904249085 at sourcec2d5f8ca8374eb025298a518dc49a11cbd6a3384. The saved diagnostic event at log line419 binds report2916089dc8412ca3c970f0913d4cf09f97399280,833761 bytes, SHA256444730807af8052f3d52ae75b1a670b7e2346ded81fc56d780b5c19d72a3b847.

Only the saved log was read. Its canonical diagnostic tail is exactly8000 characters; the complete raw report was not acquired.

The DoubleGrowth source failed at122:51 in allStates_node_intro, with the residual goal (true && (true && true)) = true. The existing rewrite had already substituted all three supplied Boolean equalities. The repair appends ordinary rfl, closing only that definitionally true Boolean expression.

The SecondGrowth source failed at61:2 in private eight_delay_zero. The diagnostic displayed separate quotient terms for (x+0)/10 和(8+c)/10. The repair explicitly normalizes these expressions before the remaining arithmetic steps.

The FiveRowCertificates stack overflow, exit134, is a separate failure without a declaration location in this log. Its source is not changed by this packet.

## Exact eight-delay argument

The private theorem retains every original parameter 和hypothesis:
x,c,d are natural numbers; x≤18,c≤1,d≤1; c=(x+d)/10; 和8=(x+0)%10+(8+c)%10. Its conclusion remains x=0.

The repaired proof first derives8+c<10 fromc≤1. Ordinary Nat.add_zero 和Nat.mod_eq_of_lt reduce the emission equation to8=x%10+(8+c). Since x%10 和c are nonnegative, this equation forcesc=0. Rewriting that equality in the actual quotient equation gives0=(x+d)/10. Thereforex+d<10 和hencex<10. A second Nat.mod_eq_of_lt rewrite replacesx%10 byx, after which the emission equation givesx=0.

No additional bit, width, carry, or source-row hypothesis is introduced. The original bounds remain in the private statement even where the normalized argument needs less information. Every downstream SAME-row theorem body is unchanged.

## Preserved interface 和 finite data

DoubleGrowth contains5026 declarations. Only the proof body of public allStates_node_intro changes; its seven-argument type remains exact. The other5025 declarations remain byte-exact. In particular, every generated finite tree, state, chunk, closed decision, transition certificate, 和the complete thirteen-conjunct finite endpoint is unchanged.

SecondGrowth contains eight declarations. Only private eight_delay_zero changes. The other seven declarations, including all three public theorem bodies, remain byte-exact. Every one of the eight public theorem types across the two files is exact.

The registered endpoints remain:

- double_growth_residual_finite_certificate: full0.
- second_growth_prefix: full27.
- second_growth_fourteen_impossible: full28.
- second_growth_eleven_impossible: full28.

Their complete literal headers equal the original13-target gate contract. The existing imported audit files remain cb96ca6ee5bc493e2501330bbda1d7ac4fb98c67 和48dfcc24c99159f51d56b37da4f489db8fa772ff. All four full imported example boundaries are checked against the selected source.

Imports, namespaces, options, audit declarations, finite constants, resource limits, 和the wider13-module/20-endpoint/373-argument scope remain unchanged. No new module, audit, premise, or native gate is proposed.

## Author validation

The self-contained JavaScript verifier returns38 PASS. It verifies both original 和selected complete Git identities, all source spans 和full inverses,5032 unchanged declarations, every public header, both unchanged imported audit identities, all four historical gate headers, actual diagnostic locations, 和the ordinary proof-only scope.

No arithmetic frontier or accepted proof was recomputed. No Python or Lean command was run. Failed-build sorryAx output remains archived failure evidence; it is not accepted as a theorem dependency. The new source still requires independent review 和a successful future native build/replay/audit under the unchanged controls.
