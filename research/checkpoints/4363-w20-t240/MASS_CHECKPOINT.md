# Exact T240 mass adapter: Lean-verified

Ownership: issue481/8023622618, direct reply to494839/8023528585.
All three endpoints below passed Lean4.19 compilation 和 official kernel
replay. No mass cut has entered the persistent constructor yet. The distinct
alternating mod11 adapter remains494839-owned.

For a complete accepted original edge define S=sum(src), S'=sum(dst),
L=leftLow(t,cut t), H=leftHigh(t,cut t), d=scalarDigit(t),
p=leftHighDigit(t,cut t+19), a=advance(t), g=clock(t), 和
b=leftRow((t+1)%240)(cut(t)%20). The exact checked equation is

S' + H + g*d + a*b + 9*K = 2*S + L + g*p + 2*a*d,

where K is the sum of the two ACTUAL outgoing carry masses from src
normalized at L 和 reverse(src) normalized at scalarCarry(t).
Thus S'+massDebit(t) = 2*S+massCredit(t) modulo9 at every actual edge.

The derivation imports PaperMultiBand.norm_sum_exact twice. Its boundary
scalar carries cancel, giving sum(low)+sum(high)+H+9*K=2*S+L.
The full raw window has mass sum(low)+sum(high)+2*d if g=0,
和 sum(low)+sum(high)+d+p if g=1. A moving crop removes b;
a stationary crop removes scalar(next)=2*d. Existing Tail scalar facts
supply the latter identity. Both actual exits, width1, all240 independent
rows 和 the literal239→0 closing edge remain in the statement.

Verified endpoints in Mass.lean:
- W20ScalarT240.edge_mass_exact
- W20ScalarT240.edge_mass_mod9
- W20ScalarT240.caps_mass_mod9

Final source SHA256:
3d5e0a1d0084784b399d2ee17b268a0d220e20a1481af4a58d9e490b582387f8
Object SHA256:
4970d9b1ce77770fd259a0ad733ff3ccdd09e94d69f7c95ea577be8b0b5c8802
Compile exit0 in11.257200406s; official replay exit0 in5.251329696s.
All endpoint axioms are only propext, Classical.choice, Quot.sound.
Source bytes stayed unchanged across the successful gate.

The first source65cd48aef582d9b2ed1a2eb17d7689b5c5d9198dc4bdf264e292da59a06dc689
failed at an equal-length list goal. The sole repair added List.length_nil
to that simp-only calculation; theorem statements 和 mathematical argument
did not change. Failed source 和 log remain in the closure archive.

Reused dependencies:
- Exact original Spec/Tail 和 verified Penult public aliases.
- W20ScalarGauge.rawR_window 和 edge_raw_eq, frozen GaugeLists source
  26b9de32491579e513472d4f2825954cf32676394b04bad56fbd78a6116487ce.
  Their verified objects were recovered unchanged from artifact17745257727,
  run51529832744 at55b9d8fc7e086d7cabd8287911ec65f597b9e675.
- Canonical PaperMultiBand.Normalization source
  867c9e175fd5b6a4f4be1f5c793149c62dc172dba3eb97f27b4453c3d72c1080.
  Its previously missing Model/Normalization objects were recovered from
  unchanged source with separate compile/replay receipts.
No generic normalization, list-window, or temporal ledger theorem is reproved.

mass-import-closure.json pins all13 actual transitive custom modules.
receipts/mass-verified-closure.zip contains every source/object in that
closure, the exact gate receipt/logs, 和 failed first source/log.
Archive SHA256:
e4623388deeabef37df18aa72383e13d34c18a25b0a68153a445438974ddf621
Size3430281bytes; Git blobca047ce85c474803238546def1cdcf216616117c.

Independent semantic review at8fbaa5e0787402bb2711929cb41b0a8421e54639
(research/checkpoints/4363-t240-paired-domains/MASS_SEMANTIC_REVIEW.json)
checked both actual exits, crop signs, width1 和239→0 against the first
source. The final tactic-only repair is explicitly recorded in the receipt.

This is targeted standalone research-module verification. The module is
outside the checkpoint's two-module lake build; extract the complete archive
into one isolated Lean root, set LEAN_PATH to that root, then use the pinned
Lean4.19 binary 和 official lean4checker on Mass. Main import migration
awaits the already-owned canonical GaugeLists integration.

The aggregate mod9 ledger already passed for this target. The new theorem
binds the original physical rows to that necessary law; it supplies neither
a modular contradiction nor a returning cap. The planned application tests
the nine coherent initial-residue tracks, keeping the live search cursor
unchanged until a controlled, source-pinned migration is justified.
