# RIGHT actual boundary ports — source-only derivation

## Result and status

The new module `P196.NeutralNineCap.EightBulkRightBoundaryPorts` supplies three necessary consequences of one SAME positive `304*k` return. Its complete Lean text is source-only and UNCOMPILED. No interval occurrence, return witness, spatial periodicity, full-cap alternating profile, or global exclusion is asserted.

Current source: `9b4a365731c14fbd75eb323a82070c3185f7ca65`, SHA256 `6567b4df129e57c76da41338af5f9c0d1064008834cf6ff48a7ecceb6ec8ed7f`, 26,046 bytes. Earlier research note `6ce2e29e6574b61c566b69cf1c856059e25b0921` remains unchanged.

## Complete-row coordinates

Let `w = (R 0).length > 0` and `N = 8+w`. Every phase uses `fullRow k R u = word u ++ periodicRow (304*k) R u`, from the same `k,R,hk,h`.

The complete low exit is `E_u = lowAt Q_u frame.lowIn N`; the complete high inlet is `H_u(N) = frame.highIn`. The last cell is `A_u = cell Q_u (N-1)`, with incoming low bit `L_u = lowAt Q_u frame.lowIn (N-1)`.

The shifted FourEdge endpoint at `r=w` uses phase2 coefficient/low/high at `N-2`, phase3 coefficient/low at `N-1`, phase3 high at `N`, phase4 low/high at `N-1`, and phase5 low/high at `N`. No FourEdge or LEFT draft is imported.

## Actual terminal profile

Accepted `even_edge_last_output` reads the complete raw window at index `N`. The actual selected low head contributes the actual low exit. The literal even frames give:

- phase2: `2 = E_2 + (A_2+1)%10`;
- phase4: `5 = 4 + E_4 + A_4%10`;
- phase6: `5 = E_6 + (A_6+1)%10`.

For odd frames3 and5, a new small window lemma uses the accepted synchronized-zip boundary theorem. The high-left list is empty and the high-right list is one entry. Thus the same full window gives `4 = 2 + E_3 + 2` and `10 = 5 + E_5 + 5`, so `E_3=E_5=0`. The interior-column rule is not invoked at index `N`.

Each actual low recurrence gives `E_u=(A_u+L_u)/10`, with `A_u<=18` and `L_u<=1`. The complete correlated conclusions are:

- `(A_2,E_2)=(1,0)` or `(10,1)`;
- `(A_3,L_3,A_4,E_4)=(0,1,1,0)` or `(5,0,10,1)`;
- `(A_5,L_5,A_6,E_6)=(2,0,4,0)` or `(6,1,13,1)`.

The phase3/5 links use the actual odd interior column at `N-1`, whose reverse incoming bit at `N` is zero. The endpoint reverse vector for phases2 through6 is exactly `[1,0,0,0,1]`.

In particular, the actual last phase6 coefficient is `4` or `13`, not merely a residue condition. The low exit is respectively `0` or `1`.

## Shifted endpoint state

Put `x=A_2(N-2)`, `l=L_2(N-2)`, `h=H_2(N-2)`, and `b=A_2(N-1)`. The actual phase2 high recurrence at `N-1` gives `H_2(N-1)=(b+1)/10`. The previous low/high recurrences and the even output at `N-1` then give

`A_3(N-1) = (b+(x+l)/10)%10 + (x+(b+1)/10)%10`,

`h = (x+(b+1)/10)/10`.

Combining `b in {1,10}` and `A_3(N-1) in {0,5}` produces exactly the necessary alternatives:

1. `x=4, h=0, A_3(N-1)=5, L_3(N-1)=0, H_4(N-1)=1`;
2. `x=9, l=0, h=1, A_3(N-1)=0, L_3(N-1)=1, H_4(N-1)=0`;
3. `x=13, h=1, A_3(N-1)=5, L_3(N-1)=0, H_4(N-1)=1`.

The remaining phase2/phase4 low bits are bounded but are not freely chosen actual ports. This projection provides necessary conditions and no physical witness.

## Interior interval-end attachment

For an actual cut `e=r+n<=w`, retain the complete omitted suffix `S_u = (periodicRow (304*k) R u).drop e`. The last endpoint theorem proves, for every phase `u`:

- `S_u.length=w-e` and `bounded S_u`;
- the actual low/high scan values at `8+e` are bits;
- `exitCarry S_u (L_u(8+e))=E_u`;
- `H_u(8+e)=exitCarry S_u.reverse (rightFrameAt u).highIn`.

The forward equality is accepted scan concatenation across `take/drop`; the reverse equality is the definition of the actual high scan after removing the fixed eight-cell prefix. The terminal profile remains attached to the same return, without replacing an interior inlet by a terminal constant.

The accepted phase8 interval pullback requires a supplied interval and strict `r+n<w`. It does not provide a full-cap alternating residue premise. Root's distinct anchored reachability calculation is not an assumption or input to this source.

## Exact accepted dependency boundary

Direct imports are only accepted `EightBulkLocalColumns` and accepted `EightBulkEvenTerminalBoundary`. Their minimal project closure has 101 complete original622 records: the LocalColumns closure100 plus the accepted terminal module. Every full record, including source/object hashes, imports, endpoint lists when present, and original provenance, equals the original map `15acb7d1388025ec7c8ab92f17d066e2d38bf37c`. No accepted proof is replayed.

The source API preserves 44 complete accepted declaration spans and all11 private bridges, including the accepted full-window zip lemma. The three public declarations retain explicit positive-return and positive-width hypotheses; the suffix endpoint additionally retains its actual cut margin.

## Verification limits

The source has 34 declarations, three public theorems, eleven exact private bridges, and three fully qualified axiom-print directives. Options remain `autoImplicit false`, `Elab.async false`, `maxHeartbeats 4000000`, and `maxRecDepth 1000`.

Six isolated bounded scalar checks cover 342 small inputs; these checks are source arithmetic verification, not a cycle census, an Accept witness, or Lean acceptance. No compiler, proof replay, original archive/log fetch, workflow, or ref action was performed. The source awaits a genuine independent source/API review and actual compilation.
