# RIGHT interval-end research snapshot

Status: SOURCE_ONLY_RESEARCH; no new Lean theorem has yet been written or compiled. This snapshot preserves a paused mathematical derivation while the FIRST Core02 SOURCE collector takes priority. It is outside the frozen six-module/eighteen-endpoint cohort.

## Scope

The subject is one SAME positive return:
`k > 0`, `EightBulkMass.ReturningRightCaps (304*k) R`, and nonempty cap width `w = (R 0).length > 0`.
Write `Q_u = fullRow k R u`, `N = 8+w`,
`A_u = cell Q_u (N-1)`,
`L_u = lowAt Q_u (rightFrameAt u).lowIn (N-1)`,
`E_u = lowAt Q_u (rightFrameAt u).lowIn N`,
and `H_u(j) = highAt Q_u (rightFrameAt u).highIn j`.
All carry variables are actual scans of these complete rows.

Spatial owns LEFT start constraints and is currently repairing Carry07. This unit owns only RIGHT end constraints. No local-cycle census, original acquisition, native invocation, accepted proof replay, or ref action has occurred.

## Exact accepted suppliers

- LocalColumns: ddff95b45104361ed4984b36e08de9a58c36a8ab; SHA256 816b61c516702d15f199a9771259d2bad5e3a120194447ba65cb4237497cbc96; 15156 bytes.
- Rotation: 0a3382c02ccafa8d5950f59f9f9c2bfdf196f0ec; SHA256 a8da7b3a81ad22cc3192a34be3062fe664f06ac54ce4046577f1aa7b003d70ce; 11974 bytes.
- PrefixReturn: d9d910d40e54e265f9a87f77bb008f715fedd4d5.
- PeriodicCapGluing.Core: 6d98d400b032fb35d2cf2cd1eb2710d2a8fce4a7; SHA256 bb347441cc0cb0b1da3cd1eb2bb14dafc20d2b03a726da10f7c73c51eccaf890; 15104 bytes.
- LiteralBridge: bd32404beed25976500a4b4fcd7bed7db8927071; SHA256 29cf012f33293eeb02c8d2daab434c06f0626d4899158d44b391636c8efce869; 8184 bytes.
- Adapter: 12d944b6ba5a79625465fc312a284b5141ae013e; SHA256 192947e588fb21dbc13dc498a20a91f69469eb35b18aaba8ea616effcce78acc; 10923 bytes.
- EvenTerminalBoundary: 7e98c3f55b5c83a737e6f87ed3f0914d73f06b0d; SHA256 5082803f84ce900bd4fda6ae5e594a3e3635485d9ed9eacfbe31d0c0a8d4f764; 7704 bytes.
  Public API: `NeutralNineCap.EightBulkEvenTerminalBoundary.even_edge_last_output`.
  This exact body was obtained from an ordinary saved Git blob identified by Native9 publication receipt e9018cf24aaa141dcdbfbbf1b9bfce5565f31f29, file record 1847. No original archive or log was read.
- FourEdge source, separately reviewed but uncompiled: 1e8784cb0aa4bfcb8d484001798d5f6abe31a494; SHA256 1524931e604b5497db5f3c43350eac27ec6b3406283e81259d2ad327ba1e42ac; 14594 bytes. API 25864f4019956a7108085c519e3693369aa17928. Root source peer 465733f66ceabb7ee6a750779d68241723562745.

The source comments in older accepted bodies still say SOURCE ONLY; current original acceptance records, not those historical comments, determine their accepted status.

## Full-end scan values and terminal equations

The unchanged rightFrame constructor preserves the literal frame highIn and suffix pads. At phases 2 through 6 its highIn values are [1,0,0,0,1]. Since every actual Q_u has length N, the complete-end reverse scans are therefore:
`[H_2(N),H_3(N),H_4(N),H_5(N),H_6(N)] = [1,0,0,0,1]`.

The accepted even terminal theorem yields:
- `2 = E_2 + (A_2+1)%10`.
- `5 = 4 + E_4 + A_4%10`.
- `5 = E_6 + (A_6+1)%10`.

For odd phases 3 and 5, the complete raw terminal column is the sum of the selected low pad and the fixed high-right pad. Literal f3 has pads 2+E_3 and 2 with targetRight 4; f5 has pads 5+E_5 and 5 with targetRight 10. Thus the proposed full-window derivation gives E_3=0 and E_5=0. This odd-terminal attachment still needs a Lean proof. A narrow proof can reuse the accepted private zip_prefix_terminal from EvenTerminalBoundary; it must use the complete window equality at index N, not an interior rule at N.

The actual low successor equations at N-1 give E_u=(A_u+L_u)/10. Bounds A_u<=18 and L_u<=1 then give the correlated terminal alternatives:
- (A_2,E_2)=(1,0) or (10,1).
- (A_4,E_4)=(1,0) or (10,1).
- (A_6,E_6)=(4,0) or (13,1).

Using the actual odd phase3/5 interior equation at N-1 and the complete-end reverse scan 0 gives:
- (A_3,L_3,A_4,E_4)=(0,1,1,0) or (5,0,10,1).
- (A_5,L_5,A_6,E_6)=(2,0,4,0) or (6,1,13,1).
These are necessary correlated alternatives, not realized-return witnesses.

## Proposed terminal restriction on the existing FourEdge coordinates

At FourEdge parameter r=w, its state stores phase2 coefficient/low/high at N-2; phase3 coefficient/low at N-1 and reverse scan at N; phase4 low/high at N-1; phase5 low/high at N.

Let x=A2(N-2), l=L2(N-2), h=H2(N-2), a=A3(N-1), u=L3(N-1), and v=H4(N-1). Applying the actual phase2 even equation at N-1, the actual phase2 low/high successor equations, and the terminal correlations above gives the proposed three necessary alternatives:
1. x=4, h=0, a=5, u=0, v=1.
2. x=9, l=0, h=1, a=0, u=1, v=0.
3. x=13, h=1, a=5, u=0, v=1.

The remaining low2 and low4 bits stay actual and bounded; no independent choices are introduced. In every alternative the terminal shifted phase3 high bit and both terminal phase5 bits are 0. This classification is an analytic proposal awaiting complete Lean attachment and independent review, not a finite census or an exclusion of every local cycle.

## Arbitrary interval end

For an interval ending at e=r+n<=w, the full-cap constants must not be assigned directly at e. The exact omitted suffix is `S_u=(periodicRow (304*k) R u).drop e`. Accepted scan concatenation gives:
`exitCarry S_u (lowAt Q_u (rightFrameAt u).lowIn (8+e)) = E_u`,
and
`highAt Q_u (rightFrameAt u).highIn (8+e) = exitCarry S_u.reverse (rightFrameAt u).highIn`.

A useful new source should bind these actual suffix transports to the correlated terminal profile above. The local FourEdge relation alone does not supply an actual suffix, full-row acceptance, or periodic return. The interior endpoint can carry different bits from the full-cap terminal ports.

## Remaining proof and scope work

1. Formalize odd terminal output using the full accepted window and exact selected pads.
2. Reuse even_edge_last_output directly; do not reprove that accepted theorem.
3. Prove the narrow scalar correlated fibers and bind all calls to actual low/high scans.
4. Prove the last-cell/reverse-head list identity and exact N-2/N-1/N shifts.
5. Formalize actual suffix transport with exit_append and take/drop identities.
6. Check the minimal accepted import closure. LocalColumns plus EvenTerminalBoundary appears to require the original100 plus EvenTerminalBoundary, but the exact union must be computed before publishing any count.
7. Keep any FourEdge compatibility corollary separate if it would import the still-uncompiled FourEdge module.

No unconditional interval occurrence, spatial periodicity, global exclusion, or original196/E8 bridge is asserted.
