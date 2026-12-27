# P196 checkpoint231 — a width-independent incoming carry trap

P196, ordinary196 entry, originalN12, 和 W20 Construction remain unresolved. All new mathematical files in this checkpoint are **source-only, native verification pending**.

## Algebraic obstruction

For an incoming state s, define
`Trap(s) := s.loB=0 ∧ s.hiB=1 ∧ s.hiC=1 ∧ s.prevB=0`.

The same actual incoming Column uses the next phase72 coefficient y 和 emitted phase73 coefficient z. Its equations give z=y mod10<10. The reverse-carry equation is1=(z+r.hiC)/10, with r.hiC<=1. Consequently z=9 和 r.hiC=1. Since y<=18, y=9. The phase72 equations then force r.loB=0,r.hiB=1,r.prevB=0. Thus every later column preserves the trap.

A finite induction reaches the terminal cut. Terminal requires both phase72 carries to equal the same scalar carry, contradicting0 versus1. The proof does not use any finite search as a premise.

Root source `cc6b9428a5cf1ec537fb3ae3490677baf48bdfa9` contains `column_trap` 和 `run_no_trap`. Independent complete-source review `7bc0677f7d34370f40cd9a8323af171784992393` passed81 static checks. 这是 source review, not Lean compilation.

## Entry into the trap

At width>=4, the incoming Run prefixes allow phase72 thirds8 or17. A phase73 third18 cannot be emitted after17, because the retained previous high digit is at most8. The third8 alternative forces that digit to9, phase72 fourth9, 和 the cut4 phase72 state(loB,hiB,prevB)=(0,1,0). If the same actual H73(3) were1, the state would satisfy Trap. Therefore H73(3)=0.

Minimal entry source `41bdc6410637cb0818d6a4e754ab25b649a39da9` derives this from the existing IncomingDefs relation 和 the generic trap. The actual caps attachment is separate, source `2e29ebf5521bc2c263ef055b5487343152a131ae`. Its same-caps conclusion also gives fourth73+H73(4)<=9.

The dual trap(loB,hiB,hiC,prevB)=(1,0,0,9) is preserved in the same manner 和 also contradicts Terminal. Source `fb2a16bc6ed8341d42cc89c9f14bba47decfe96c` applies it to actual third73=17/fourth73=8: H73(4)=1. The actual attachment retains H73(3)=0 和 fifth73+H73(5)>=10.

Complete entry/dual/attachment packet: handoff `6da4e8a2c028e22ce9d3dd6074dd5c3344ccdc9f`, index `f69227d38e2c5534dd103f670007a3c54abd7e31`. Its13 own declarations,18 called records,8 whole sources 和11 print selectors have230 author checks. Native verification remains pending. The small native projection is4 new sources, accepted Spec only,5 modules,9 prints; the actual caps attachment is excluded from that projection.

## Other coupled restrictions retained

The middle-third packet derives z-9<=fourth73<=z+2 for11<=z<=16; third14 further restricts fourth73 to5..9, with fourth9 forcing H73(4)=0. Third15 restricts fourth73 to12,13,17, with fourth12 forcing H73(4)=1.

The complete outgoing fourth-column packet covers all four third17/18 reverse-carry cases. The new trap eliminates the third18/H73(3)=1 case at source level. These are necessary actual-word restrictions, not a full-cycle witness or global exclusion.

## Exact computational boundary

A new, narrower base0 width23 test used A71=[13,6,4], B72=[7,13,8], C73=[11,12,18,9], H73(3)=H73(4)=1. All23 layers were saved remotely before continuation. It found no completion. Index `f1836556e817e54ef97b2cb5e69b9666891fb21a` retains every layer, program, input, 和 the earlier incoming graph transport.

这是 distinct from the interrupted48-case unbounded-width calculation, whose outcome is still unavailable. The new finite test is a discovery aid; it is not a premise of either algebraic trap proof.

## Native state

The corrected36-source activation is f0faf539c7857a2f2b7114aaec09a3819bc5c34f, original run52186249878/job161375161178. Hosted AST 和 all39 fixtures passed; restoration/native execution is active. No per-source acceptance has yet been adopted. The original failed case39 run remains consumed.

ColumnNormalization has an exact inert candidate89c72567, core169 和 fixture/template/parser719 reviews closed. Its final1332-check boundary is closed; Root release bb711eac2f228c3b0bf1564a6dc9d89193e4b2df permits the exact ordinary activation after fresh guards. No mathematical source is appended to either frozen cohort.

Column activation c339c8c635236466184f6742696c540da03b9f98 is now published; original run52187560724 is queued. Its original outcome is pending.
