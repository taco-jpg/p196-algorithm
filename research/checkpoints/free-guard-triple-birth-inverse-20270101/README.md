# FreeGuardTripleBirth inverse genealogies (2027-01-01)

**PAPER PROOF + COMPUTED; NOT LEAN-VERIFIED. Decimal Lychrel existence remains unresolved.**

Original source blob cb58104f00d33dc59ebd26e70faf57d2ed196ef0; actual packet blob 8049322719396e379bbf39917593e9a79faefd2c. Source retrieved as Git blob, not commit. Independent workspace checkpoint event 22459.

For source raw mirrored pair q, let a/d be incoming low/outgoing high carries; c/b outgoing low/incoming high carries. Then l=q+a-10c, h=q+b-10d (digits 0..9), c=floor((q+a)/10). F target symbol h+l, transition (a,d)->(c,b). G target symbol p+l, transition (a,d,p)->(c,b,h), initial (0,1,1); F initial (0,0). The first raw q must be positive. The true even center requires a=d; an odd source has even raw center 2z, normalized digit 2z+a-10d. With odd G output, its center is 2p and a=d; with even G output, the final target ordinary pair is p+2z+a-10d. The full raw word uniquely determines the original normalized reverse-add integer. Choosing high digit min(q,9), low q-high, and true center realizes a positive starting integer. A fixed odd raw pair proves each actual word nonpalindromic. Matching joint carry tuples at both ends of a block permits arbitrary copies without changing head or true center. Every full row, joint loop, and fixed odd witness in the literals below was checked by independent exact integer normalization, then checked again with JavaScript digit arithmetic before saving.

- Phase 0: all F/G two-clock prefix inverse products empty after its first21 raw pairs, independent of all pump counts.
- Phase 8: alternate 8-clock ancestry (inverse FFFGFFFG), base widths 488 to 486. Loops at (57,1),(130,1),(207,1),(231,2); independent u,v,w,k>=0. Earliest tiles 9,18,9,[4,5] -> target 9,18,0,[0,0]. Intermediate row at distance4 retains guard [1,14] at 223,224. Selected earliest row itself has no depth3 inverse after 28 raw columns.
- Phase 4: use loops at (57,1),(130,1),(207,1),(230,24). Terminal-9 product after fixed prefix225 and first-three cut loops, including parity: 125937 reachable vertices,277328 edges,275 accepting,18024 co-reachable. Cycle has 5 entry,24 cycle,4 exit, followed by actual final pair and center4. Repeat cycle j>=1 times. Target terminal 9 run 10+24j = 18+2k; k=8+12m for m=j-1>=0; other 3 pump counts independent. Earliest width517 vs target519 at u=v=w=m=0; each extra terminal cycle adds48 digits. Earlier raw center10; earliest tiles 9,18,9 and terminal24 [9,2,10,9,1,1,0,0,2,13,9,8,3,4,3,0,9,3,4,6,3,1,9,17]. This selected earliest cap has no single-clock predecessor after19 columns. Two-pair terminal loop absent at all legal cuts225..240 under fixed first-three-loop restrictions; 24-cycle rescues the family. Depth9/10 state-cap results UNKNOWN.

No all-time closure or strict first-hit descent obtained. The selected roots are not recursively usable. Next target: integrate extra inverse head viability into the cap-language selection *before* choosing the pump cycles; close on alternate terminal alphabet or find a true coalescent finite-hit descent. Lean/Lake absent in local runtime; release-host DNS failed. No strict compile, official replay, or axiom audit was performed on these new endpoints. No accepted Lean theorem credit.

## Exact witness data

ASCII character code minus48 is the raw pair value. Center -1 means even width. All rows run from target-nearest to oldest. The target phase8 is the exact source phase8. Insert u,v,w,k extra copies at original coordinates as above.

```text
SAT
523<@2?:97B8?91>03:0AA933:928;7;>B995?;34A<<8=;01B8<999999999999449>>999996:0AB75:661>?73=99047;7:@98??911B8?B4A93:0;983@26?@=BBBBBBBBBBBBBBBBBBBB=@?62@389;0:39A4B?8B119??89@:7;74099=37?>166:57BA08:5000000000000000000000000550000000000000000000 -1
2;16817?939479:@9;4:889;;4>:=?35A899<A51<86646?9:8>5999999999999<19A699999=4:893<><<:6A=1699:1=?3584>779::8>79289;>9?93;A:<A7@BBBBBBBBBBBBBBBBBBBB@7A<:A;39?9>;98297>8::977>4853?=1:9961=A6:<<><398:3?20000000000000000000000002<9999999999999999999 -1
15:<=:37>;4239?79?;>==>55<6?67;<8449@82:?=<<;<A4547299999999>>94609B<>4499@;>=>16766538@:29>>:67;<3<6==4554739;39?@>74;?8568=ABBBBBBBBBBBBBBBBBBBBA=8658?;47>@?93;9374554==6<3<;76:>>92:@83566761>=>;71000000000000000000000000164>>94499>>99944999> -1
:4667<9@@=02:A70B65B4B>9>@95:6571<:A8028@66?579>0=<999999999499>:99849>99965949;4<3<2:@B:186A;=<8=924940>0=<0B;18@B52296;<<>8BBBBBBBBBBBBBBBBBBBBB8><<;69225B@81;B0<=0>049429=8<=;A681:B@:2<<3=;94B>6100000000000000000000000001>9499>99949999>9999 4
52333@97B60158=9B<<8<8A96B92532=:5?840148337<=96:6649>>999991>>6?993<47499=24<45<5;?:>AB>:3=85@?=@90<91:6:66095:=AB<0;92???@=BBBBBBBBBBBBBBBBBBBBB=@???29;0<BA=:59066:6:19<09@=?@58=3:>BA>:??;659<8A2:9999999999999999999999999:69<996999<999969999 12
2;11;A>39300<=@49664648><B>0<;0@><74200<3;;3669=4=2<47749999:@@<A991623<946;1@1<?<57?6BB@>;642B76B4064:><><<9>256BB?9?417AA7@BBBBBBBBBBBBBBBBBBBBB@7AA714?9?BB652>9<<><>:4604B67B246;>@BB6?77?<<4648;49>>9999999944999999999999?29@992999@999929999 16
15::58A14;99?@7<43323247697065:7A5=;:99?;55;<<>626;5<33<99945886899:<:;59<2?:7:?A5<=7399875=1;8=<B;9<;>@?@??>6;23997>A1:=88=ABBBBBBBBBBBBBBBBBBBBBA=88=:1A>79932;6>??@?@>;<9;B<=8;1=5789937==76623245<4774>>4499>;;>9944999>>947;9799;99979999;9449 18
:4?=179;;B0B69A=9<0;::3=;@00?9079?74?<692<2B3B>::5?92:29999>9A0627;A=650B<95>2A79?670<63>;39;B93BB;7568A7B6B>19<0B0@79;85358BBBBBBBBBBBBBBBBBBBBBBA5<>8;97@9B0<91>B?B@886>7;BB39B;932><?307?70?9;1:329>;>949>9994@4999>9999499>;B0@;@454527;@290409 -1
```

Phase4 target is source phase4 first225 pairs followed by 9^34, center4 (k=8). Each line below is prefix225, entry5, cycle24, exit4, remaining terminal pair(s), center. A double space before center denotes empty tail. Repeat cycle once for base, more for m; independently pump singletons at 57/130/207.

```text
CYCLE 5 24 4 1
52333@97B60158=9B<<8<8A96B92532=:5?840148337<=96:66499999999999>>99944999><<8<956;??:>AB>:3=85@?=@90<91:6:66095:=AB<0;92???@=BBBBBBBBBBBBBBBBBBBBB=@???29;0<BA=:59066:6:19<09@=?@58=3:>BA>:??;659<8<<>9999999999999999999999999:6 99999 99999999999999>>99449999 9999 9 12
2;11;A>39300<=@49664648><B>0<;0@><74200<3;;3669=4=2<99449999999A699>;;>94766464<<?77?6BB@>;642B76B4064:><><<9>256BB?9?417AA7@BBBBBBBBBBBBBBBBBBBBB@7AA714?9?BB652>9<<><>:4604B67B246;>@BB6?77?<<95>5@69>>9999999999944999999999?2 9999> >99999999999947749<1999> >999 4 6
15::58A14;99?@7<43323247697065:7A5=;:99?;55;<<>626;59>;;>994499B<>96??69<333232667==7399875=1;8=<B;9<;>@?@??>6;23997>A1:=88=ABBBBBBBBBBBBBBBBBBBBBA=88=:1A>79932;6>??@?@>;<9;B<=8;1=5789937==7664<@<7=4774999999999>;;>999999947; 99947 749>>99999449<33<95:>947 749> ; 12
:4?4179;;B0B69A40<02:1<42700?9079?7463692<29395:15?994@4999>9998499@A@992:;:1;0?9@6@9<?<>;39;B93BB;@>6A8@B6B>19<0B0779;A>3>8BBBBBBBBBBBBBBBBBBBBBB8>3>A;9770B0<91>B6B7AA?>@2BB39B;93;5<?30@?@9?0=8A439>2>999999999947499999999>;B 9B043 40959090B9=9B30<B055B0=3 40B> 6 -1
527<03>?590934B;9?9:>:5<0=99A4039A=1=134;5;914<>:2799<7<9996999>19>AB7>>0?550?9A97=7>?A5A519?B>1995B6=84893970>?9B9=34?B6;@=BBBBBBBBBBBBBBBBBBBBBB=@;6B?43=9B9?>079393BB7781991>B?915<?A1087B9706>8219A0A999999999423<999999996?B >8:1; ;9>24:4094@>8;9?B9<2906; ;9B@ < -1
2;3601A72>9>12959A>4A4<?9@9982019B@06:;1?<54:;?@>:=995=?>992999A04A893A6:72<9A48>=63A78<B209AB@:992936>1>419=9@A989@;1AB<?7@BBBBBBBBBBBBBBBBBBBBBB@7?<BA1;@989A@9=419;BB=34099:@BA902@78:9==89=9<@=::48:8499>>99991;1649999999=79 7450? ?47125204<7A3?>794@09:2? ?498 6 -1
15;<9:83;6>@:0><98728<5A>79>=:9:4980355:A5<;>?787569><67A9909>>8028>918=4=:?>82476=18==?B:9>898549;41=6:@;:964B84>97?:8967=ABBBBBBBBBBBBBBBBBBBBBBA=7698:?7>=>884@;:95996;;9>45898>9:A=3?966>469@7@>>;=>=;>47749>>05:<;>944999@=9 322:7 7<30;210263B;7739<7:94;7 7<44 3 -1
:=@>46;19@7B:948:@0;??9770B58273:A003;379?65961@9>186?07999:8?A00268:0A>9378?;0=<39;?@?BB:A?27:40B;;933@B;81>980499A@<5=;>8BBBBBBBBBBBBBBBBBBBBBBBA5245<@A94B>3>965>=1A:>?>49>9A:@7;AB=954249>:AA968?5A6@49>2>9949:=6659040B9B763 0209A 92:911002=9834309346319A 9222  10
```

Original local witness file SHA256 values: phase8 882829100eb1349be449dff7929b10c4ea4958fc4a856296b8425a7611f4117f; phase4 period24 ec0a5f3d43e9d92338203802797fd504787e5ddc18ced49ad65f1224271540a6. These are data checkpoints only, not registered accepted proofs.