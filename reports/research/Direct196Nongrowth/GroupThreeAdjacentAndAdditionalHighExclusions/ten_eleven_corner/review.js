"use strict";
function review(input){
 const B=input.build_input,H=new Function(B.hash_helper+";return {utf8,sha256,gitBlob};")();
 const P=new Function(B.parser+";return {decl,compact};")(),C=P.compact;
 const pin=s=>({bytes:H.utf8(s).length,sha256:H.sha256(H.utf8(s)),git_blob:H.gitBlob(H.utf8(s))});
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),checks=[];
 function check(id,ok,evidence){checks.push({id,pass:!!ok,evidence});if(!ok)throw Error(id);}
 function block(s,m){const p=s.indexOf(m);if(p<0)throw Error(m);const e=s.slice(p+1).search(/\n(?:private theorem |theorem |def |#print axioms |end )/);return(e<0?s.slice(p):s.slice(p,p+1+e)).trim();}
 function balanced(s){const st=[],m={")":"(","]":"[","}":"{"};for(const c of s){if("([{".includes(c))st.push(c);if(")]}".includes(c)&&st.pop()!==m[c])return false;}return st.length===0;}
 const S=input.files.source.raw,A=input.files.audit.raw,M=JSON.parse(input.files.endpoints.raw),L=JSON.parse(input.files.ledger.raw);
 for(const [k,v] of Object.entries(input.files))check("file-pin-"+k,same(pin(v.raw),v.pin),v.pin);
 for(const [k,v] of Object.entries(B.parent))if(v&&typeof v.raw==="string"&&v.pin)check("parent-pin-"+k,same(pin(v.raw),v.pin),v.pin);
 for(const [k,v] of Object.entries(B.dependencies))check("dependency-pin-"+k,same(pin(v.raw),v.pin),v.pin);
 check("build-pair-exact",input.custody.two_builds_exact===true,input.custody);
 check("code-input-saved-first",input.custody.builder.whole_readback&&input.custody.input.whole_readback&&input.custody.builder.saved_before_execution&&input.custody.input.saved_before_execution,input.custody);
 const oldEnd="\nend "+B.module+"\n",insertStart=S.indexOf("\n/-! The earlier two public endpoints remain literal.");
 check("exact-parent-source-inverse",insertStart>0&&S.slice(0,insertStart)+oldEnd===B.parent.source.raw,{parent:B.parent.source.pin,extension_bytes:pin(S.slice(insertStart,-oldEnd.length)).bytes});
 check("exact-parent-audit-prefix",A.startsWith(B.parent.audit.raw),B.parent.audit.pin);
 const ns=["eleven_following_guard_restriction","seven_ten_eleven_future_guard_restriction","seven_ten_eleven_three_guard_restriction"];
 const declarations=ns.map(n=>P.decl(S,"theorem "+n));
 check("exact-full3-arities",same(declarations.map(x=>x.names.length),[6,5,5]),declarations.map(x=>x.names));
 check("metadata-endpoints",M.full_endpoints===3&&same(M.arguments,[6,5,5])&&same(M.source,pin(S))&&same(M.audit,pin(A)),M);
 for(let i=0;i<ns.length;i++){
  const d=declarations[i],fq=B.module+"."+ns[i],full="∀ "+d.domain+", "+d.result;
  check("literal-audit-"+ns[i],A.includes("example : "+full+" := @"+fq+"\n\n#print axioms "+fq),{arguments:d.names.length,type:full});
  check("balanced-public-type-"+ns[i],balanced(d.header),{header:pin(d.header)});
  check("axioms-line-"+ns[i],S.includes("#print axioms "+ns[i])&&A.includes("#print axioms "+fq),fq);
 }
 for(const n of ns.slice(0,2))check("whole-old-public-"+n,block(S,"theorem "+n)===block(B.parent.source.raw,"theorem "+n),pin(block(S,"theorem "+n)));
 check("whole-old-private8",block(S,"private theorem zero_eight_pair_forces_nines")===block(B.parent.source.raw,"private theorem zero_eight_pair_forces_nines"),pin(block(S,"private theorem zero_eight_pair_forces_nines")));
 const gn=P.decl(block(S,"private theorem zero_pair_at_forces_nines"),"private theorem zero_pair_at_forces_nines"),pt=P.decl(block(S,"private theorem eleven_ten_corner_forces_seventeen"),"private theorem eleven_ten_corner_forces_seventeen"),nw=declarations[2],old=declarations[1];
 check("generic12-arguments",gn.names.length===12,gn.names);
 check("point7-arguments",pt.names.length===7,pt.names);
 check("new-domain-literal-old5",C(nw.domain)===C(old.domain),nw.domain);
 check("new-header-exact",nw.header===B.header,{header:pin(nw.header)});
 check("new-proof-exact",nw.body.trim()===B.proof.trim(),pin(nw.body.trim()));
 check("generic-header-exact",gn.header===B.generic_header,pin(gn.header));
 check("generic-proof-exact",gn.body.trim()===B.generic_proof.trim(),pin(gn.body.trim()));
 check("point-header-exact",pt.header===B.point_header,pin(pt.header));
 check("point-proof-exact",pt.body.trim()===B.point_proof.trim(),pin(pt.body.trim()));
 const headResult=x=>C(x.result.slice(x.result.indexOf("(iterPairs f L 6).1"),x.result.indexOf("(Direct196Nongrowth.DoubleLowGuard")));
 check("all10-leading-fields-retained",headResult(nw)===headResult(old),headResult(nw));
 check("guards-conclusion-only",!nw.domain.includes("DoubleLowGuard")&&same(Array.from(nw.result.matchAll(/DoubleLowGuard \(s (\d+)\)/g),m=>+m[1]),[6,7,9]),[6,7,9]);
 check("no-eighth-guard",!nw.header.includes("DoubleLowGuard (s 8)")&&!pt.header.includes("DoubleLowGuard")&&!pt.body.includes("DoubleLowGuard"),"Point proof uses actual equations only; exact guards6,7,9 appear only in new conclusion.");
 check("retained-source-options",S.slice(0,S.indexOf("namespace "))===B.parent.source.raw.slice(0,B.parent.source.raw.indexOf("namespace ")),"All original imports and options unchanged.");
 check("ordinary-Lean-only",!/(\bsorry\b|\badmit\b|native_decide|by_contra|Nat\.strong_induction_on|set_option\s+linter|\bunsafe\b|^axiom )/m.test(S),"No new axioms, holes, native decision or linter changes.");
 const oldReport=JSON.parse(B.parent.author_report.raw);
 check("prior470-reused",oldReport.checks===470&&oldReport.findings_count===17&&oldReport.status==="SOURCE_ONLY_UNCOMPILED",{report:B.parent.author_report.pin,checks:470,findings:17,reexecuted:false});
 const foundation=B.dependencies.Foundation.raw,double=B.dependencies.Double.raw;
 for(const token of ["def Admissible","theorem column_equation","def carry","def output","theorem carry_bounded","theorem admissible_next","def iterPairs"])check("Foundation-API-"+token,foundation.includes(token),B.dependencies.Foundation.pin);
 check("Foundation-symmetry-projection",foundation.includes("(∀ i, i < L → q i = q (L - 1 - i))")&&pt.body.includes("hf.2.2.2.1 0"),"Actual admissibility symmetry at0.");
 check("Double-definition-exact",C(double).includes(C("a % 5 = 2 ∧ s = 0 ∧ t ≤ 1")),{definition:double});
 const p=C(pt.body),g=C(gn.body),b=C(nw.body);
 const fragments=[
  ["same-prefix-frame","frame_F_ten_eleven f L hf hRoom hPrefix ⟨by omega,by omega⟩"],
  ["same-A-frame","frame_A_zero_one a (L+1) hA (by omega) hAPrefix (by omega)"],
  ["same-E-frame","frame_E_seven_eight e (L+2) hE (by omega) hEPrefix ⟨by omega,by omega⟩"],
  ["same-D-frame","frame_D_ten_eleven d (L+3) hD (by omega) hDPrefix ⟨by omega,by omega⟩"],
  ["same-U-frame","frame_U_six_small u (L+3) hU (by omega) hUPrefix hU7"],
  ["same-R-frame","frame_R_twelve_small r (L+3) hR (by omega) hRPrefix hR7"],
  ["same-Q-frame","frame_Q_five q (L+3) hQ (by omega) hQPrefix ⟨hQ7Lower,hQ7Upper⟩"],
  ["iterPairs-six","have hSix : iterPairs f L 6=(L+3,q)"],
  ["iterPairs-seven","have hSeven : iterPairs f L 7=(L+4,s)"],
  ["internal-room-ten","have hRoom10 : 10≤L"],
  ["room-equality-case","by_cases hL9 : L=9"],
  ["room-symmetry","change f 0=f 8 at he"],
  ["room-keeps-wraps","rcases hF8 with h | h <;> omega"],
  ["A9-lower","have hA9Lower : 6≤a 9"],
  ["F9-growth","growing_balance f L 9 hf (by omega) (by omega) hFGrow"],
  ["F9-cancel","output f 9+10*carry f 10=f 9+carry f 9"],
  ["both-F8-wraps","rcases hF8 with hSmall | hLarge"],
  ["A8-output","have hAOut8 : output a 8=9"],
  ["A8-back","have hABack8 : backCarry a (L+1) 8=0"],
  ["A9-back","back_nine_step a (L+1) 8 hA (by omega) hA8"],
  ["A9-upper","have hA9Upper : a 9≤9"],
  ["E9-correlation","have hE9eq : e 9=a 9+9"],
  ["E9-bounds","have hE9Bounds : 15≤e 9 ∧ e 9≤18"],
  ["D9-correlation","have hD9eq : d 9+8=e 9"],
  ["pair9","zero_pair_at_forces_nines d (L+3) 9 hD (by omega) hDNg hDLow9 hDBack9 (by omega) hUNg hULow9 hUBack9"],
  ["E9-seventeen","have hE9 : e 9=17"],
  ["D10-lower","have hD10Lower : 7≤d 10"],
  ["E10-growth","growing_balance e (L+2) 10 hE (by omega) (by omega) hEGrow"],
  ["E10-cancel","output e 10+10*carry e 11=e 10+carry e 10"],
  ["pair10","zero_pair_at_forces_nines d (L+3) 10 hD (by omega) hDNg hDLow10 hDBack10 hD10Lower hUNg hULow10 hUBack10"],
  ["R10-actual","change r 10=18 at hR10"],
  ["Q8","have hQ8 : q 8=17"],
  ["Q9","have hQ9 : q 9=18"],
  ["Q10-free-bit","have hQ10eq : q 10=17+backCarry r (L+3) 11"],
  ["Q10-bounds","have hQ10Bounds : 17≤q 10 ∧ q 10≤18"],
  ["S9","have hS9 : s 9=17"],
  ["S10","have hS10 : s 10=q 10"],
  ["S-back10","have hSBack10 : backCarry s (L+4) 10=1"],
  ["point-complete","exact ⟨hS9,hSBack10⟩"]
 ];
 for(const [id,fragment] of fragments)check("point-"+id,p.includes(C(fragment)),fragment);
 for(const [id,fragment] of [
  ["generic-room","(hi : i<N)"],["generic-next","backCarry d N (i+1)=0 ∧ backCarry u N (i+1)=0"]
 ])check(id,C(gn.header).includes(C(fragment)),fragment);
 for(const [id,fragment] of [
  ["generic-D-back","have hDBStep := back_step d N i hd hi"],
  ["generic-U-back","have hUBStep := back_step u N i hU hi"],
  ["generic-D-clock","exact if_pos hDNg"],
  ["generic-D-emission","nongrowing_balance d N i hd hi hDNg"],
  ["generic-U-nine","back_nine_step u N i hU hi hUNine"],
  ["generic-U-emission","nongrowing_balance u N i hU hi hUNg"],
  ["generic-whole-result","exact ⟨hDNine,hUNine,hREighteen,hDBackNext,hUBackNext⟩"]
 ])check(id,g.includes(C(fragment)),fragment);
 for(const [id,fragment] of [
  ["old-five-call","seven_ten_eleven_future_guard_restriction f L hf hRoom hPrefix"],
  ["old-branches-same-guards","hBranches hGuard6 hGuard7"],
  ["point-seven-call","eleven_ten_corner_forces_seventeen f L hf hRoom hPrefix.1 hF7 hCorner"],
  ["same-S9-state","change s 9=17 ∧ backCarry s (L+4) 10=1 at hPoint"],
  ["mirror9","have hMirror : L+4-1-9=L+4-10"],
  ["actual-guard9-inlets","(carry s 9+backCarry s (L+4) 10) (carry t 9+backCarry t (L+4) 10)"],
  ["guard9-rewrite","rw [hPoint.1,hPoint.2] at hGuard9"],
  ["guard9-definition","unfold Direct196Nongrowth.DoubleLowGuard at hGuard9"],
  ["F10-preserved","exact Or.inl hTen"],
  ["F11-thirteen","exact Or.inr ⟨hF7,Or.inl hThirteen⟩"],
  ["F11-fourteen","exact Or.inr ⟨hF7,Or.inr (Or.inl hFourteen)⟩"],
  ["F11-fifteen","exact Or.inr ⟨hF7,Or.inr (Or.inr hFifteen)⟩"]
 ])check("consumer-"+id,b.includes(C(fragment)),fragment);
 const corner=input.saved_column8_corner;
 check("saved32-corner-count",corner.length===32,{original:B.prior_data.result,count:corner.length,producer_executed:false});
 for(let k=0;k<corner.length;k++){
  const x=corner[k];
  check("old-corner-row-"+k,x.exit===11&&x.column7[6]===10&&x.column7[7]===6&&[7,16].includes(x.F8)&&same(x.column8.slice(1,6),[9,10,9,9,18])&&x.back9[3]===0&&x.back9[4]===0,{F8:x.F8,column7:x.column7,column8:x.column8,back9:x.back9});
 }
 const div=n=>Math.floor(n/10),out=(q,l)=>(q+l)%10;
 const ng=(q,l,b,bn)=>2*q+l+bn-10*(div(q+l)+b);
 const grow=(q,prev,l,b,bprev)=>q+prev+l+b-10*(div(q+l)+bprev);
 const guard=(a,s,t)=>a%5===0||(a%5===1&&2*s+t<=5)||(a%5===2&&s===0&&t<=1)||(a%5===4&&(s===2||(s===1&&t>=1)));
 const zeroStates=[];let zeroTrials=0;
 for(let d=7;d<=18;d++)for(let db=0;db<=1;db++)for(let ub=0;ub<=1;ub++){
  zeroTrials++;if(div(d+db)!==0)continue;
  const u=ng(d,1,0,db);if(u<0||u>18||div(u+ub)!==0)continue;
  const r=ng(u,0,0,ub);zeroStates.push({d,u,r,D_back_next:db,U_back_next:ub});
 }
 check("generic-zero-pair-all48",zeroTrials===48&&same(zeroStates,[{d:9,u:9,r:18,D_back_next:0,U_back_next:0}]),{trials:zeroTrials,states:zeroStates});
 const aRows=[],surviveA=[];
 for(const f8 of [7,16])for(let f9=0;f9<=18;f9++)for(let fb10=0;fb10<=1;fb10++){
  const fb9=div(f9+fb10),fb8=div(f8+fb9),fl9=div(f8+1),a9=grow(f9,f8,fl9,fb9,fb8);
  if(a9>9)continue;
  const e9=a9+9,d9=e9-8;
  const x={f8,f9,fb10,fb9,fb8,fl9,a9,e9,d9};aRows.push(x);
  check("A9-lower-upper-"+aRows.length,a9>=6&&a9<=9&&e9>=15&&e9<=18&&d9>=7,x);
  if(d9===9)surviveA.push(x);
 }
 check("both-wraps-survive-first-pair",same([...new Set(surviveA.map(x=>x.f8))],[7,16])&&surviveA.every(x=>x.a9===8&&x.e9===17&&[1,10].includes(x.f9)),surviveA);
 const d10Rows=[],d10Survive=[];
 for(let e10=0;e10<=18;e10++)for(let eb11=0;eb11<=1;eb11++){
  const eb10=div(e10+eb11),d10=grow(e10,17,1,eb10,1),x={e10,eb11,eb10,d10};
  d10Rows.push(x);
  check("D10-lower-"+d10Rows.length,d10>=7&&d10===out(e10,1)+7+eb10,x);
  if(d10===9)d10Survive.push(x);
 }
 check("second-pair-keeps-both-E10-wraps",same([...new Set(d10Survive.map(x=>x.e10))],[1,10]),d10Survive);
 const finalRows=[];
 for(let rb11=0;rb11<=1;rb11++){
  const q8=ng(18,0,1,1),q9=ng(18,1,1,1),q10=ng(18,1,1,rb11);
  const s8=grow(q8,10,1,1,1),s9=grow(q9,q8,1,1,1),s10=grow(q10,q9,1,1,1);
  const x={rb11,q8,q9,q10,s8,s9,s10,s_back10:1};finalRows.push(x);
  check("final-correlated-column-"+rb11,q8===17&&q9===18&&q10===17+rb11&&s8===9&&s9===17&&s10===q10&&s10>=17,x);
  for(let sl9=0;sl9<=1;sl9++)for(let tl9=0;tl9<=1;tl9++)for(let tb10=0;tb10<=1;tb10++)
    check("guard9-false-"+[rb11,sl9,tl9,tb10].join("-"),!guard(s9,sl9+1,tl9+tb10),{s9,sl9,s_back10:1,tl9,tb10});
 }
 for(const f8 of [7,16])check("minimum-room-wrap-"+f8,f8!==18,{L9_symmetry:"F8=F0=18",F8:f8,consequence:"L>=10 follows from L>=9"});
 check("ledger-whole-chain",L.derived_room.minimum_L===10&&same(L.exact_guard_indices,[6,7,9])&&L.guard8_not_used===true&&same(L.reduced_F10_pairs,[[4,9],[5,10],[6,11]])&&same(L.reduced_F11_pairs,[[13,9],[14,10],[15,11]]),L);
 const findings=[
  "This is an author source/DATA review. Lean compile, official replay, imported audit and acceptance remain pending.",
  "All earlier full2 source bytes, proof bodies, full6/full5 types and imported audit are retained literally; the new successor appends one full5 endpoint.",
  "The new endpoint keeps exactly the prior five caller inputs. Guards6,7,9 are conclusion-side implications on the SAME seventh iterate, not added domain premises.",
  "The original two-guard endpoint remains available. Its F11/Q10 corner is removed only when the exact ninth guard is also supplied.",
  "The private actual point needs no guard at8 or9: it derives S9=17 and reflected S carry10=1 solely from the retained corner and actual row relations.",
  "Room L>=10 is proved internally by symmetric F0=F8 when L=9; both F8=7 and16 contradict F0=18.",
  "The new arbitrary-index zero-pair helper is a transparent index generalization of the frozen private8 proof. The original fixed helper stays unchanged.",
  "Both calls use the SAME D and U at indices9 and10 with actual next-column nongrowth maps; no hypothetical replacement row is introduced.",
  "The first pair forces D9=U9=9, R9=18 and E9=17. The following growing E equation supplies D10>=7 for the second pair.",
  "The second pair forces R10=18; all actual reflected and forward carries needed by R/Q/S are then derived by existing small/high/column helpers.",
  "The last R reflected bit remains free. Q10 and S10 both retain17/18, and each forces the same reflected S carry10=1.",
  "The ninth DoubleLowGuard fails because17 mod5=2 while its actual first inlet is at least1, for every second inlet.",
  "All three F10 pairs and all three remaining F11 pairs survive. No whole F10 or whole F11 impossibility is claimed.",
  "The saved32 column8 windows were read as fixed DATA. Their free reflected9 bits do not justify arbitrary later tails; the new actual equations provide the restriction.",
  "The old711/2048 graph, former prefix producer and any actual orbit search were not executed.",
  "The focused scalar checks cover the generalized zero-pair implication and the exact new column9/10 balances; they are supplementary DATA, not a substitute for the Lean proof.",
  "No finite symmetric realization, actual196 occurrence, selected-Q certificate or global first-hit conclusion is claimed.",
  "Builder and complete build input were genuinely saved and whole-read before two exact builds; this checker and complete review input were likewise saved before its DATA executions."
 ];
 return {schema:"p196-eleven-ten-ninth-guard-author-v1",verdict:"PASS_SOURCE_DATA_ONLY",checks:checks.length,findings_count:findings.length,
  checks_detail:checks,findings,source:pin(S),audit:pin(A),full_arguments:[6,5,5],
  complete_types:declarations.map(d=>"∀ "+d.domain+", "+d.result),private_types:[gn.header,pt.header],
  zero_pair:{trials:zeroTrials,states:zeroStates},A9_rows:aRows,A9_after_first_pair:surviveA,D10_rows:d10Rows,D10_after_second_pair:d10Survive,final_correlations:finalRows,
  reused_parent_authority:B.parent.author_report.pin,status:"SOURCE_ONLY_UNCOMPILED",native_stages:0};
}