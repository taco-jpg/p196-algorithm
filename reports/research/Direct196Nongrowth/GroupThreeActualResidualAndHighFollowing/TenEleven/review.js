"use strict";
function review(input){
 const B=input.build_input,H=new Function(B.hash_helper+";return {utf8,sha256,gitBlob};")();
 const P=new Function(B.parser+";return {decl,compact};")(),C=P.compact;
 const pin=s=>({bytes:H.utf8(s).length,sha256:H.sha256(H.utf8(s)),git_blob:H.gitBlob(H.utf8(s))});
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),checks=[];
 function check(id,ok,evidence){checks.push({id,pass:!!ok,evidence});if(!ok)throw Error(id);}
 function block(s,m){const p=s.indexOf(m);if(p<0)throw Error(m);const e=s.slice(p+1).search(/\n(?:private theorem |theorem |def |#print axioms |end )/);return(e<0?s.slice(p):s.slice(p,p+1+e)).trim();}
 function balanced(s){const st=[],m={")":"(","]":"[","}":"{"};for(const c of s){if("([{".includes(c))st.push(c);if(")]}".includes(c)&&st.pop()!==m[c])return false;}return st.length===0;}
 for(const[k,x]of Object.entries(B.dependencies))check("dependency-"+k,same(pin(x.raw),x.pin),x.pin);
 for(const[k,x]of Object.entries(input.files))check("file-"+k,same(pin(x.raw),x.pin),x.pin);
 check("builder-saved-before-execution",input.custody.builder.genuinely_created&&input.custody.builder.whole_readback&&input.custody.builder.saved_before_execution,input.custody.builder);
 check("input-saved-before-execution",input.custody.input.genuinely_created&&input.custody.input.whole_readback&&input.custody.input.saved_before_execution,input.custody.input);
 check("two-builds-exact",input.two_builds_exact===true,"all five complete output bodies");
 const src=input.files.source.raw,audit=input.files.audit.raw,meta=JSON.parse(input.files.endpoints.raw),ledger=JSON.parse(input.files.ledger.raw);
 check("source-balanced",balanced(src),"full source");
 check("audit-balanced",balanced(audit),"full audit");
 check("imports",same(src.split("\n").filter(x=>x.startsWith("import ")),B.imports.map(x=>"import "+x)),B.imports);
 check("audit-import",same(audit.split("\n").filter(x=>x.startsWith("import ")),["import "+B.module]),B.module);
 check("scope",src.includes("open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization Direct196Nongrowth")&&audit.includes("open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization Direct196Nongrowth"),"actual backCarry/iterPairs/DoubleLowGuard");
 for(const o of ["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"])check("option-"+o,src.includes("set_option "+o)&&audit.includes("set_option "+o),o);
 check("no-proof-shortcut",!/\b(?:sorry|admit|native_decide|axiom|by_contra|simp_all)\b|#eval/.test(src),"ordinary source");
 for(const n of B.helper_names)check("literal-helper-"+n,block(src,"private theorem "+n)===B.helpers[n]&&block(src,"private theorem "+n)===block(B.dependencies.prior_zero.raw,"private theorem "+n),pin(B.helpers[n]));
 const names=["eleven_following_guard_restriction","seven_ten_eleven_future_guard_restriction"];
 check("two-public-theorems",same(Array.from(src.matchAll(/^theorem ([A-Za-z0-9_]+)/gm),x=>x[1]),names),names);
 check("full2-audit",(audit.match(/^example : /gm)||[]).length===2&&(audit.match(/^#print axioms /gm)||[]).length===2,"two complete types");
 check("metadata-arities",same(meta.arguments,[6,5]),meta.arguments);
 for(let i=0;i<2;i++){
  const n=names[i],d=P.decl(src,"theorem "+n),m=meta.endpoints[i],typ="∀ "+d.domain+", "+d.result;
  check("endpoint-"+i+"-complete-type",typ===m.complete_type&&d.header===m.header,typ);
  check("endpoint-"+i+"-arity",d.names.length===[6,5][i],d.names);
  check("endpoint-"+i+"-literal-audit",audit.includes("example : "+typ+" := @"+B.module+"."+n),pin(typ));
  check("endpoint-"+i+"-axiom-print",src.includes("#print axioms "+n)&&audit.includes("#print axioms "+B.module+"."+n),n);
 }
 check("generic-point-whole-body",block(src,"theorem "+names[0])===(B.guard_header+" := "+B.guard_proof).trim(),pin(B.guard_proof));
 check("private-corner-whole-body",block(src,"private theorem zero_eight_pair_forces_nines")===(B.corner_header+" := "+B.corner_proof).trim(),pin(B.corner_proof));
 check("actual-frame-whole-body",block(src,"theorem "+names[1])===(B.header+" := "+B.proof).trim(),pin(B.proof));
 const main=P.decl(src,"theorem "+names[1]);
 check("full5-domain",same(main.names,["f","L","hf","hRoom","hPrefix"])&&main.domain.includes("(f 7=10 ∨ f 7=11)"),main.domain);
 check("no-extra-guard-or-tail-domain",!main.domain.includes("DoubleLowGuard")&&!main.domain.includes("backCarry")&&!main.domain.includes("f 8"),"all guards conclusion-side");
 check("both-wraps-retained",main.result.includes("(f 8=7 ∨ f 8=16)"),"no choice of a single wrap");
 check("positive-result-not-False",!main.result.includes("False")&&B.scope.no_False_claim,"both exits retain exact branches");
 for(const n of ["carry_bounded","column_equation","output_bounded","folded_carry_transition","admissible_next","iterPairs"])
  check("Foundation-api-"+n,new RegExp("(?:theorem|def) "+n+"(?:\\s|\\()").test(B.dependencies.Foundation.raw),B.dependencies.Foundation.pin.git_blob);
 check("Q-five-public",P.decl(B.dependencies.zero8.raw,"theorem q_five_prefix_three_nongrowth").names.length===5,B.dependencies.zero8.pin);
 check("Double-guard-exact",B.dependencies.Double.raw.includes("def DoubleLowGuard")&&B.dependencies.Double.raw.includes("a % 5 = 4"),B.dependencies.Double.pin);
 function actual(a,eta){
  const low=[0],back=Array(a.length+1).fill(0);back[a.length]=eta;
  for(const x of a)low.push(Math.floor((x+low[low.length-1])/10));
  for(let i=a.length-1;i>=0;i--)back[i]=Math.floor((a[i]+back[i+1])/10);
  const clock=back[0],out=a.map((x,i)=>(x+low[i])%10+(clock===0?(x+back[i+1])%10:i===0?1:(a[i-1]+back[i])%10));
  const nextLow=[0];for(const x of out)nextLow.push(Math.floor((x+nextLow[nextLow.length-1])/10));
  return{a,eta,low,back,clock,out,nextLow};
 }
 const ranges=[[10,11],[0,1],[7,8],[10,11],[0,3],[0,7],[1,16],[0,18]],frameRecords=[];
 for(let ri=0;ri<B.rows.length;ri++){
  const row=B.rows[ri],body=block(src,"private theorem "+row.name),l=ledger.frames[ri],records=[];
  check(row.name+"-ledger",same(l.prefix,row.prefix)&&same(l.out,row.out)&&same(l.back,row.back),l);
  check(row.name+"-room",body.includes("(hL : "+row.hL+" ≤ L)"),row.hL);
  check(row.name+"-extra-result",body.includes(row.extraResult),row.extraResult);
  if(row.extraBinder)check(row.name+"-additional-domain",body.includes(row.extraBinder),row.extraBinder);
  for(let j=0;j<7;j++){
   check(row.name+"-literal-low-"+j,body.includes("have hp"+j+" : q "+j+" = "+row.prefix[j])&&body.includes("xs["+j+"]?.getD 0"),row.prefix[j]);
   check(row.name+"-actual-low-recurrence-"+j,body.includes("change (q "+j+" + carry q "+j+") / 10 = "),j);
  }
  for(let j=0;j<row.out.length;j++)check(row.name+"-actual-emission-"+j,body.includes("have hy"+j+" : nextColumns q L "+j+" = "+row.out[j])&&body.includes(j===0&&row.grow?"next_column_overflow_outer":"change nextColumns q L "+j+" + 10 *"),row.out[j]);
  for(let x=ranges[ri][0];x<=ranges[ri][1];x++)for(let eta=0;eta<2;eta++){
   const a=actual([...row.prefix,x],eta);
   let extra=true;
   if(ri===0)extra=a.low[8]===1&&a.out[7]+10===x;
   if(ri===1)extra=a.low[8]===0&&a.out[7]===x+7;
   if(ri===2)extra=a.low[8]===0&&a.out[7]===x+3;
   if(ri===3)extra=a.low[8]===1&&a.out[7]+20===2*x+eta&&a.out[7]<=3;
   if(ri===4)extra=a.low[8]===0&&a.out[7]===2*x+eta&&a.out[7]<=7;
   if(ri===5)extra=a.low[8]===0&&a.out[7]===2*x+1+eta&&a.out[7]>=1&&a.out[7]<=16;
   if(ri===6)extra=a.low[7]===0&&a.back[6]===0&&a.out[7]+10*a.low[8]===x+5+a.back[7]&&a.out[7]>=6&&a.out[7]<=15;
   if(ri===7)extra=a.low[6]===1&&a.low[7]===1&&a.nextLow[6]===1&&a.out[6]===3+a.back[7]&&a.nextLow[7]===0;
   check(row.name+"-actual-case-"+x+"-"+eta,a.clock===row.grow&&same(a.out.slice(0,row.out.length),row.out)&&same(a.back.slice(0,7),row.back)&&extra,a);
   records.push(a);
  }
  frameRecords.push({name:row.name,records});
 }
 const tailRecords=[];
 for(let ri=0;ri<3;ri++)for(let x=ranges[ri][0];x<=ranges[ri][1];x++){
  const results=[];
  for(let q8=0;q8<=18;q8++)for(let eta=0;eta<2;eta++){
   const a=actual([...B.rows[ri].prefix,x,q8],eta),out8=(q8+a.low[8])%10,b8=a.back[8],next8=a.out[8];
   const ok=ri===0?next8+10===out8+x+b8&&next8<=11:ri===1?next8===out8+x+b8&&next8<=11:next8===out8+x+b8&&x<=next8;
   if(!ok)throw Error("tail identity "+ri+" "+x+" "+q8+" "+eta);
   results.push({q8,back9:eta,back8:b8,output8:out8,next8});
  }
  check("tail-output-identity-"+ri+"-"+x,results.length===38,results);tailRecords.push({row:ri,q7:x,records:results});
 }
 const guard=(a,s,t)=>a%5===0||(a%5===1&&2*s+t<=5)||(a%5===2&&s===0&&t<=1)||(a%5===4&&(s===2||(s===1&&t>=1)));
 const guardRecords=[];
 for(let s7=6;s7<=15;s7++)for(let sb8=0;sb8<2;sb8++)for(let tb8=0;tb8<2;tb8++){
  const s=actual([2,4,9,14,15,14,11,s7],sb8),t=actual(s.out,tb8);
  const g6=guard(s.a[6],s.low[6]+s.back[7],t.low[6]+t.back[7]);
  const g7=guard(s7,s.low[7]+s.back[8],t.low[7]+t.back[8]);
  const rec={s7,sb8,tb8,T7:t.a[7],S_back7:s.back[7],T_back7:t.back[7],T_low6:t.low[6],T_low7:t.low[7],g6,g7};
  check("joint-guard-"+s7+"-"+sb8+"-"+tb8,!(g6&&g7)||[6,9,10,11].includes(s7),rec);guardRecords.push(rec);
 }
 const cornerRecords=[];
 for(let d8=7;d8<=18;d8++)for(let db9=0;db9<2;db9++)for(let ub9=0;ub9<2;ub9++){
  const dl9=Math.floor((d8+1)/10),db8=Math.floor((d8+db9)/10);
  const u8=2*d8+1+db9-10*(dl9+db8);
  const ub8=Math.floor((u8+ub9)/10),ul9=Math.floor(u8/10),r8=2*u8+ub9-10*(ul9+ub8);
  if(db8!==0||ub8!==0)continue;
  const rec={d8,db9,db8,dl9,u8,ub9,ub8,ul9,r8};
  check("zero-eighth-pair-"+d8+db9+ub9,d8===9&&u8===9&&r8===18&&db9===0&&ub9===0,rec);cornerRecords.push(rec);
 }
 check("nonvacuous-corner",cornerRecords.length===1,cornerRecords);
 const Ecases=[],Acases=[],Fcases=[];
 for(let e8=0;e8<=11;e8++)for(let eb9=0;eb9<2;eb9++){
  const eb8=Math.floor((e8+eb9)/10),d8=e8%10+8+eb8;
  if(d8===9)Ecases.push({e8,eb9,eb8,d8});
 }
 check("corner-E-cases",Ecases.length>0&&Ecases.every(x=>x.e8===1||x.e8===10),Ecases);
 for(let a8=1;a8<=11;a8++)for(let ab9=0;ab9<2;ab9++){
  const ab8=Math.floor((a8+ab9)/10),e8=a8%10+1+ab8;
  if(e8===1||e8===10)Acases.push({a8,ab9,ab8,e8});
 }
 check("corner-A-cases",Acases.length===1&&Acases[0].a8===9&&Acases[0].e8===10,Acases);
 for(let f8=0;f8<=18;f8++)for(let fb9=0;fb9<2;fb9++){
  const fb8=Math.floor((f8+fb9)/10),a8=(f8+1)%10+1+fb8;
  if(a8===9)Fcases.push({f8,fb9,fb8,a8});
 }
 check("corner-F-both-wraps",same([...new Set(Fcases.map(x=>x.f8))],[7,16]),Fcases);
 const sevenRecords=[];
 for(const f7 of [10,11])for(let db8=0;db8<2;db8++)for(let ub8=0;ub8<2;ub8++)for(let rb8=0;rb8<2;rb8++)for(let qb8=0;qb8<2;qb8++){
  const u7=2*(f7-10)+db8,r7=2*u7+ub8,q7=2*r7+1+rb8,qb7=Math.floor((q7+qb8)/10),ql8=Math.floor(q7/10),s7=q7+5+qb7-10*ql8;
  if(![6,9,10,11].includes(s7))continue;
  const rec={f7,db8,ub8,rb8,qb8,u7,r7,q7,s7,corner_relevant:db8===0&&ub8===0};
  if(f7===10&&q7===1){
   check("ten-one-impossible-"+db8+ub8+rb8+qb8,db8===0&&ub8===0&&rb8===0&&cornerRecords[0].r8===18,"zero pair would force reflected R8=1");rec.excluded_by_corner=true;
  }else if(f7===10){
   check("ten-remaining-"+db8+ub8+rb8+qb8,[[4,9],[5,10],[6,11]].some(v=>v[0]===q7&&v[1]===s7),rec);
  }else{
   check("eleven-remaining-"+db8+ub8+rb8+qb8,[[10,6],[13,9],[14,10],[15,11]].some(v=>v[0]===q7&&v[1]===s7),rec);
   if(q7===10)check("eleven-ten-corner-"+qb8,db8===0&&ub8===0&&rb8===1&&Fcases.length===4,rec);
  }
  sevenRecords.push(rec);
 }
 const generic=block(src,"theorem "+names[0]),corner=block(src,"private theorem zero_eight_pair_forces_nines");
 for(const s of ["hMirror6 : N-1-6=N-7","hMirror7 : N-1-7=N-8","backCarry s N 7=1 → backCarry t N 7=0","s 7=6 ∨ s 7=9 ∨ s 7=10 ∨ s 7=11 ∨ s 7=14 ∨ s 7=15","back_nine_step t N 7","back_high t N 7"])check("generic-proof-site-"+s,generic.includes(s),s);
 for(const s of ["back_step d N 8","back_step u N 8","carry d 9=(d 8+1)/10","nongrowing_balance d N 8","have hD8 : d 8=9","have hU8 : u 8=9","back_nine_step u N 8","nongrowing_balance u N 8","r 8=18"])check("corner-proof-site-"+s,corner.includes(s),s);
 for(const s of ["frame_F_ten_eleven","frame_A_zero_one","frame_E_seven_eight","frame_D_ten_eleven","frame_U_six_small","frame_R_twelve_small","frame_Q_five","eleven_following_guard_restriction","q_five_prefix_three_nongrowth",
 "hPoint.2.2.2.2.2.2.2 hGuard6 hGuard7","iterPairs f L 6=(L+3,q)","iterPairs f L 7=(L+4,s)","rw [hSix,hSeven]",
 "have hQNotOne : q 7≠1","zero_eight_pair_forces_nines","have hQTen : 10≤q 7","have hECases : e 8=1 ∨ e 8=10","have hE8 : e 8=10","have hA8 : a 8=9","have hF8 : f 8=7 ∨ f 8=16"])
  check("main-proof-site-"+s,main.body.includes(s),s);
 check("exact-source-only-scope",meta.native_stages===0&&meta.scope.native_stages===0&&meta.scope.both_F7_cases[0]===10&&meta.scope.both_F7_cases[1]===11,meta.scope);
 const findings=[
  "Both public statements and their complete imported audits are bound literally; arities are6 and5.",
  "The main five-input domain retains both F7=10/11 under actual admissibility and width>=9, with no tail or guard premise.",
  "Seven copied Foundation helpers are identical to the source-reviewed donor; their authority is reused without re-review or native promotion.",
  "Eight actual frame lemmas expose every needed small/high/nine reflected carry, numeric index normalization and exact output.",
  "The generic S-point keeps both actual index6 and index7 guards and derives S7 in{6,9,10,11}.",
  "The S7=14 arm uses the actual T7=9+backS8 correlation; both reflected-bit alternatives contradict the retained index6 guard.",
  "The S7=15 arm forces actual T reflected7=1 against the index6 guard.",
  "The common future frame has U6=6,R6=12,Q6=5,S6=11 and preserves all exact widths and three later nongrowth clocks.",
  "The guarded F7=10 result retains only Q7/S7=(4,9),(5,10),(6,11). The possible Q7=1 is removed by the actual eighth-column pair, not a coefficient-only assumption.",
  "The guarded F7=11 result retains(10,6),(13,9),(14,10),(15,11). No positive arm is discarded.",
  "The Q7=10 corner forces D8=U8=9,R8=18 and both reflected9 bits0.",
  "The actual earlier growing maps then force E8=10,A8=9 and retain both F8 wraps7/16.",
  "All component arithmetic checks use the exact public premises and actual linear carry equations; no historical census or producer is executed.",
  "Separate column8 DATA still contains necessary positive windows for both exits. It does not establish finite symmetry, full realization or actual196 occurrence.",
  "The proof result is a restriction, not False. Later columns and actual older-history joins remain open.",
  "All source builder/input files were saved and fully read before execution; two complete builds agree.",
  "This report is an author source/API/arithmetic review only. Independent peer, Lean compile, official replay and full native audit remain pending."
 ];
 return{schema:"p196-seven-ten-eleven-future-author-v1",verdict:"PASS_SOURCE_ONLY",checks:checks.length,findings_count:findings.length,checks_detail:checks,findings,
 source:input.files.source.pin,audit:input.files.audit.pin,full_arguments:[6,5],complete_types:meta.endpoints.map(x=>x.complete_type),
 frame_records:frameRecords,tail_records:tailRecords,joint_guard_records:guardRecords,zero_pair_records:cornerRecords,
 E_corner:Ecases,A_corner:Acases,F_corner:Fcases,seventh_correlations:sevenRecords,reused_authorities:B.provenance,
 status:"SOURCE_ONLY_UNCOMPILED",native_stages:0};
}
