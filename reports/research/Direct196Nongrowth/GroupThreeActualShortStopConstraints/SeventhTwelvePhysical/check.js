"use strict";
function review(input){
 const B=input.build_input,H=new Function(B.hash_helper+";return {utf8,sha256,gitBlob};")();
 const P=new Function(B.parser+";return {decl,compact,trimComments,topAt,prop,spine};")();
 const pin=s=>({bytes:H.utf8(s).length,sha256:H.sha256(H.utf8(s)),git_blob:H.gitBlob(H.utf8(s))});
 const checks=[],same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),C=P.compact;
 function check(id,pass,evidence){checks.push({id,pass:!!pass,evidence});if(!pass)throw Error(id);}
 function block(s,m){const p=s.indexOf(m);if(p<0)throw Error(m);const e=s.slice(p+1).search(/\n(?:private theorem |theorem |def |#print axioms |end )/);return(e<0?s.slice(p):s.slice(p,p+1+e)).trim();}
 for(const[k,x]of Object.entries(B.dependencies))check("dependency-"+k,same(pin(x.raw),x.pin),x.pin);
 for(const[k,x]of Object.entries(input.files))check("artifact-"+k,same(pin(x.raw),x.pin),x.pin);
 check("builder-and-input-saved-before-build",input.custody.builder.whole_readback&&input.custody.input.whole_readback&&input.custody.builder.saved_before_execution&&input.custody.input.saved_before_execution,input.custody);
 check("two-complete-builds",input.two_builds_exact===true,"all five complete outputs");
 const src=input.files.source.raw,audit=input.files.audit.raw,meta=JSON.parse(input.files.endpoints.raw),ledger=JSON.parse(input.files.ledger.raw);
 check("single-source-import",same(src.split("\n").filter(x=>x.startsWith("import ")),["import P196.Direct196Nongrowth.GroupThreeEightPrefixBackZeroFuture"]),B.imports);
 check("complete-scope",src.includes("open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization")&&audit.includes("open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization"),"iterPairs/backCarry names are in scope");
 for(const n of B.helperNames)check("literal-private-helper-"+n,block(src,"private theorem "+n)===B.helpers[n]&&block(src,"private theorem "+n)===block(B.dependencies.prior_zero.raw,"private theorem "+n),pin(B.helpers[n]));
 for(const n of ["carry_bounded","folded_carry_transition","back_column_equation","output_bounded","next_column_overflow_interior","next_column_overflow_outer","next_column_no_overflow","admissible_next","iterPairs"])
  check("Foundation-api-"+n,new RegExp("(?:theorem|def) "+n+"(?:\\s|\\()").test(B.dependencies.Foundation.raw),B.dependencies.Foundation.pin.git_blob);
 for(const s of ["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"])
  check("unchanged-option-"+s,src.includes("set_option "+s)&&audit.includes("set_option "+s),s);
 function actual(q,eta){
  const low=[0],back=Array(q.length+1).fill(0);back[q.length]=eta;
  for(let i=0;i<q.length;i++)low.push(Math.floor((q[i]+low[i])/10));
  for(let i=q.length-1;i>=0;i--)back[i]=Math.floor((q[i]+back[i+1])/10);
  const clock=back[0],out=q.map((x,i)=>(x+low[i])%10+
   (clock===0?(x+back[i+1])%10:i===0?1:(q[i-1]+back[i])%10));
  const nextLow=[0];for(const x of out)nextLow.push(Math.floor((x+nextLow[nextLow.length-1])/10));
  return{q,eta,low,back,clock,out,nextLow};
 }
 const records=[];
 for(let ri=0;ri<B.rows.length;ri++){
  const r=B.rows[ri],body=block(src,"private theorem "+r.name),l=ledger.frames[ri],cases=[];
  check(r.name+"-literal-prefix",body.includes("= ["+r.prefix.join(", ")+"])"),r.prefix);
  check(r.name+"-room",body.includes("(hL : "+r.hL+" ≤ L)"),r.hL);
  check(r.name+"-additional-input",!r.extraBinder||body.includes(r.extraBinder),r.extraBinder||null);
  check(r.name+"-complete-extra-result",!r.extraResult||body.includes(r.extraResult),r.extraResult||null);
  check(r.name+"-ledger",same(l.prefix,r.prefix)&&same(l.back,r.back)&&same(l.out,r.out),l);
  for(let i=0;i<r.prefix.length;i++){
   check(r.name+"-prefix-projection-"+i,body.includes("xs["+i+"]?.getD 0"),r.prefix[i]);
   check(r.name+"-low-recurrence-"+(i+1),body.includes("change (q "+i+" + carry q "+i+") / 10"),i+1);
  }
  for(const i of r.backOrder)check(r.name+"-actual-back-"+i,body.includes("have hb"+i+" : backCarry q L "+i+" = "+r.back[i]),r.back[i]);
  check(r.name+"-actual-clock",body.includes("simpa only [backCarry, Nat.sub_zero] using hb0"),r.grow);
  check(r.name+"-actual-next-admissible",body.includes("NormalizationBridge.admissible_next q L hq")&&body.includes("rw [hWidth] at he"),"same row and width");
  for(let i=0;i<r.out.length;i++){
   check(r.name+"-fixed-output-"+i,body.includes("have hy"+i+" : nextColumns q L "+i+" = "+r.out[i]),r.out[i]);
   if(!(r.grow&&i===0))check(r.name+"-normalized-emission-"+i,body.includes("change nextColumns q L "+i+" + 10 * (carry q "+(i+1)+" + backCarry q L "+(r.grow?i-1:i)+") ="),"actual normalized index");
  }
  const extras=ri===3?[2,3]:ri===4?[0,1,2,3,4,5,6,7]:ri===6?[1,2]:[null];
  for(const x of extras)for(let eta=0;eta<=1;eta++)cases.push(actual(x===null?r.prefix:r.prefix.concat(x),eta));
  check(r.name+"-all-local-clocks",cases.every(z=>z.clock===r.grow),cases.map(z=>z.clock));
  check(r.name+"-all-fixed-coefficients",cases.every(z=>same(z.out.slice(0,r.out.length),r.out)),r.out);
  check(r.name+"-all-low-carries",cases.every(z=>same(z.low.slice(0,l.low.length),l.low)),l.low);
  check(r.name+"-all-reflected-carries",cases.every(z=>r.back.every((b,i)=>z.back[i]===b)),r.back);
  check(r.name+"-admissible-coefficient-range",cases.every(z=>z.out.every(y=>0<=y&&y<=18)),"necessary local data only");
  if(ri===2)check("E-actual-free-seventh-bit",cases.every(z=>z.out[7]===2+z.back[7]),"D7=2+backE7");
  if(ri===3)check("D-small-seventh-output",cases.every(z=>z.out[7]<=7),"U7<=7");
  if(ri===5)check("R-actual-free-seventh-bit",cases.every(z=>z.out[6]===1+z.back[7]),"Q6=1+backR7");
  if(ri===6){
   check("Q-seventh-guard-coefficient",cases.every(z=>[7,8].includes(z.out[6])),"S6=7 or8");
   check("Q-seventh-guard-low-carry",cases.every(z=>z.nextLow[6]===1),"actual carry S6=1");
  }
  records.push({name:r.name,cases_count:cases.length,cases});
 }
 check("seven-complete-frames",records.length===7&&records.reduce((n,x)=>n+x.cases_count,0)===32,"32 local carry completions, no old graph/census");
 const byName=Object.fromEntries(B.rows.map(r=>[r.name,r]));
 for(const n of ["frame_E_nine","frame_D_two_three","frame_R_ten","frame_Q_one_two"]){
  const r=byName[n],body=block(src,"private theorem "+n);
  check(n+"-literal-tail-proof",body.includes(r.afterOutput),pin(r.afterOutput));
 }
 const joint=[];
 for(let eb7=0;eb7<=1;eb7++)for(let db8=0;db8<=1;db8++)for(let rb7=0;rb7<=1;rb7++){
  const d7=2+eb7,u7=2*d7+db8,q6=1+rb7,s6=6+q6;
  const z={eb7,db8,rb7,d7,u7,r6:10,q6,s6,carryS6:1};
  check("free-boundary-join-"+eb7+db8+rb7,u7<=7&&[7,8].includes(s6),z);joint.push(z);
 }
 check("both-S6-boundaries-retained",same([...new Set(joint.map(z=>z.s6))].sort((a,b)=>a-b),[7,8]),"no suppressed alternative");
 const d=P.decl(src,"theorem seven_twelve_future_guard_obstruction"),ep=meta.endpoints[0],fields=P.spine(P.prop(d.result));
 check("public-exact-five-arguments",same(d.names,["f","L","hf","hRoom","hPrefix"])&&ep.arguments===5,d.names);
 check("public-whole-header",d.header===B.header,d.header);
 check("public-whole-type",ep.complete_type==="∀ "+d.domain+", "+d.result,ep.complete_type);
 check("public-literal-audit",audit.includes("example : "+ep.complete_type+" := @"+ep.name),pin(ep.complete_type));
 check("public-seven-result-fields",fields.length===7,fields.map(x=>x.raw));
 check("same-iterPairs-width",C(fields[0].raw)==="(iterPairsfL7).1=L+4",fields[0].raw);
 check("same-iterPairs-admissibility",C(fields[1].raw)==="Admissible(L+4)(iterPairsfL7).2",fields[1].raw);
 check("three-literal-nongrowth-fields",fields.slice(2,5).every(x=>x.raw.includes("carry")&&x.raw.endsWith("=0")),fields.slice(2,5).map(x=>x.raw));
 check("both-seventh-values",C(fields[5].raw)==="(iterPairsfL7).26=7∨(iterPairsfL7).26=8",fields[5].raw);
 check("actual-sixth-low-carry",C(fields[6].raw)==="carry(iterPairsfL7).26=1",fields[6].raw);
 check("no-extra-public-domain",d.groups.length===5&&!d.domain.includes("backCarry")&&!d.domain.includes("carry")&&!d.domain.includes("f 8"),"only given first8");
 const supplier=P.decl(B.dependencies.zero8.raw,"theorem q_five_prefix_three_nongrowth");
 check("public-Q-five-interface",same(supplier.names,["q","L","hq","hL","hp"])&&supplier.domain.includes("5≤L")&&supplier.domain.includes("[11,2,7,16,17]"),supplier.header);
 const bare=supplier.result.slice(supplier.result.indexOf("carry q L=1")),sf=P.spine(P.prop(bare));
 check("supplier-sixteen-fields",sf.length===16,sf.map(x=>x.raw));
 check("supplier-three-clocks",sf[3].raw==="carry s N=0"&&sf[6].raw==="carry t N=0"&&sf[9].raw==="carry w N=0",[sf[3].raw,sf[6].raw,sf[9].raw]);
 check("whole-main-proof",d.body===B.proof.trim(),pin(B.proof));
 for(const call of [
 "frame_F_twelve f L hf hRoom hPrefix",
 "frame_A_two a (L+1) hA (by omega) hAPrefix",
 "frame_E_nine e (L+2) hE (by omega) hEPrefix",
 "frame_D_two_three d (L+3) hD (by omega) hDPrefix hD7",
 "frame_U_five_small u (L+3) hU (by omega) hUPrefix hU7",
 "frame_R_ten r (L+3) hR (by omega) hRPrefix",
 "frame_Q_one_two q (L+3) hQ (by omega) hQPrefix hQ6",
 "q (L+3) hQ (by omega) hQPrefix5"])
  check("exact-call-"+call,d.body.includes(call),call);
 for(const s of ["change d 7 = 2 + backCarry e (L+2) 7 at hD7eq",
 "change q 6 = 1 + backCarry r (L+3) 7 at hQ6eq",
 "congrArg (fun xs : List Nat => xs.take 5) hQPrefix",
 "simp only [iterPairs,hwF,hwA,hwE,hwD,hwU,hwR,hwQ]",
 "exact ⟨rfl,hS,hSNg,hTNg,hWNg,hS6,hSLow6⟩"])
  check("main-bridge-"+s,d.body.includes(s),s);
 check("known-Q-five-review",B.provenance.q_five_independent_report==="4e9202d5cc2632c0d0100672ae0307939e4b9d20"&&same(B.provenance.q_five_review,[1155,14]),B.provenance);
 check("no-ray-call",!src.includes("ray")&&!src.includes("nine_prefix_back_one_future"),"A7=2 gives backA7=0 directly");
 const clean=P.trimComments(src);
 check("source-balanced",P.topAt(clean,"\u0000")===-1,"complete source");
 check("audit-balanced",P.topAt(P.trimComments(audit),"\u0000")===-1,"complete audit");
 check("no-unproved-shortcut",!/(?:\bsorry\b|\badmit\b|\baxiom\s|native_decide|#eval|by_contra|simp_all)/.test(clean),"ordinary proofs only");
 check("single-public-endpoint",(src.match(/^theorem /gm)||[]).length===1&&meta.full_endpoints===1,"full5");
 check("single-full-audit",(audit.match(/^example :/gm)||[]).length===1&&audit.includes("#print axioms "+ep.name),"whole full5 and axiom suffix");
 check("source-audit-pins",same(meta.source,input.files.source.pin)&&same(meta.audit,input.files.audit.pin),{source:meta.source,audit:meta.audit});
 check("native-zero",meta.native_stages===0&&meta.status==="SOURCE_ONLY_UNCOMPILED",meta.status);
 const findings=[
 "The full5 domain fixes exactly the first8 F coefficients and an admissible width of at least8.",
 "All seven transition frames use the actual low/reflected carries and Foundation column equations.",
 "A7=2 gives the reflected A7 carry zero directly; no finite-ray theorem or tail premise is needed.",
 "D7=2+backE7 preserves both2 and3, and the actual next step gives U7<=7.",
 "The unknown R-back7 stays free; it yields Q6=1 or2 and then S6=7 or8.",
 "The real S5=14 coefficient forces carry S6=1 in both alternatives.",
 "The public Q-prefix5 supplier supplies all three later nongrowth clocks on exactly the same rows.",
 "The exact iterPairs7 width and admissibility remain in the whole public result.",
 "Every public hypothesis and all seven result fields are repeated literally in the imported audit.",
 "Seven primitive helper bodies are exact copies from the reviewed earlier zero-branch source.",
 "The 32 local carry completions and eight boundary joins are supplemental arithmetic checks, not an arbitrary-width proof or realization claim.",
 "The earlier old census and positive F7=1 data were not replayed or changed.",
 "No actual196 occurrence, actual palindrome adapter, native execution, or accepted status is claimed.",
 "Independent source review and the native stages remain separate."];
 return{schema:"p196-seven-twelve-author-review-v1",verdict:"AUTHOR_DATA_PASS",checks:checks.length,findings_count:findings.length,
 source:input.files.source.pin,audit:input.files.audit.pin,full_arguments:5,checks_detail:checks,findings,
 frame_records:records,boundary_joins:joint,complete_type:ep.complete_type,reused_authorities:B.provenance,
 status:"SOURCE_ONLY_UNCOMPILED",native_stages:0};
}
