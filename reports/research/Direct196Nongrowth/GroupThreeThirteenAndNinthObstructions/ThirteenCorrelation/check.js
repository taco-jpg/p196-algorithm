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
 check("single-source-import",same(src.split("\n").filter(x=>x.startsWith("import ")),["import P196.Direct196Nongrowth.GroupThreeEightPrefixBackZeroFuture","import P196.Direct196Nongrowth.Double"]),B.imports);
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
  const extras=ri<=2?Array.from({length:19},(_,i)=>i):ri===5?[10,11]:ri===6?[1,2,3,4]:[null];
  for(const x of extras)for(let eta=0;eta<=1;eta++)cases.push(actual(x===null?r.prefix:r.prefix.concat(x),eta));
  check(r.name+"-all-local-clocks",cases.every(z=>z.clock===r.grow),cases.map(z=>z.clock));
  check(r.name+"-all-fixed-coefficients",cases.every(z=>same(z.out.slice(0,r.out.length),r.out)),r.out);
  check(r.name+"-all-low-carries",cases.every(z=>same(z.low.slice(0,l.low.length),l.low)),l.low);
  check(r.name+"-all-reflected-carries",cases.every(z=>r.back.every((b,i)=>z.back[i]===b)),r.back);
  check(r.name+"-admissible-coefficient-range",cases.every(z=>z.out.every(y=>0<=y&&y<=18)),"local arithmetic only");
  check(r.name+"-literal-tail-proof",body.includes(r.afterOutput),pin(r.afterOutput));
  if(ri<=2){
   const c=ri===2?0:3,upper=ri===2?10:13;
   check(r.name+"-actual-output-tail",cases.every(z=>z.out[8]===(z.q[8]+z.low[8])%10+c+z.back[8]),"growing output equation at8");
   check(r.name+"-actual-tail-upper",cases.every(z=>z.out[8]<=upper),upper);
  }
  if(ri===3)check("D-actual-U7",cases.every(z=>z.low[8]===0&&z.out[7]===8+z.back[8]),"U7=8+backD8");
  if(ri===4)check("U-actual-R6",cases.every(z=>z.out[6]===10+z.back[7]),"R6=10+backU7");
  if(ri===5)check("R-actual-Q6",cases.every(z=>z.out[6]+19===2*z.q[6]+z.back[7]),"Q6+19=2R6+backR7");
  if(ri===6){
   check("Q-actual-S6",cases.every(z=>z.out[6]===z.q[6]+6),"S6=Q6+6");
   check("Q-actual-S-low6",cases.every(z=>z.nextLow[6]===1),"actual low6=1");
  }
  records.push({name:r.name,cases_count:cases.length,cases});
 }
 check("seven-complete-frames",records.length===7&&records.reduce((n,x)=>n+x.cases_count,0)===130,"130 bounded local completions, not an old census replay");
 const guard=(a,s,t)=>a%5===0||(a%5===1&&2*s+t<=5)||(a%5===2&&s===0&&t<=1)||(a%5===4&&(s===2||(s===1&&t>=1)));
 const guardStates=[];
 for(let ub7=0;ub7<=1;ub7++)for(let rb7=0;rb7<=1;rb7++)for(let sb=0;sb<=1;sb++)for(let tl=0;tl<=1;tl++)for(let tb=0;tb<=1;tb++){
  const r6=10+ub7,q6=2*r6+rb7-19,s6=q6+6,ok=guard(s6,1+sb,tl+tb),z={ub7,rb7,sb,tl,tb,r6,q6,s6,guard:ok};
  check("exact-guard-gate-"+ub7+rb7+sb+tl+tb,!ok||ub7===1,z);guardStates.push(z);
 }
 check("guard-not-vacuous",guardStates.some(z=>z.guard),"the guard excludes the zero U-back arm only");
 const U7=[];
 for(let db8=0;db8<=1;db8++)for(let ub8=0;ub8<=1;ub8++){
  const u7=8+db8,ub7=Math.floor((u7+ub8)/10),z={db8,ub8,u7,ub7};
  check("U-seven-wrap-"+db8+ub8,ub7!==1||(db8===1&&ub8===1&&u7===9),z);U7.push(z);
 }
 const D8=[];
 for(let d8=0;d8<=10;d8++)for(let db9=0;db9<=1;db9++)for(let ub9=0;ub9<=1;ub9++){
  const db8=Math.floor((d8+db9)/10),u8=d8%10+(d8+db9)%10,ub8=Math.floor((u8+ub9)/10);
  if(db8!==1||ub8!==1)continue;
  const z={d8,db9,ub9,db8,u8,ub8};check("D-eight-forced-nine-"+d8+db9+ub9,d8===9&&u8===9&&db9===1&&ub9===1,z);D8.push(z);
 }
 check("D-eight-nonempty",D8.length===1,D8);
 const inverses={E8:[],A8:[],F8:[]};
 for(let x=0;x<=18;x++)for(let eta=0;eta<=1;eta++){
  const b=Math.floor((x+eta)/10);
  if(x<=13&&((x+1)%10)+b===9){check("E-eight-inverse-"+x+eta,x===8,{x,eta,b});inverses.E8.push({x,eta,b});}
  if(x<=13&&x%10+3+b===8){check("A-eight-inverse-"+x+eta,x===5,{x,eta,b});inverses.A8.push({x,eta,b});}
  if((x+1)%10+3+b===5){check("F-eight-inverse-"+x+eta,x===1||x===10,{x,eta,b});inverses.F8.push({x,eta,b});}
 }
 check("both-F-eight-wraps-retained",same([...new Set(inverses.F8.map(z=>z.x))].sort((a,b)=>a-b),[1,10])&&inverses.F8.length===4,inverses);
 check("intermediate-inverse-nonempty",inverses.E8.length===2&&inverses.A8.length===2,inverses);
 const d=P.decl(src,"theorem seven_thirteen_future_guard_restriction"),ep=meta.endpoints[0];
 check("full-five-domain",same(d.names,["f","L","hf","hRoom","hPrefix"])&&ep.arguments===5,d.names);
 check("whole-public-header",d.header===B.header,d.header);
 check("complete-public-type",ep.complete_type==="∀ "+d.domain+", "+d.result,ep.complete_type);
 check("full-literal-audit",audit.includes("example : "+ep.complete_type+" := @"+ep.name),pin(ep.complete_type));
 check("no-extra-domain",d.groups.length===5&&!d.domain.includes("DoubleLowGuard")&&!d.domain.includes("f 8")&&!d.domain.includes("carry"),"guard is conclusion-side only");
 const lets=d.result.slice(0,d.result.indexOf("(iterPairs f L 7).1"));
 check("same-four-rows-and-S",same(lets.trim().split("\n").map(s=>s.trim()),[
 "let a := nextColumns f L","let e := nextColumns a (L+1)","let d := nextColumns e (L+2)",
 "let u := nextColumns d (L+3)","let s := (iterPairs f L 7).2"]),lets);
 const fields=P.spine(P.prop(d.result.slice(d.result.indexOf("(iterPairs f L 7).1"))));
 check("five-unconditional-plus-guard",fields.length===6,fields.map(x=>x.raw));
 check("literal-actual-guard",fields[5].kind==="arrow"&&C(fields[5].left.raw)===C(`Direct196Nongrowth.DoubleLowGuard (s 6)
      (carry s 6 + carry s (L+4-1-6))
      (carry (nextColumns s (L+4)) 6 + carry (nextColumns s (L+4)) (L+4-1-6))`),fields[5].left.raw);
 const gs=P.spine(fields[5].right),expected=[
 "backCarry u (L+3) 7=1","u 7=9","backCarry u (L+3) 8=1","backCarry d (L+3) 8=1",
 "d 8=9","u 8=9","backCarry d (L+3) 9=1","backCarry u (L+3) 9=1","e 8=8","a 8=5","f 8=1 ∨ f 8=10"];
 check("all-eleven-guarded-fields",gs.length===11&&gs.every((x,i)=>C(x.raw)===C(expected[i])),gs.map(x=>x.raw));
 const DB=B.dependencies.Double.raw;
 check("Double-namespace-and-definition",DB.includes("namespace Direct196Nongrowth")&&DB.includes("def DoubleLowGuard (a s t : Nat) : Prop :="),B.dependencies.Double.pin);
 check("exact-Double-formula",C(DB.slice(DB.indexOf("def DoubleLowGuard"),DB.indexOf("/-- Exact arithmetic")))===C(`def DoubleLowGuard (a s t : Nat) : Prop :=
  a % 5 = 0 ∨
  (a % 5 = 1 ∧ 2 * s + t ≤ 5) ∨
  (a % 5 = 2 ∧ s = 0 ∧ t ≤ 1) ∨
  (a % 5 = 4 ∧ (s = 2 ∨ (s = 1 ∧ 1 ≤ t)))`),"entire public guard");
 const qs=P.decl(B.dependencies.zero8.raw,"theorem q_five_prefix_three_nongrowth");
 check("exact-Q-five-API",qs.names.length===5&&qs.domain.includes("5≤L")&&qs.domain.includes("[11,2,7,16,17]"),qs.header);
 const sf=P.spine(P.prop(qs.result.slice(qs.result.indexOf("carry q L=1"))));
 check("exact-Q-three-clock-projections",sf.length===16&&sf[3].raw==="carry s N=0"&&sf[6].raw==="carry t N=0"&&sf[9].raw==="carry w N=0","unchanged public16-field result");
 check("whole-main-proof",d.body===B.proof.trim(),pin(B.proof));
 for(const s of ["frame_F_thirteen f L hf hRoom hPrefix",
 "frame_A_three a (L+1) hA (by omega) hAPrefix","frame_E_ten e (L+2) hE (by omega) hEPrefix",
 "frame_D_four d (L+3) hD (by omega) hDPrefix","frame_U_five u (L+3) hU (by omega) hUPrefix",
 "frame_R_ten_eleven r (L+3) hR (by omega) hRPrefix hR6",
 "frame_Q_one_four q (L+3) hQ (by omega) hQPrefix hQ6",
 "q (L+3) hQ (by omega) hQPrefix5","simp only [iterPairs,hwF,hwA,hwE,hwD,hwU,hwR,hwQ]",
 "intro hGuard","by_cases hZero : backCarry u (L+3) 7=0",
 "have hD8Cases : d 8=9 ∨ d 8=10","have hSmall : u 8≤1",
 "exact ⟨hUBack7,hU7,hUBack8,hDBack8,hD8,hU8,hDBack9,hUBack9,hE8,hA8,hF8⟩"])
 check("proof-path-"+s,d.body.includes(s),s);
 for(const [q,w]of [["f","L"],["a","(L+1)"],["e","(L+2)"]]){
  check("tail-low-equation-"+q,d.body.includes("change output "+q+" 8 + 10 * carry "+q+" 9 = "+q+" 8 + carry "+q+" 8"),"normalized actual8/9");
  check("tail-back-equation-"+q,d.body.includes("("+q+" 8 + backCarry "+q+" "+w+" 9) / 10"),"actual reflected recurrence");
  check("tail-bit-bound-"+q,d.body.includes("back_bit "+q+" "+w+" 9")&&d.body.includes("carry_bounded "+q+" "+w),"actual bounded bits");
 }
 const clean=P.trimComments(src);
 check("complete-source-balanced",P.topAt(clean,"\u0000")===-1,"whole source");
 check("complete-audit-balanced",P.topAt(P.trimComments(audit),"\u0000")===-1,"whole audit");
 check("no-unproved-shortcuts",!/(?:\bsorry\b|\badmit\b|\baxiom\s|native_decide|#eval|by_contra|simp_all)/.test(clean),"ordinary proof only");
 check("no-ray-dependency",!clean.includes("ray")&&!clean.includes("nine_prefix_back_one_future"),"no tail ray used");
 check("one-public-and-one-audit",(src.match(/^theorem /gm)||[]).length===1&&(audit.match(/^example :/gm)||[]).length===1&&audit.includes("#print axioms "+ep.name),"full5");
 check("source-audit-pins",same(meta.source,input.files.source.pin)&&same(meta.audit,input.files.audit.pin),{source:meta.source,audit:meta.audit});
 check("source-only",meta.native_stages===0&&meta.status==="SOURCE_ONLY_UNCOMPILED",meta.status);
 const findings=[
 "The unchanged five-input shape is admissibility, width>=9 and the exact first8 ending13; no coefficient8 is supplied.",
 "All seven transition frames retain actual low/reflected carries, with literal Foundation helper copies.",
 "The exact seventh-iterate width/admissibility and all three subsequent nongrowth clocks are unconditional.",
 "The conclusion-side guard uses both actual mirrored carry sums at S6, not a coefficient-only proxy.",
 "The U-back7=0 alternative forces S6=7 or8 with low carry1 and contradicts that exact guard.",
 "The surviving U-back7=1 arm forces U7=9 and D-back8=U-back8=1.",
 "D8<=10 plus both reflected constraints excludes the real D8=10 boundary; D8=U8=9 and both back9 bits are retained.",
 "Three growing output-form identities keep the exact A8/E8<=13 and D8<=10 bounds.",
 "The actual inverse equations force E8=8 then A8=5.",
 "The final inverse has both wraps F8=1 and F8=10, with neither removed.",
 "All eleven guarded fields and all five unconditional fields appear in the literal full imported audit.",
 "Q-five1155/14 and the primitive-helper927/18 authorities are reused, not re-reviewed.",
 "The bounded arithmetic checks are supplemental local verification; no old graph, census or model search was replayed.",
 "The earlier positive F7=1 frontier remains unchanged.",
 "The actual canonical palindrome consumer remains a separate Root-owned composition.",
 "Independent review and native compilation/replay/audit remain pending."];
 return{schema:"p196-seven-thirteen-author-review-v1",verdict:"AUTHOR_DATA_PASS",checks:checks.length,findings_count:findings.length,
 source:input.files.source.pin,audit:input.files.audit.pin,full_arguments:5,checks_detail:checks,findings,
 frame_records:records,guard_states:guardStates,U7_states:U7,D8_states:D8,tail_inverse_states:inverses,
 complete_type:ep.complete_type,reused_authorities:B.provenance,status:"SOURCE_ONLY_UNCOMPILED",native_stages:0};
}
