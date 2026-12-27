"use strict";
function review(input){
 const B=input.build_input,H=new Function(B.hash_helper+";return {utf8,sha256,gitBlob};")(),P=new Function(B.parser+";return {decl,compact,topAt,trimComments,prop,spine};")();
 const pin=s=>({bytes:H.utf8(s).length,sha256:H.sha256(H.utf8(s)),git_blob:H.gitBlob(H.utf8(s))});
 const rows=[],same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),C=P.compact;
 function check(id,pass,evidence){rows.push({id,pass:!!pass,evidence});if(!pass)throw Error(id);}
 function block(raw,marker){const start=raw.indexOf(marker);if(start<0)throw Error(marker);const next=raw.slice(start+1).search(/\n(?:private theorem |theorem |def |#print axioms |end )/);return(next<0?raw.slice(start):raw.slice(start,start+1+next)).trim();}
 for(const[k,x]of Object.entries(B.dependencies))check("dependency-"+k,same(pin(x.raw),x.pin),x.pin);
 for(const[k,x]of Object.entries(input.files))check("artifact-"+k,same(pin(x.raw),x.pin),x.pin);
 check("builder-input-saved-first",input.custody.builder.whole_readback&&input.custody.input.whole_readback&&input.custody.builder.saved_before_execution&&input.custody.input.saved_before_execution,input.custody);
 check("two-builds-exact",input.two_builds_exact===true,"all five complete DATA outputs");
 const src=input.files.source.raw,audit=input.files.audit.raw,meta=JSON.parse(input.files.endpoints.raw),ledger=JSON.parse(input.files.ledger.raw);
 check("single-exact-import",same(src.split("\n").filter(x=>x.startsWith("import ")),["import P196.Direct196Nongrowth.GroupThreeEightPrefixBackZeroFuture"]),B.imports);
 check("complete-namespace-open",src.includes("open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization"),"iterPairs resolution");
 for(const n of B.helperNames)check("literal-helper-"+n,block(src,"private theorem "+n)===block(B.dependencies.prior_zero.raw,"private theorem "+n)&&block(src,"private theorem "+n)===B.helpers[n],pin(B.helpers[n]));
 for(const n of ["carry_bounded","folded_carry_transition","back_column_equation","output_bounded","next_column_overflow_interior","next_column_overflow_outer","next_column_no_overflow","admissible_next","iterPairs"])
  check("Foundation-api-"+n,new RegExp("(?:theorem|def) "+n+"(?:\\s|\\()").test(B.dependencies.Foundation.raw),B.dependencies.Foundation.pin.git_blob);
 for(const s of ["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"])
  check("options-"+s,src.includes("set_option "+s)&&audit.includes("set_option "+s),s);
 function actual(q,eta){
  const low=[0],back=Array(q.length+1).fill(0);back[q.length]=eta;
  for(let i=0;i<q.length;i++)low.push(Math.floor((q[i]+low[i])/10));
  for(let i=q.length-1;i>=0;i--)back[i]=Math.floor((q[i]+back[i+1])/10);
  const clock=back[0],out=q.map((x,i)=>(x+low[i])%10+(clock===0?(x+back[i+1])%10:i===0?1:(q[i-1]+back[i])%10));
  return{q,eta,low,back,clock,out};
 }
 const records=[];
 for(let ri=0;ri<B.rows.length;ri++){
  const r=B.rows[ri],body=block(src,"private theorem "+r.name),l=ledger.frames[ri],cases=[];
  check(r.name+"-literal-prefix",body.includes("= ["+r.prefix.join(", ")+"])"),r.prefix);
  check(r.name+"-minimum-room",body.includes("(hL : "+r.hL+" ≤ L)"),r.hL);
  check(r.name+"-extra-domain",body.includes(r.extraBinder),r.extraBinder);
  check(r.name+"-extra-result",!r.extraResult||body.includes(r.extraResult),r.extraResult||null);
  check(r.name+"-ledger",same(l.prefix,r.prefix)&&same(l.out,r.out)&&same(l.back,r.back),l);
  for(let i=0;i<r.prefix.length;i++){
   check(r.name+"-projection-"+i,body.includes("xs["+i+"]?.getD 0"),r.prefix[i]);
   check(r.name+"-actual-low-"+(i+1),body.includes("change (q "+i+" + carry q "+i+") / 10"),"literal recurrence");
  }
  for(let i=0;i<r.out.length;i++){
   check(r.name+"-output-"+i,body.includes("have hy"+i+" : nextColumns q L "+i+" = "+r.out[i]),r.out[i]);
   if(!(r.grow&&i===0))check(r.name+"-normalized-column-"+i,body.includes("change nextColumns q L "+i+" + 10 * (carry q "+(i+1)+" + backCarry q L "+(r.grow?i-1:i)+") ="),"normalized actual atoms");
  }
  if(ri===0)for(let x=0;x<=8;x++)if(x!==1)for(let b=0;b<=1;b++)cases.push(actual(r.prefix.concat(x),b));
  if(ri===1)for(let x=9;x<=17;x++)if(x!==10)for(let b=0;b<=1;b++)cases.push(actual(r.prefix.concat(x),b));
  if(ri===2)for(let x=5;x<=14;x++)if(x!==7)for(let b=0;b<=1;b++)cases.push(actual(r.prefix.concat(x),b));
  if(ri===3)for(let x=1;x<=10;x++)if(x!==9)for(let b=0;b<=1;b++)cases.push(actual(r.prefix.concat(x),b));
  if(ri===4)for(const x of [3,4])for(let y=0;y<=18;y++)if(x===3||y<=1)for(let b=0;b<=1;b++)cases.push(actual(r.prefix.concat(x,y),b));
  if(ri===5)for(let x=0;x<=8;x++)for(let b=0;b<=1;b++)cases.push(actual(r.prefix.concat(x),b));
  check(r.name+"-local-cases-present",cases.length>0,cases.length);
  check(r.name+"-clock",cases.every(a=>a.clock===r.grow),r.grow);
  check(r.name+"-fixed-outputs",cases.every(a=>same(a.out.slice(0,r.out.length),r.out)),r.out);
  check(r.name+"-actual-backs",cases.every(a=>r.back.every((v,i)=>a.back[i]===v)),r.back);
  check(r.name+"-tail-conclusion",cases.every(a=>ri===0?a.out[7]>=9&&a.out[7]<=17&&a.out[7]!==10:ri===1?a.out[7]>=5&&a.out[7]<=14&&a.out[7]!==7:ri===2?a.out[7]>=1&&a.out[7]<=10&&a.out[7]!==9:ri===3?a.out[6]===3||(a.out[6]===4&&a.out[7]<=1):ri===4?a.out[6]<=8:true),r.extraResult||"fixed Q prefix");
  if(ri===0)check("F7-translation",cases.every(a=>a.out[7]===a.q[7]+9),"A7=F7+9");
  if(ri===1)check("A7-balance",cases.every(a=>a.out[7]+4===a.q[7]+a.back[7]),"E7+4=A7+backA7");
  if(ri===2)check("E7-balance",cases.every(a=>a.out[7]+10*a.low[8]===a.q[7]+2+a.back[7]),"D7+10*lowE8=E7+2+backE7");
  if(ri===3)check("D7-ten-boundary",cases.filter(a=>a.q[7]===10).every(a=>a.out[6]===4&&a.out[7]===a.back[8]),"U7=backD8");
  if(ri===4)check("U6-four-boundary",cases.filter(a=>a.q[6]===4).every(a=>a.back[7]===0&&a.out[6]===8),"R6=8");
  records.push({name:r.name,count:cases.length,cases});
 }
 const names=["seven_prefix_small_exit_future","seven_prefix_back_zero_future_split"],arities=[7,6],decls=[];
 for(let i=0;i<2;i++){
  const d=P.decl(src,"theorem "+names[i]),e=meta.endpoints[i];decls.push(d);
  check(names[i]+"-arity",d.names.length===arities[i]&&e.arguments===arities[i],d.names);
  check(names[i]+"-complete-header",d.header===B.fragments[i?"splitHeader":"mainHeader"],d.header);
  check(names[i]+"-metadata-fulltype",e.complete_type==="∀ "+d.domain+", "+d.result,e.complete_type);
  check(names[i]+"-audit-fulltype",audit.includes("example : "+e.complete_type+" := @"+e.fully_qualified_name),pin(e.complete_type));
  check(names[i]+"-axiom-prints",src.includes("#print axioms "+names[i])&&audit.includes("#print axioms "+e.fully_qualified_name),e.fully_qualified_name);
 }
 const fields=P.spine(P.prop(decls[0].result)),split=P.prop(decls[1].result);
 check("main-nine-fields",fields.length===9,fields.map(x=>x.raw));
 check("split-one-preserved",split.kind==="or"&&C(split.left.raw)==="f7=1",split.left.raw);
 check("split-whole-future-preserved",C(split.right.raw)===C(decls[0].result),pin(split.right.raw));
 const q14=P.decl(B.dependencies.zero8.raw,"theorem q_fourteen_prefix_three_nongrowth"),qf=P.spine(P.prop(q14.result.slice(q14.result.indexOf("carry q L=1"))));
 check("public-supplier-five-arguments",q14.names.length===5,q14.names);
 check("public-supplier-seventeen-fields",qf.length===17,qf.map(x=>x.raw));
 check("supplier-clock-projections",C(qf[3].raw)==="carrysN=0"&&C(qf[6].raw)==="carrytN=0"&&C(qf[9].raw)==="carrywN=0"&&C(qf[16].raw)==="s5=13","indices3/6/9/16");
 const mb=decls[0].body,sb=decls[1].body;
 for(const s of ["q (L+3) hQ (by omega) hQPrefix","simp only [iterPairs,hwF,hwA,hwE,hwD,hwU,hwR]","simp only [iterPairs,hwF,hwA,hwE,hwD,hwU,hwR,hwQ]","⟨rfl,hQ,hQPrefix,rfl,hS,hSNg,hTNg,hWNg,hS5⟩"])
  check("main-proof-"+s,mb.includes(s),s);
 for(const s of ["hBack7","have hUpper : f 7≤9","by_cases hOne : f 7=1","by_cases hNine : f 7=9","xs ++ [f 7]","f L hf hL hEight hBack6","f L hf hL hp (by omega) hOne"])
  check("split-proof-"+s,sb.includes(s),s);
 const backs=[];for(let x=0;x<=18;x++)for(let b=0;b<=1;b++)if(Math.floor((x+b)/10)===0)backs.push({x,b});
 check("actual-back-implies-upper-nine",backs.every(a=>a.x<=9),backs);
 check("three-cases-exhaustive",backs.every(a=>a.x===1||a.x===9||(a.x<=8&&a.x!==1)),"one / nine / small-nonone");
 const clean=P.trimComments(src);
 check("whole-source-delimiters",P.topAt(clean,"\u0000")===-1,"balanced");
 check("whole-audit-delimiters",P.topAt(P.trimComments(audit),"\u0000")===-1,"balanced");
 check("no-unproved-shortcuts",!/(?:\bsorry\b|\badmit\b|\baxiom\s|native_decide|#eval|by_contra|simp_all)/.test(clean),"ordinary proof source");
 check("only-two-public-endpoints",(src.match(/^theorem /gm)||[]).length===2&&meta.full_endpoints===2,"full7/full6");
 check("whole-two-audit-endpoints",(audit.match(/^example :/gm)||[]).length===2,"both complete examples");
 check("source-audit-pins",same(meta.source,input.files.source.pin)&&same(meta.audit,input.files.audit.pin),{source:meta.source,audit:meta.audit});
 check("source-only-status",meta.native_stages===0&&meta.status==="SOURCE_ONLY_UNCOMPILED"&&ledger.global_realization_claim===false,"no native/occurrence claim");
 const findings=[
 "Full7 keeps only the exact first7, F7<=8 and F7!=1.",
 "Reflected F carries7 and6 are derived internally.",
 "Actual A/E/D balances retain the variable seventh coefficient.",
 "The real D7=10 boundary yields U6=4 and U7<=1.",
 "U6=3 keeps the following coefficient free and uses only its actual carry bound.",
 "Both cases force R6<=8, Q5=14 and S5=13.",
 "The public Q14 supplier provides all three later nongrowth clocks.",
 "All output rows are the literal iterPairs6/7 words with exact widths.",
 "Full6 retains F7=1 and reuses zero8 for F7=9.",
 "Seven private primitive helpers are literal reviewed-prior-zero copies.",
 "Local arithmetic tuples do not assert symmetric realization or actual196 occurrence.",
 "No old graph, census, author report or native run is replayed.",
 "Both imported audits are complete literal types.",
 "Independent review and native verification remain pending."];
 return{schema:"p196-seven-small-exit-author-review-v1",verdict:"AUTHOR_DATA_PASS",checks:rows.length,findings_count:findings.length,
 source:input.files.source.pin,audit:input.files.audit.pin,full_arities:arities,rows,findings,frame_records:records,
 public_types:meta.endpoints.map(e=>({name:e.name,type:e.complete_type})),reused_authorities:B.provenance,status:"SOURCE_ONLY_UNCOMPILED",native_stages:0};
}
