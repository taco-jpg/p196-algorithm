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
  check(r.name+"-prefix",body.includes("= ["+r.prefix.join(", ")+"])"),r.prefix);
  check(r.name+"-room",body.includes("(hL : "+r.hL+" ≤ L)"),r.hL);
  check(r.name+"-domain",!r.extraBinder||body.includes(r.extraBinder),r.extraBinder||null);
  check(r.name+"-full-result",!r.extraResult||body.includes(r.extraResult),r.extraResult||null);
  check(r.name+"-ledger",same(l.prefix,r.prefix)&&same(l.out,r.out)&&same(l.back,r.back),l);
  for(let i=0;i<r.prefix.length;i++){
   check(r.name+"-projection-"+i,body.includes("xs["+i+"]?.getD 0"),r.prefix[i]);
   check(r.name+"-low-"+(i+1),body.includes("change (q "+i+" + carry q "+i+") / 10"),"actual low recurrence");
  }
  for(let i=0;i<r.out.length;i++){
   check(r.name+"-coefficient-"+i,body.includes("have hy"+i+" : nextColumns q L "+i+" = "+r.out[i]),r.out[i]);
   if(!(r.grow&&i===0))check(r.name+"-actual-equation-"+i,body.includes("change nextColumns q L "+i+" + 10 * (carry q "+(i+1)+" + backCarry q L "+(r.grow?i-1:i)+") ="),"normalized actual index");
  }
  if(ri!==4)for(let eta=0;eta<=1;eta++)cases.push(actual(r.prefix,eta));
  else for(let x=0;x<=4;x++)for(let eta=0;eta<=1;eta++)cases.push(actual(r.prefix.concat(x),eta));
  check(r.name+"-clock",cases.every(a=>a.clock===r.grow),r.grow);
  check(r.name+"-fixed-output",cases.every(a=>same(a.out.slice(0,r.out.length),r.out)),r.out);
  check(r.name+"-reflected-carries",cases.every(a=>r.back.every((x,i)=>a.back[i]===x)),r.back);
  if(ri<=3)check(r.name+"-actual-low9",cases.every(a=>a.low[9]===0),"exposed actual low9=0");
  if(ri===3)check(r.name+"-two-nine-tail",cases.every(a=>a.out[6]===3+a.back[9]&&a.out[7]+9*a.back[9]===18&&a.out[8]+9*a.back[9]===18),"whole three correlated balances");
  if(ri===4)check(r.name+"-sixth-affine",cases.every(a=>a.out[6]===2*a.q[6]+a.back[7]),"R6=2U6+backU7");
  if(ri===5)check(r.name+"-fifth-affine",cases.every(a=>a.out[5]===14+a.back[6]),"Q5=14+backR6");
  records.push({name:r.name,count:cases.length,cases});
 }
 const tailStates=[];
 for(let x=0;x<=18;x++)for(let tf=0;tf<=1;tf++)for(let ta=0;ta<=1;ta++)for(let te=0;te<=1;te++){
  const bf=Math.floor((x+tf)/10),a=x+bf-10*Math.floor(x/10),ba=Math.floor((a+ta)/10),
   e=a+1+ba-10*Math.floor(a/10),be=Math.floor((e+te)/10),d=e+2+be-10*Math.floor(e/10);
  const r={x,tf,ta,te,bf,a,ba,e,be,d};
  check("three-growing-tail-"+x+"-"+tf+"-"+ta+"-"+te,a>=0&&a<=10&&e>=0&&e<=11&&d>=0&&d<=12&&(d!==9||(e===7&&a===6&&(x===6||x===15))),r);
  tailStates.push(r);
 }
 check("tail-states-complete",tailStates.length===152,"19 coefficients and three actual free next-back bits");
 check("both-six-fifteen-retained",same([...new Set(tailStates.filter(x=>x.d===9).map(x=>x.x))].sort((a,b)=>a-b),[6,15]),"no dropped wrap");
 const initialBits=[];
 for(let delta=0;delta<=1;delta++)for(let eta=0;eta<=1;eta++)for(let rb7=0;rb7<=1;rb7++){
  const u6=3+delta,r6=2*u6+eta,rb6=Math.floor((r6+rb7)/10);
  const z={delta,eta,rb7,u6,r6,rb6};
  check("initial-bit-"+delta+"-"+eta+"-"+rb7,rb6!==1||(delta===1&&eta===1&&r6===9),z);
  initialBits.push(z);
 }
 const finalGate=[];
 for(let d=0;d<=12;d++)for(let bd10=0;bd10<=1;bd10++){
  const u=2*d+bd10-10*(Math.floor(d/10)+1);
  if(u<9)continue;
  check("final-NG-gate-"+d+"-"+bd10,d===9&&u===9,{d,bd10,u});finalGate.push({d,bd10,u});
 }
 check("final-gate-nonempty",finalGate.length===1,finalGate);
 const d=P.decl(src,"theorem one_zero_prefix_future_split"),e=meta.endpoints[0];
 check("public-full5",same(d.names,["f","L","hf","hL","hp"])&&e.arguments===5,d.names);
 check("public-header-literal",d.header===B.header,d.header);
 check("public-type-complete",e.complete_type==="∀ "+d.domain+", "+d.result,e.complete_type);
 check("public-audit-literal",audit.includes("example : "+e.complete_type+" := @"+e.name),pin(e.complete_type));
 const fields=P.spine(P.prop(d.result));
 check("all-nine-result-fields",fields.length===9,fields.map(x=>x.raw));
 check("exact-final-alternatives",C(fields[8].raw)==="(iterPairsfL7).25=13∨f9=6∨f9=15",fields[8].raw);
 check("no-domain-tail-coefficient",d.names.join(",")==="f,L,hf,hL,hp"&&!d.domain.includes("f 9"),"only the first9 are given");
 check("literal-tail-helper",block(src,"private theorem three_growing_zero_tails")===B.tailLemma.trim(),pin(B.tailLemma));
 const body=d.body;
 for(const s of ["hDBit9 := back_bit d (L+3) 9 hD","hR6","hQ5","by_cases hRBackZero : backCarry r (L+3) 6=0",
 "hTwoBits : backCarry d (L+3) 9=1 ∧ backCarry u (L+3) 7=1","hU7 : u 7=9","hU8 : u 8=9",
 "hUBack8 : backCarry u (L+3) 8=1","hUBack9 : backCarry u (L+3) 9=1",
 "q_five_prefix_three_nongrowth","q_fourteen_prefix_three_nongrowth",
 "q (L+3) hQ (by omega) hQPrefix","q (L+3) hQ (by omega) hSixPrefix",
 "have hDUpper : d 9≤12 := hGate.1","have hDNine : d 9=9","Or.inr (hGate.2 hDNine)"])
  check("proof-"+s,body.includes(s),s);
 for(const [x,X,w,g]of [["f","F","L","_hFGrow"],["a","A","(L+1)","_hAGrow"],["e","E","(L+2)","_hEGrow"]]){
  check("actual-tail-low10-"+X,body.includes("change ("+x+" 9+carry "+x+" 9)/10="+x+" 9/10"),x);
  check("actual-tail-back9-"+X,body.includes("change backCarry "+x+" "+w+" 9=("+x+" 9+backCarry "+x+" "+w+" 10)/10"),x);
  check("actual-tail-grow9-"+X,body.includes("growing_balance "+x+" "+w+" 9")&&body.includes(g),x);
  check("actual-tail-next-bit-"+X,body.includes("back_bit "+x+" "+w+" 10"),x);
 }
 check("same-iterPairs-six",body.includes("simp only [iterPairs,hwF,hwA,hwE,hwD,hwU,hwR]"),"exact width chain");
 check("same-iterPairs-seven",body.includes("simp only [iterPairs,hwF,hwA,hwE,hwD,hwU,hwR,hwQ]"),"same successor");
 check("whole-result-constructor",body.includes("⟨rfl,hQ,hQPrefix,rfl,hS,hSNg,hTNg,hWNg,hAlternative⟩"),"all nine fields");
 for(const n of ["q_five_prefix_three_nongrowth","q_fourteen_prefix_three_nongrowth"]){
  const x=P.decl(B.dependencies.zero8.raw,"theorem "+n);
  check("public-supplier-"+n,x.names.length===5,x.header);
 }
 check("reused-zero8-review",B.provenance.zero8_independent==="4e9202d5cc2632c0d0100672ae0307939e4b9d20",B.provenance);
 const clean=P.trimComments(src);
 check("source-delimiters",P.topAt(clean,"\u0000")===-1,"whole source");
 check("audit-delimiters",P.topAt(P.trimComments(audit),"\u0000")===-1,"whole audit");
 check("no-unproved-shortcuts",!/(?:\bsorry\b|\badmit\b|\baxiom\s|native_decide|#eval|by_contra|simp_all)/.test(clean),"ordinary proof source");
 check("only-one-public-endpoint",(src.match(/^theorem /gm)||[]).length===1&&meta.full_endpoints===1,"full5");
 check("one-full-audit",(audit.match(/^example :/gm)||[]).length===1&&audit.includes("#print axioms "+e.name),"full imported type and axiom suffix");
 check("pins-bound",same(meta.source,input.files.source.pin)&&same(meta.audit,input.files.audit.pin),{source:meta.source,audit:meta.audit});
 check("no-native-claim",meta.native_stages===0&&meta.status==="SOURCE_ONLY_UNCOMPILED",meta.status);
 const findings=[
 "The full5 domain gives the exact first9 F prefix and width>=10, with no coefficient9 premise.",
 "All F/A/E/D rows and low9 carries are actual Foundation-derived quantities.",
 "The D seven/eight nine pair keeps its reflected bit correlated through both emissions.",
 "The R-back6=0 arm reuses the public Q14 supplier and returns S5=13.",
 "The R-back6=1 arm forces both D-back9 and U-back7 to1.",
 "Actual U7=U8=9 transports that reflected carry to U-back9=1.",
 "Three actual growing column9 balances give D9<=12 and D9=9 implies F9=6 or15.",
 "The actual D-to-U balance and U-back9=1 force D9=9 without a later tail assumption.",
 "Both F9 alternatives are preserved.",
 "Exact iterPairs6/7 identities and all three later nongrowth clocks remain in the result.",
 "The separate matched-base2 next-zero supplier is referenced as an intended caller, not silently imported or applied.",
 "The complete literal audit and exact public Q5/Q14 interfaces are retained.",
 "Finite arithmetic checks cover these local balances only; no old graph or model search is repeated.",
 "Independent source review and native verification remain pending."];
 return{schema:"p196-one-zero-exit-author-review-v1",verdict:"AUTHOR_DATA_PASS",checks:rows.length,findings_count:findings.length,
 source:input.files.source.pin,audit:input.files.audit.pin,full_arguments:5,rows,findings,frame_records:records,
 growing_tail_states:tailStates,initial_bit_states:initialBits,final_gate:finalGate,complete_type:e.complete_type,
 reused_authorities:B.provenance,status:"SOURCE_ONLY_UNCOMPILED",native_stages:0};
}
