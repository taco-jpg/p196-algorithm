"use strict";
function review(input){
 const H = new Function(input.hash_helper.raw+";return {utf8,sha256,gitBlob};")();
 const pin=s=>({bytes:H.utf8(s).length,sha256:H.sha256(H.utf8(s)),git_blob:H.gitBlob(H.utf8(s))});
 const P = new Function(input.parser.raw+";return {compact,decl,prop,spine,trimComments};")();
 const checks=[];
 function ck(name,ok,evidence){checks.push({name,pass:!!ok,evidence});if(!ok)throw Error(name);}
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 for(const [name,file] of Object.entries(input.sources))ck("source.pin."+name,eq(pin(file.raw),file.pin),file.pin);
 ck("helper.pin",eq(pin(input.hash_helper.raw),input.hash_helper.pin),input.hash_helper.pin);
 ck("parser.pin",eq(pin(input.parser.raw),input.parser.pin),input.parser.pin);
 const F=input.sources.Foundation.raw,C=input.sources.Cascade.raw;
 for(const name of ["column_equation","carry_bounded","output_bounded","back_column_equation","backCarry_bounded","next_column_no_overflow","next_column_overflow_interior","admissible_next","outer_small_no_overflow","outer_large_overflow"]){
   const d=P.decl(F,"theorem "+name);
   ck("Foundation.public."+name,!F.slice(Math.max(0,d.start-8),d.start).endsWith("private "),{header:d.header||d.domain||null});
 }
 ck("Foundation.low.recurrence",P.compact(F).includes("|i+1=>(qi+carryqi)/10"),"carry q (i+1) = (q i + carry q i) / 10");
 ck("Foundation.reflected.definition",P.compact(F).includes("defbackCarry(q:Nat→Nat)(Li:Nat):Nat:=carryq(L-i)"),"backCarry q L i = carry q (L-i)");
 const back=P.decl(F,"theorem back_column_equation");
 ck("Foundation.back.balance",P.compact(back.result).includes("backOutputqLi+10*backCarryqLi=qi+backCarryqL(i+1)"),back.result);
 const ng=P.decl(F,"theorem next_column_no_overflow");
 ck("Foundation.NG.balance",P.compact(ng.result).includes("nextColumnsqLi+10*(carryq(i+1)+carryq(L-i))=2*qi+carryqi+carryq(L-1-i)"),ng.result);
 const grow=P.decl(F,"theorem next_column_overflow_interior");
 ck("Foundation.growth.shift",P.compact(grow.result).includes("nextColumnsqLi+10*(carryq(i+1)+carryq(L-i+1))=qi+q(i-1)+carryqi+carryq(L-i)"),grow.result);
 ck("domain.width",eq(input.domain.assumptions,["Admissible N u","9 <= N","[u 0,...,u 8] = [2,15,11,3,14,8,6,9,12]"]),input.domain);
 const cascade=P.decl(C,"theorem physical_q1127161715_forward_cascade");
 ck("cascade.public5",cascade.names.length===5,{names:cascade.names,result:cascade.result});
 ck("cascade.exact.prefix",P.compact(cascade.domain).includes("[q0,q1,q2,q3,q4,q5]=[11,2,7,16,17,15]"),cascade.domain);
 ck("cascade.no.selected.premise",!/\bselected\b|FullProfiledRun|Palindrome/.test(cascade.domain),cascade.domain);
 const frameStart=C.indexOf("def QForwardCascadeFrame"),frameEnd=C.indexOf("theorem physical_q1127161715_forward_cascade",frameStart);
 const frame=C.slice(frameStart,frameEnd);
 for(const clause of ["carry q L = 1","carry s N = 0","carry t N = 0","carry w N = 0"]){
   ck("cascade.clock."+clause,P.compact(frame).includes(P.compact(clause)),clause);
 }

 const source=input.sources.Source.raw,audit=input.sources.Audit.raw,donor=input.sources.Donor.raw,meta=JSON.parse(input.sources.Metadata.raw);
 const clean=P.trimComments(source);
 ck("source.single.Foundation.import",eq([...clean.matchAll(/^import (.+)$/gm)].map(m=>m[1]),["P196.Foundations.LychrelDigitSums"]),"Foundation-only");
 ck("source.namespace",clean.includes("namespace P196.Direct196Nongrowth.GroupThreeUNineFuture")&&clean.trim().endsWith("end P196.Direct196Nongrowth.GroupThreeUNineFuture"),"exact namespace");
 ck("source.opens",clean.includes("open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization"),"all lexical APIs opened");
 for(const option of ["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"])ck("source.option."+option,clean.includes(option),option);
 ck("source.no.holes.or.custom.axioms",!/\b(sorry|admit|axiom|unsafe|native_decide|run_tac)\b/.test(clean),"no forbidden source declarations or proof holes");
 ck("source.public.count",[...clean.matchAll(/^theorem /gm)].length===1,"one public endpoint");
 const d=P.decl(source,"theorem u_nine_prefix_forces_thirteen"),a=P.decl(audit,"example");
 const expectedDomain="(u : Nat → Nat) (L : Nat) (hu : Admissible L u) (hL : 9 ≤ L) (hp : [u 0,u 1,u 2,u 3,u 4,u 5,u 6,u 7,u 8] = [2,15,11,3,14,8,6,9,12])";
 const expectedResult="let r := nextColumns u L let q := nextColumns r L carry u L = 0 ∧ nextWidth u L = L ∧ Admissible L r ∧ carry r L = 0 ∧ nextWidth r L = L ∧ Admissible L q ∧ carry q L = 1 ∧ nextWidth q L = L + 1 ∧ [q 0,q 1,q 2,q 3,q 4,q 5,q 6] = [11,2,7,16,17,15,7] ∧ nextColumns q L 6 = 13";
 ck("source.full5.domain",P.compact(d.domain)===P.compact(expectedDomain)&&eq(d.names,["u","L","hu","hL","hp"]),d.domain);
 ck("source.full10.result",P.compact(d.result)===P.compact(expectedResult),d.result);
 ck("audit.full5.domain",P.compact(a.domain)===P.compact(d.domain),a.domain);
 ck("audit.full10.result",P.compact(a.result)===P.compact(d.result),a.result);
 ck("audit.import",audit.startsWith("import P196.Direct196Nongrowth.GroupThreeUNineFuture\n"),"target module");
 ck("audit.application",P.compact(a.body)==="byexactP196.Direct196Nongrowth.GroupThreeUNineFuture.u_nine_prefix_forces_thirteenuLhuhLhp",a.body);
 ck("audit.axioms",audit.includes("#print axioms P196.Direct196Nongrowth.GroupThreeUNineFuture.u_nine_prefix_forces_thirteen"),"full endpoint axiom command");
 ck("source.axioms",source.includes("#print axioms u_nine_prefix_forces_thirteen"),"source endpoint axiom command");
 ck("metadata.source.audit",eq(meta.source,input.sources.Source.pin)&&eq(meta.audit,input.sources.Audit.pin),{source:meta.source,audit:meta.audit});
 ck("metadata.module.scope",meta.module==="P196.Direct196Nongrowth.GroupThreeUNineFuture"&&meta.status==="SOURCE_ONLY_UNCOMPILED","source-only metadata");
 ck("metadata.endpoint",meta.endpoints.length===1&&meta.endpoints[0].arity===5&&eq(meta.endpoints[0].arguments,d.names)&&P.compact(meta.endpoints[0].header)===P.compact(d.header)&&P.compact(meta.endpoints[0].return_type)===P.compact(d.result),meta.endpoints);
 for(const [role,key] of [["Foundation","Foundation"],["literal primitive helper source","Donor"]]){
  const m=meta.dependencies.find(v=>v.role===role);ck("metadata.dependency."+key,!!m&&m.git_blob===input.sources[key].pin.git_blob&&m.bytes===input.sources[key].pin.bytes&&m.sha256===input.sources[key].pin.sha256,m);
 }
 function helper(s,name){const start=s.indexOf("private theorem "+name);if(start<0)throw Error("missing helper "+name);const rest=s.slice(start+1),end=rest.search(/\n(?:private theorem |theorem |def |#print axioms |end )/);return(end<0?s.slice(start):s.slice(start,start+1+end)).trim();}
 for(const name of ["back_bit","back_step","back_high","back_small","growing_balance","nongrowing_balance"]){
  const body=helper(source,name),prior=helper(donor,name);
  ck("literal.helper."+name,body===prior,{bytes:pin(body).bytes,git_blob:pin(body).git_blob});
 }
 ck("Foundation.folded.carry.public",F.includes("theorem folded_carry_transition (q : Nat → Nat)"),"FoldedDecimal.folded_carry_transition");
 const overflowAt=F.indexOf("theorem outer_large_overflow");
 const namespaceAt=F.lastIndexOf("namespace OverflowNormalizationNine",overflowAt);
 ck("Foundation.overflow.namespace",namespaceAt>=0&&!F.slice(namespaceAt,overflowAt).includes("end OverflowNormalizationNine"),"OverflowNormalizationNine.outer_large_overflow");
 const expectedLocals={
  u:{prefix:input.expected.u,low:input.expected.u_low,back:input.expected.u_back_prefix,prefixName:"hu",lowName:"hul",backName:"hub"},
  r:{prefix:input.expected.r_prefix,low:input.expected.r_low.slice(0,9),back:input.expected.r_back_prefix,prefixName:"hr",lowName:"hrl",backName:"hrb"},
  q:{prefix:input.expected.q.slice(0,7),low:input.expected.q_low.slice(0,8),back:null,prefixName:"hq",lowName:"hql",backName:"hqb"}
 };
 for(const [row,x] of Object.entries(expectedLocals)){
  x.prefix.forEach((v,i)=>ck("proof.literal."+x.prefixName+i,clean.includes("have "+x.prefixName+i+" : "+row+" "+i+" = "+v+" :="),{row,i,value:v}));
  x.low.forEach((v,i)=>ck("proof.low."+x.lowName+i,clean.includes("have "+x.lowName+i+" : carry "+row+" "+i+" = "+v+" :="),{row,i,value:v}));
  if(x.back)x.back.forEach((v,i)=>ck("proof.back."+x.backName+i,clean.includes("have "+x.backName+i+" : backCarry "+row+" L "+i+" = "+v+" :="),{row,i,value:v}));
 }
 for(const [tag,row,next,count,adm,clock] of [["UtoR","u","r",9,"hu","hung"],["RtoQ","r","q",7,"hr","hrng"]]){
  for(let i=0;i<count;i++){
   const exactCall="have he := nongrowing_balance "+row+" L "+i+" "+adm+" (by omega) "+clock;
   const exactChange="change "+next+" "+i+" + 10 * (carry "+row+" "+(i+1)+" + backCarry "+row+" L "+i+") = 2 * "+row+" "+i+" + carry "+row+" "+i+" + backCarry "+row+" L "+(i+1)+" at he";
   ck("proof.balance."+tag+i,P.compact(clean).includes(P.compact(exactCall))&&P.compact(clean).includes(P.compact(exactChange)),{call:exactCall,change:exactChange});
  }
 }
 ck("proof.free.backU9",clean.includes("have hr8 : r 8 = 4 + backCarry u L 9")&&clean.includes("have hub9 := back_bit u L 9 hu")&&!clean.includes("have hub9 : backCarry"),"g remains free, only bounded");
 ck("proof.R.boundary",P.compact(clean).includes("havehr8Small:r8≤8:=byomega")&&P.compact(clean).includes("back_smallrL8hr(byomega)hr8Small")&&P.compact(clean).includes("rw[hr7,hrb8]athe"),"R8 bound -> backR8=0 -> backR7=0");
 ck("proof.admissibility.first",clean.includes("NormalizationBridge.admissible_next u L hu")&&clean.includes("rw [hwu] at he"),"exact U->R same-width transport");
 ck("proof.admissibility.second",clean.includes("NormalizationBridge.admissible_next r L hr")&&clean.includes("rw [hwr] at he"),"exact R->Q same-width transport");
 ck("proof.Q.sixth.ports",clean.includes("have hqb6 : backCarry q L 6 = 0")&&clean.includes("have hqb5 : backCarry q L 5 = 1"),"small Q6 and large Q5");
 ck("proof.S.shift",P.compact(clean).includes("changenextColumnsqL6+10*(carryq7+backCarryqL5)=q6+q5+carryq6+backCarryqL6athe"),"exact growing shift from6 to5");
 ck("proof.S.rewrite",clean.includes("rw [hq6, hq5, hql7, hqb5, hql6, hqb6] at he"),"all six actual derived scalar inputs");
 ck("proof.final.constructor",P.compact(clean).includes("exact⟨hung,hwu,hr,hrng,hwr,hq,hqg,hwq,byrw[hq0,hq1,hq2,hq3,hq4,hq5,hq6],hs6⟩"),"all10 source result fields");
 ck("proof.no.extra.domain",!/\b(FullProfiledRun|Palindrome|selected|cut)\b/.test(d.domain),"only5 public inputs");

 function lows(a){const c=[0];for(let i=0;i<a.length;i++)c.push(Math.floor((a[i]+c[i])/10));return c;}
 function backs(a,end){const b=Array(a.length+1);b[a.length]=end;for(let i=a.length-1;i>=0;i--)b[i]=Math.floor((a[i]+b[i+1])/10);return b;}
 function output(a,c,i){return (a[i]+c[i])%10;}
 function backOutput(a,b,i){return (a[i]+b[i+1])%10;}
 function nextNG(a,c,b){return a.map((_,i)=>output(a,c,i)+backOutput(a,b,i));}
 const E=input.expected,U=E.u;
 ck("U.prefix.literal",eq(U,[2,15,11,3,14,8,6,9,12]),U);
 const records=[];
 for(const g of [0,1]){
  const cu=lows(U),bu=backs(U,g),R=nextNG(U,cu,bu);
  ck("U.low.g"+g,eq(cu,E.u_low),cu);
  ck("U.back.g"+g,eq(bu.slice(0,9),E.u_back_prefix),bu);
  ck("U.nongrowth.g"+g,bu[0]===0,bu[0]);
  ck("R.prefix.g"+g,eq(R.slice(0,8),E.r_prefix),R);
  ck("R.eighth.g"+g,R[8]===4+g&&R[8]<=5,{g,r8:R[8]});
  for(const rho of [0,1]){
   const cr=lows(R),br=backs(R,rho),Q=nextNG(R,cr,br).slice(0,8);
   ck("R.low."+g+rho,eq(cr,E.r_low),cr);
   ck("R.back."+g+rho,eq(br.slice(0,9),E.r_back_prefix),br);
   ck("R.nongrowth."+g+rho,br[0]===0,br[0]);
   ck("R.back8.and.back7."+g+rho,br[8]===0&&br[7]===0,{r8:R[8],b8:br[8],r7:R[7],b7:br[7]});
   ck("Q.prefix."+g+rho,eq(Q,E.q),Q);
   for(const sigma of [0,1]){
    const cq=lows(Q),bq=backs(Q,sigma);
    ck("Q.low."+g+rho+sigma,eq(cq,E.q_low),cq);
    ck("Q.growth."+g+rho+sigma,bq[0]===1,bq[0]);
    ck("Q.sixth.ports."+g+rho+sigma,cq[6]===1&&cq[7]===0&&bq[5]===1&&bq[6]===0,{low6:cq[6],low7:cq[7],back5:bq[5],back6:bq[6]});
    const s6=output(Q,cq,6)+backOutput(Q,bq,5);
    ck("S.sixth."+g+rho+sigma,s6===E.s6&&s6===13,{lowOutput:output(Q,cq,6),backOutput:backOutput(Q,bq,5),s6});
    ck("S.balance."+g+rho+sigma,s6+10*(cq[7]+bq[5])===Q[6]+Q[5]+cq[6]+bq[6],{left:s6+10*(cq[7]+bq[5]),right:Q[6]+Q[5]+cq[6]+bq[6]});
    records.push({g,rho,sigma,U:{prefix:U,low:cu,back:bu},R:{prefix:R,low:cr,back:br},Q:{prefix:Q,low:cq,back:bq},S6:s6});
   }
  }
 }
 ck("boundary.complete",records.length===8&&eq([...new Set(records.map(x=>x.g))],[0,1]),{localCompletions:records.length,globalRealizationClaim:false});
 const findings=[
  {id:"literal-helpers",text:"All six private helpers match the exact reviewed precenter donor. Their complete current bodies are included, with Foundation API visibility checked."},
  {id:"full-type",text:"The public theorem has exactly five inputs and all ten promised fields. The imported example preserves the complete literal domain and result, with the exact endpoint application."},
  {id:"source-arithmetic",text:"Every fixed U/R/Q coefficient, forward carry, reflected carry and same-index emission balance is checked against the independent recurrence."},
  {id:"scope-options",text:"Foundation-only import, namespace openings, strict source options, no holes/custom axioms and exact axiom commands are checked; native remains pending."},
  {id:"author-separation",text:"The author construction engine, parser and old profile search were not executed. An earlier mathematical-only checker was created but never executed before this expanded review."},
  {id:"clock",text:"U0=2 and R0=5 force nongrowth; Q0=11 forces growth, by the public outer-carry lemmas. Admissibility is transported by NormalizationBridge.admissible_next."},
  {id:"U-reflection",text:"The actual reflected carries through index8 are forced by the nine supplied coefficients. The reflected carry at9 remains a binary parameter g."},
  {id:"R-boundary",text:"R8=4+g<=5 forces backCarry R N 8=0. Since R7=9, backCarry R N 7=0 too. No value of u9 or R-back9 is needed."},
  {id:"Q-extension",text:"The forced Q prefix is [11,2,7,16,17,15,7,9], one coefficient stronger than the requested seven-prefix."},
  {id:"S-growth-alignment",text:"At growing index6, S6 combines output Q6 with backOutput Q5. It is 8+5=13; using backOutput Q6 instead would be the wrong alignment."},
  {id:"room",text:"9<=N suffices for every referenced column, including R8. The shifted growing equation additionally needs 0<6<N, which follows."},
  {id:"public-API",text:"Foundation already exposes both column equations, actual carry bounds, both outer-clock lemmas, admissibility transport and the growing interior balance. Cascade private helpers are not public imports."},
  {id:"later-clocks",text:"The existing reviewed five-argument Q-cascade consumes only the first six Q coefficients and supplies all three later nongrowth clocks unchanged."},
  {id:"scope",text:"This is a complete independent source/API/mathematics review with a finite carry audit, not compilation or theorem admission. The free boundary bits are an overapproximation, not an existence claim."},
  {id:"separate-supply",text:"Fcut>=10 implies this U-prefix only through the separate Support-owned supply leaf; no such implication is assumed proved by this audit."}
 ];
 return {schema:"p196.u-nine-future-independent-review.report.v1",status:"PASS_SOURCE_API_AND_MATHEMATICS",checks:checks.length,findings:findings.length,sourcePins:Object.fromEntries(Object.entries(input.sources).map(([k,v])=>[k,v.pin])),checkResults:checks,findingsDetail:findings,localBoundaryCompletions:records,qualifications:input.qualifications,native:false};
}
