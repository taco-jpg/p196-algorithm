"use strict";
function review(I){
 const B=I.buildInput,H=new Function(B.hash_helper.raw+";return {utf8,sha256,gitBlob};")();
 const P=new Function(B.parser.raw+";return {compact,decl,trimComments};")();
 const pin=s=>({bytes:H.utf8(s).length,sha256:H.sha256(H.utf8(s)),git_blob:H.gitBlob(H.utf8(s))});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),checks=[];
 function ck(name,ok,evidence){checks.push({name,pass:!!ok,evidence});if(!ok)throw Error(name);}
 ck("build.input.pin",eq(pin(JSON.stringify(B,null,2)+"\n"),I.buildInputPin),I.buildInputPin);
 ck("builder.pin",eq(pin(I.builder.raw),I.builder.pin),I.builder.pin);
 for(const [key,v] of Object.entries(B.dependencies))ck("dependency.pin."+key,eq(pin(v.raw),v.pin),v.pin);
 for(const [key,v] of Object.entries(I.outputs))ck("output.pin."+key,eq(pin(v.raw),v.pin),v.pin);
 ck("hash.helper.pin",eq(pin(B.hash_helper.raw),B.hash_helper.pin),B.hash_helper.pin);
 ck("parser.pin",eq(pin(B.parser.raw),B.parser.pin),B.parser.pin);
 const source=I.outputs.source.raw,audit=I.outputs.audit.raw,meta=JSON.parse(I.outputs.endpoints.raw),clean=P.trimComments(source);
 ck("source.import",eq([...clean.matchAll(/^import (.+)$/gm)].map(m=>m[1]),["P196.Foundations.LychrelDigitSums"]),"Foundation only");
 ck("source.namespace",clean.includes("namespace "+B.module)&&clean.trim().endsWith("end "+B.module),B.module);
 ck("source.scope",clean.includes("open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization"),"explicit opens include iterPairs namespace");
 ck("source.no.holes",!/\b(sorry|admit|axiom|unsafe|native_decide|run_tac|by_contra)\b/.test(clean),"ordinary constructive source with no custom axioms or unsupported tactic");
 for(const o of ["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"])ck("source.option."+o,clean.includes(o),o);
 ck("source.public.count",[...clean.matchAll(/^theorem /gm)].length===2,"two public endpoints");
 ck("source.axiom.commands",[...clean.matchAll(/^#print axioms /gm)].length===2,"two full endpoint commands");
 ck("audit.import",audit.startsWith("import "+B.module+"\n"),B.module);
 ck("metadata.identity",meta.module===B.module&&meta.status==="SOURCE_ONLY_UNCOMPILED"&&eq(meta.source,I.outputs.source.pin)&&eq(meta.audit,I.outputs.audit.pin),{module:meta.module,status:meta.status});
 const names=["q_fourteen_prefix_forces_fifth_thirteen","six_back_zero_forces_fifth_thirteen"],arities=[5,6];
 const domains=[
 "(q : Nat → Nat) (L : Nat) (hq : Admissible L q) (hL : 7 ≤ L) (hp : [q 0,q 1,q 2,q 3,q 4,q 5,q 6] = [11,2,7,16,17,14,16])",
 "(f : Nat → Nat) (L : Nat) (hf : Admissible L f) (hL : 13 ≤ L) (hp : [f 0,f 1,f 2,f 3,f 4,f 5,f 6,f 7,f 8,f 9,f 10,f 11,f 12] = [18,16,13,5,17,6,9,9,9,9,9,9,9]) (hBack6 : backCarry f L 6 = 0)"
 ];
 let apos=0;
 const declarations=[];
 for(let k=0;k<names.length;k++){
  const d=P.decl(source,"theorem "+names[k]),a=P.decl(audit,"example",apos);apos=a.start+7;declarations.push(d);
  ck("public.domain."+names[k],d.names.length===arities[k]&&P.compact(d.domain)===P.compact(domains[k]),{names:d.names,domain:d.domain});
  ck("audit.complete.domain."+names[k],P.compact(a.domain)===P.compact(d.domain),a.domain);
  ck("audit.complete.result."+names[k],P.compact(a.result)===P.compact(d.result),a.result);
  ck("audit.exact.call."+names[k],P.compact(a.body.split(/\nexample\b/)[0].trim())==="byexact"+B.module+"."+names[k]+d.names.join(""),a.body);
  const m=meta.endpoints[k];ck("metadata.full.type."+names[k],m.name===names[k]&&m.arity===arities[k]&&eq(m.arguments,d.names)&&P.compact(m.header)===P.compact(d.header)&&P.compact(m.return_type)===P.compact(d.result),{name:m.name,arity:m.arity});
 }
 ck("public.Q.fields",declarations[0].result.split("∧").length===16,"all16 fields");
 ck("public.F.fields",declarations[1].result.split("∧").length===20,"all20 fields");
 ck("public.no.actual.premises",declarations.every(d=>!/\b(Canonical|Palindrome|FullProfiledRun|selected|cut)\b/.test(d.domain)),"generic actual-carry only");
 function block(s,marker){const st=s.indexOf(marker);if(st<0)throw Error("missing block "+marker);const rest=s.slice(st+1),end=rest.search(/\n(?:private theorem |theorem |def |#print axioms |end )/);return(end<0?s.slice(st):s.slice(st,st+1+end)).trim();}
 for(const name of B.helperNames){
  const here=block(source,"private theorem "+name),prior=block(B.dependencies.PrimitiveDonor.raw,"private theorem "+name);
  ck("helper.literal."+name,here===prior,{name,pin:pin(here)});
 }
 const F=B.dependencies.Foundation.raw;
 for(const name of ["column_equation","carry_bounded","output_bounded","back_column_equation","folded_carry_transition","next_column_no_overflow","next_column_overflow_outer","next_column_overflow_interior","admissible_next"]){
  ck("Foundation.API."+name,F.includes("theorem "+name+" "),"existing public theorem");
 }
 ck("Foundation.iterPairs",F.includes("def iterPairs (q : Nat → Nat)")&&F.includes("namespace OverflowCarryNormalization"),"same iteration definition");
 const rowChecks=[];
 for(const R of B.rows){
  const c=[0];for(let i=0;i<R.used;i++)c.push(Math.floor((R.input[i]+c[i])/10));
  ck("row.low."+R.id,eq(c,R.low),{expected:R.low,reconstructed:c});
  ck("row.domain.room."+R.id,R.minWidth>=R.used&&R.input.length<=R.minWidth,{minWidth:R.minWidth,used:R.used,prefixLength:R.input.length});
  const frame=block(source,"private theorem frame_"+R.id),frameCompact=P.compact(frame),d=P.decl(frame,"private theorem frame_"+R.id);
  ck("frame.domain."+R.id,P.compact(d.domain).includes("hL:"+R.minWidth+"≤L")&&P.compact(d.domain).includes("hp:["+R.input.map((_,i)=>"q"+i).join(",")+"]=["+R.input.join(",")+"]"),d.domain);
  if(R.backZeroSix)ck("frame.F.extra.guard",P.compact(d.domain).includes("hBack6:backCarryqL6=0"),d.domain);
  else ck("frame.no.extra.guard."+R.id,d.names.length===5,d.names);
  for(let i=0;i<R.used;i++)ck("frame.extraction."+R.id+i,frame.includes("have hp"+i+" : q "+i+" = "+R.input[i]+" :=")&&frame.includes("xs["+i+"]?.getD 0"),{coefficient:R.input[i]});
  const maxLow=Math.max(R.out.length,R.edge?R.edge.index+1:0);
  for(let i=0;i<=maxLow&&maxLow;i++)ck("frame.low.literal."+R.id+i,frame.includes("have hl"+i+" : carry q "+i+" = "+c[i]+" :="),c[i]);
  for(let i=0;i<R.used;i++)ck("frame.back.literal."+R.id+i,frame.includes("have hb"+i+" : backCarry q L "+i+" = "+R.back[i]+" :="),R.back[i]);
  const compatible=[];
  for(const tail of [0,1]){
   const b=Array(R.used+1);b[R.used]=tail;for(let i=R.used-1;i>=0;i--)b[i]=Math.floor((R.input[i]+b[i+1])/10);
   if(R.backZeroSix&&b[6]!==0)continue;
   compatible.push(tail);
   ck("row.back."+R.id+"."+tail,eq(b.slice(0,R.used),R.back),b);
   ck("row.clock."+R.id+"."+tail,b[0]===R.clock,{back0:b[0],clock:R.clock});
   const out=[];
   for(let i=0;i<R.out.length;i++){
    const lo=(R.input[i]+c[i])%10;
    const hi=R.clock?(i===0?1:(R.input[i-1]+b[i])%10):(R.input[i]+b[i+1])%10;
    out.push(lo+hi);
    const left=lo+hi+10*(c[i+1]+(R.clock?(i===0?0:b[i-1]):b[i]));
    const right=R.clock?(i===0?R.input[0]+1:R.input[i]+R.input[i-1]+c[i]+b[i]):2*R.input[i]+c[i]+b[i+1];
    ck("row.balance."+R.id+"."+tail+"."+i,left===right,{left,right,output:lo+hi});
    ck("frame.emission."+R.id+"."+i,frame.includes("have hy"+i+" : nextColumns q L "+i+" = "+(lo+hi)+" :="),{coefficient:lo+hi});
   }
   ck("row.prefix."+R.id+"."+tail,eq(out,R.out),{actual:out,expected:R.out});
   if(R.edge){
    const i=R.edge.index,value=(R.input[i]+c[i])%10+(R.input[i]+b[i+1])%10;
    ck("row.free.edge."+R.id+"."+tail,value===R.edge.offset+tail&&value<=R.edge.bound,{tail,value});
   }
   rowChecks.push({row:R.id,tail,low:c,back:b,out,clock:R.clock});
  }
  ck("row.boundary.complete."+R.id,eq(compatible,R.backZeroSix?[0]:[0,1]),compatible);
  ck("frame.clock."+R.id,frame.includes("have hClock : carry q L = "+R.clock)&&frame.includes("simpa only [backCarry, Nat.sub_zero] using hb0"),R.clock);
  if(R.out.length)ck("frame.admissibility."+R.id,frame.includes("NormalizationBridge.admissible_next q L hq")&&frame.includes("rw [hWidth] at he"),"exact actual next width");
 }
 for(let i=0;i<B.rows.length-1;i++){
  const left=B.rows[i],right=B.rows[i+1];ck("row.chain."+left.id+right.id,eq(left.out,right.input),{out:left.out,nextInput:right.input});
  ck("row.width."+left.id+right.id,left.minWidth+left.clock>=right.minWidth,{from:left.minWidth,clock:left.clock,to:right.minWidth});
 }
 const bodyQ=declarations[0].body,bodyF=declarations[1].body;
 for(const row of ["Q","S","T","W"])ck("public.Q.call."+row,bodyQ.includes("frame_"+row+" "),"whole local successor chain");
 ck("public.Q.material.S6",bodyQ.includes("have hs6 : s 6 = 12")&&declarations[0].result.includes("s 6 = 12"),"S6 forces reflectedS6=1 in frame_S");
 ck("public.Q.final.constructor",P.compact(bodyQ).includes("exact⟨hqg,hwq,hs,hsng,hws,ht,htng,hwt,hw,hwng,hww,hSPrefix,hTPrefix,hWPrefix,hs5,hs6⟩"),"all16 fields");
 for(const row of ["F","A","E","D","U","R"])ck("public.F.call."+row,bodyF.includes("frame_"+row+" "),"whole earlier chain");
 ck("public.F.reuses.Q",bodyF.includes("q_fourteen_prefix_forces_fifth_thirteen q (L + 3) hQ (by omega) hQPrefix"),"exact5 public call");
 ck("public.F.iteration",bodyF.includes("have hSame : iterPairs f L 7 = (L + 4, s)")&&bodyF.includes("simp only [iterPairs, hwF, hwA, hwE, hwD, hwU, hwR, hwQ]"),"seven exact changing-width states");
 ck("public.F.final.constructor",P.compact(bodyF).includes("exact⟨hFGrow,hAGrow,hEGrow,hDNg,hUNg,hRNg,hQGrow,hSame,hS,hSNg,hTNg,hWNg,hS5,hS6,hQPrefix,hSPrefix,hTPrefix,hWPrefix,hR8,hR8Bound⟩"),"all20 fields");
 ck("lookup.bound",B.lookup.files.length===327&&B.lookup.hits.length===0,{scope:B.lookup.scope,container:B.lookup.container,needles:B.lookup.needles});
 const findings=[
 {id:"role",text:"This is the author's construction check. Independent source review and native compilation remain separate."},
 {id:"scope",text:"The main theorem requires exactly an arbitrary admissible F, width at least13, the literal13-prefix and actual reflected carryF6=0. It has no first-hit, selected-frame, actual196 or future-palindrome premise."},
 {id:"zero-propagation",text:"The known F6 zero reflected carry propagates outward through the supplied9 coefficients. No other reflected bit is silently fixed."},
 {id:"actual-foundation",text:"All ten local row frames use Foundation actual carry recurrences, symmetry and growth/nongrowth emissions; no numeric orbit sample or center-shape assumption proves the result."},
 {id:"helper-copies",text:"Seven complete private helper bodies are exact copies of the reviewed precenter source066e. Public Foundation APIs and iterPairs namespace are explicit."},
 {id:"width",text:"F/A/E grow, D/U/R do not, Q grows, and S/T/W do not: clock1110001000 with the exact stated ten clocks [1,1,1,0,0,0,1,0,0,0]."},
 {id:"Q14",text:"The new Q-prefix contains14 at5 and16 at6; it is not substituted into the old Q15 public cascade."},
 {id:"S6",text:"The explicit S6=12 supplies reflectedS6=1, which is necessary for T5=8. S-prefix6 alone would leave that bit undetermined."},
 {id:"Wclock",text:"The four outer9 coefficients do not establish growth. The fifth value4 forces reflected carry4=0, then all four9s propagate zero to the outer carry."},
 {id:"free-edge",text:"R8 remains3+backCarry U _9 and at most4, with both boundary bit values retained."},
 {id:"public-types",text:"Both full public domains/results and the literal imported examples are preserved without abbreviating the16/20 result fields."},
 {id:"same-iterate",text:"The main conclusion binds the exact seventh iterPairs state to the same S row, enabling later canonical transport without a new witness."},
 {id:"bounded-lookup",text:"The no-match lookup is limited to the held325-file container plus current cascade/precenter; it is not a global absence assertion."},
 {id:"status",text:"All outputs are source-only candidates. No native, original acquisition, controller, ref or main operation occurred."}
 ];
 return {schema:"p196.back-zero-future.author-report.v1",status:"AUTHOR_PASS_SOURCE_ONLY",checks:checks.length,findings:findings.length,source:I.outputs.source.pin,audit:I.outputs.audit.pin,checkResults:checks,findingsDetail:findings,rowBoundaryChecks:rowChecks,wholeBuildsIdentical:I.twoBuildsExact,native:false};
}
