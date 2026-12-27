"use strict";
function review(I){
 const H=new Function(I.hashHelper.raw+";return {utf8,sha256,gitBlob};")(),P=new Function(I.parser.raw+";return {compact,decl,trimComments};")();
 const pin=s=>({bytes:H.utf8(s).length,sha256:H.sha256(H.utf8(s)),git_blob:H.gitBlob(H.utf8(s))}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),checks=[];
 function ck(name,ok,evidence){checks.push({name,pass:!!ok,evidence});if(!ok)throw Error(name);}
 for(const [k,v] of Object.entries(I.bodies))ck("body.pin."+k,eq(pin(v.raw),v.pin),v.pin);
 ck("hash.pin",eq(pin(I.hashHelper.raw),I.hashHelper.pin),I.hashHelper.pin);ck("parser.pin",eq(pin(I.parser.raw),I.parser.pin),I.parser.pin);
 const S=I.bodies.Source.raw,A=I.bodies.Audit.raw,F=I.bodies.Foundation.raw,D=I.bodies.Donor.raw,C=I.bodies.Cascade.raw,meta=JSON.parse(I.bodies.Metadata.raw),ledger=JSON.parse(I.bodies.FrameLedger.raw),clean=P.trimComments(S);
 const module="P196.Direct196Nongrowth.GroupThreeBackOneAOneFuture",name="six_back_one_a_back_one_forces_ninth_three";
 ck("source.import",eq([...clean.matchAll(/^import (.+)$/gm)].map(x=>x[1]),["P196.Foundations.LychrelDigitSums"]),"Foundation only");
 ck("source.opens",clean.includes("open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization"),"all names opened");
 ck("source.namespace",clean.includes("namespace "+module)&&clean.trim().endsWith("end "+module),module);
 for(const x of ["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"])ck("option."+x,clean.includes(x),x);
 ck("source.no.holes",!/\b(sorry|admit|axiom|unsafe|native_decide|run_tac|by_contra)\b/.test(clean),"ordinary source, no holes/custom axioms");
 ck("source.public.count",[...clean.matchAll(/^theorem /gm)].length===1,"one public theorem");
 const d=P.decl(S,"theorem "+name),a=P.decl(A,"example");
 const domain="(f : Nat → Nat) (L : Nat) (hf : Admissible L f) (hRoom : 13 ≤ L) (hPrefix : [f 0,f 1,f 2,f 3,f 4,f 5,f 6,f 7,f 8,f 9,f 10,f 11,f 12] = [18,16,13,5,17,6,9,9,9,9,9,9,9]) (hFBack : backCarry f L 6 = 1) (hABack : backCarry (nextColumns f L) (L+1) 7 = 1)";
 const result="(iterPairs f L 6).1 = L+3 ∧ Admissible (L+3) (iterPairs f L 6).2 ∧ [(iterPairs f L 6).2 0,(iterPairs f L 6).2 1,(iterPairs f L 6).2 2,(iterPairs f L 6).2 3,(iterPairs f L 6).2 4,(iterPairs f L 6).2 5] = [11,2,7,16,17,15] ∧ (iterPairs f L 7).1 = L+4 ∧ (iterPairs f L 7).2 9 = 3";
 ck("public.full7.domain",P.compact(d.domain)===P.compact(domain)&&eq(d.names,["f","L","hf","hRoom","hPrefix","hFBack","hABack"]),d.domain);
 ck("public.full5.result",P.compact(d.result)===P.compact(result),d.result);
 ck("audit.full.domain",P.compact(a.domain)===P.compact(d.domain),a.domain);
 ck("audit.full.result",P.compact(a.result)===P.compact(d.result),a.result);
 ck("audit.application",P.compact(a.body)==="byexact"+module+"."+name+d.names.join(""),a.body);
 ck("audit.scope",A.startsWith("import "+module+"\n")&&A.includes("open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization"),"exact import/opens");
 ck("axiom.commands",S.includes("#print axioms "+name)&&A.includes("#print axioms "+module+"."+name),"complete endpoint");
 ck("metadata.pins",eq(meta.source,I.bodies.Source.pin)&&eq(meta.audit,I.bodies.Audit.pin),{source:meta.source,audit:meta.audit});
 ck("metadata.endpoint",meta.status==="SOURCE_ONLY_UNCOMPILED"&&meta.module===module&&meta.endpoints.length===1&&meta.endpoints[0].arity===7&&eq(meta.endpoints[0].arguments,d.names)&&P.compact(meta.endpoints[0].header)===P.compact(d.header),meta.endpoints);
 function block(raw,marker){const st=raw.indexOf(marker);if(st<0)throw Error(marker);const tail=raw.slice(st+1),end=tail.search(/\n(?:private theorem |theorem |def |#print axioms |end )/);return(end<0?raw.slice(st):raw.slice(st,st+1+end)).trim();}
 for(const helper of ["back_bit","back_step","back_high","back_small","growing_balance","nongrowing_balance"]){
  ck("helper.literal."+helper,block(S,"private theorem "+helper)===block(D,"private theorem "+helper),{helper,donor:I.bodies.Donor.pin});
 }
 for(const api of ["column_equation","carry_bounded","output_bounded","back_column_equation","folded_carry_transition","next_column_no_overflow","next_column_overflow_outer","next_column_overflow_interior","admissible_next"]){
  ck("Foundation.public."+api,F.includes("theorem "+api+" "),"existing public API");
 }
 ck("Foundation.iteration",F.includes("def iterPairs (q : Nat → Nat)")&&F.includes("namespace OverflowCarryNormalization"),"exact iteration namespace");
 const names=["F","A","E","D","U","R","Q"],derived=[];
 for(const row of names){
  const b=block(S,"private theorem frame_"+row),fd=P.decl(b,"private theorem frame_"+row);
  const hp=fd.domain.match(/\(hp : \[[\s\S]*?\] = \[([\d,\s]+)\]\)/),hb=fd.domain.match(/\(hb : backCarry v N (\d+) = ([01])\)/),room=fd.domain.match(/\(hRoom : (\d+) ≤ N\)/);
  if(!hp||!hb||!room)throw Error("frame header parse "+row);
  const values=hp[1].split(",").map(Number),seed=Number(hb[1]),bit=Number(hb[2]),minimum=Number(room[1]);
  const outputMatch=fd.result.match(/\[nextColumns[\s\S]*?= \[([\d,\s]+)\]/),grow=Number(fd.result.match(/^carry v N = ([01])/)[1]);
  if(!outputMatch)throw Error("output parse "+row);
  const declared=outputMatch[1].split(",").map(Number),low=[0],back=Array(seed+1);back[seed]=bit;
  for(let j=0;j<values.length;j++)low.push(Math.floor((values[j]+low[j])/10));
  for(let j=seed-1;j>=0;j--)back[j]=Math.floor((values[j]+back[j+1])/10);
  ck("frame.domain."+row,fd.names.length===6&&minimum===values.length&&minimum>Math.max(declared.length-1,seed-1),{room:minimum,seed,bit,input:values});
  for(let j=0;j<values.length;j++)ck("frame.input.extract."+row+j,b.includes("have hv"+j+" : v "+j+" = "+values[j]+" :=")&&b.includes("xs["+j+"]?.getD 0"),values[j]);
  for(let j=0;j<low.length;j++){
   ck("frame.low.value."+row+j,b.includes("have hl"+j+" : carry v "+j+" = "+low[j]+" :="),low[j]);
   if(j>0)ck("frame.low.proof."+row+j,b.includes("change (v "+(j-1)+" + carry v "+(j-1)+") / 10 = "+low[j])&&b.includes("rw [hv"+(j-1)+", hl"+(j-1)+"]"),"actual recurrence");
  }
  ck("frame.back.seed."+row,b.includes("have hb"+seed+" : backCarry v N "+seed+" = "+bit+" := hb"),{seed,bit});
  for(let j=seed-1;j>=0;j--){
   ck("frame.back.value."+row+j,b.includes("have hb"+j+" : backCarry v N "+j+" = "+back[j]+" :="),back[j]);
   ck("frame.back.proof."+row+j,b.includes("back_step v N "+j+" hv (by omega)")&&b.includes("rw [hv"+j+", hb"+(j+1)+"] at he"),"actual reflected recurrence");
  }
  ck("frame.clock."+row,grow===back[0]&&b.includes("have hg : carry v N = "+grow)&&b.includes("simpa only [backCarry, Nat.sub_zero] using hb0"),grow);
  const output=[];
  for(let j=0;j<declared.length;j++){
   const value=(values[j]+low[j])%10+(grow?(j===0?1:(values[j-1]+back[j])%10):(values[j]+back[j+1])%10);
   output.push(value);
   ck("frame.output.value."+row+j,declared[j]===value&&b.includes("have hn"+j+" : nextColumns v N "+j+" = "+value+" :="),value);
   if(grow&&j===0)ck("frame.output.outer."+row,b.includes("next_column_overflow_outer v N (by omega) hg")&&b.includes("rw [hv0, hl1] at he"),"actual appended carry1");
   else{
    const expected=grow?
     "change nextColumns v N "+j+" + 10 * (carry v "+(j+1)+" + backCarry v N "+(j-1)+") = v "+j+" + v "+(j-1)+" + carry v "+j+" + backCarry v N "+j+" at he":
     "change nextColumns v N "+j+" + 10 * (carry v "+(j+1)+" + backCarry v N "+j+") = 2 * v "+j+" + carry v "+j+" + backCarry v N "+(j+1)+" at he";
    ck("frame.output.balance."+row+j,P.compact(b).includes(P.compact(expected)),expected);
    const rw=grow?["hv"+j,"hv"+(j-1),"hl"+(j+1),"hb"+(j-1),"hl"+j,"hb"+j]:["hv"+j,"hl"+(j+1),"hb"+j,"hl"+j,"hb"+(j+1)];
    ck("frame.output.rewrites."+row+j,b.includes("rw ["+rw.join(", ")+"] at he"),rw);
   }
  }
  ck("frame.full.constructor."+row,b.includes("exact ⟨hg, by rw ["+output.map((_,j)=>"hn"+j).join(", ")+"]⟩"),"whole output word");
  const entry={n:row,a:values,seed,bit,out:output.length,low,back,grow,output};derived.push(entry);
  ck("frame.ledger."+row,eq(entry,ledger.records.find(r=>r.n===row)),entry);
 }
 for(let j=0;j<derived.length-1;j++)ck("chain.word."+names[j]+names[j+1],eq(derived[j].output,derived[j+1].a),derived[j].output);
 const p=d.body;
 for(const [row,start,next,adm,width] of [["F",6,"f","hf","L"],["A",7,"a","hAdmA","L + 1"]]){
  ck("caller.actual.seed."+row,p.includes("have h"+row+"Back"+start+" : backCarry "+next+" ("+width+") "+start+" = 1 := h"+row+"Back"),"only original actual reflected bit");
  for(let j=start;j<13;j++){
   const step="back_step "+next+" ("+width+") "+j+" "+adm+" (by omega)";
   const bound="back_bit "+next+" ("+width+") "+(j+1)+" "+adm;
   ck("caller.nine.transport."+row+j,p.includes(step)&&p.includes(bound)&&p.includes("rw [h"+row+"Nine"+j+", h"+row+"Back"+j+"] at he")&&p.includes("have h"+row+"Back"+(j+1)+" :"),{step,bound});
   for(const b of [0,1])ck("nine.transport.scalar."+row+j+"."+b,(Math.floor((9+b)/10)===1)===(b===1),{nextBit:b});
  }
 }
 for(const [row,index,value,width] of [["E",12,0,"L + 2"],["D",12,0,"L + 3"],["U",11,0,"L + 3"],["R",10,0,"L + 3"],["Q",9,3,"L + 3"]]){
  const lower=row.toLowerCase();
  ck("caller.small.seed."+row,p.includes("have h"+row+"SeedValue : "+lower+" "+index+" = "+value)&&p.includes("back_small "+lower+" ("+width+") "+index+" hAdm"+row+" (by omega) (by omega)"),{index,value});
  for(const b of [0,1])ck("small.seed.scalar."+row+"."+b,Math.floor((value+b)/10)===0,{coefficient:value,nextBit:b});
 }
 for(const row of names){
  const lower=row.toLowerCase();
  ck("caller.frame."+row,p.includes("frame_"+row+" "+lower+" "),"exact SAME row call");
  ck("caller.width."+row,p.includes("have hw"+row+" : nextWidth "+lower)&&p.includes("[nextWidth, h"+row+"Grow, Nat.one_ne_zero, if_true, if_false]"),"width follows actual final carry");
 }
 const nexts=["A","E","D","U","R","Q","S"];
 for(let j=0;j<names.length;j++)ck("caller.admissibility."+nexts[j],p.includes("have hAdm"+nexts[j]+" : Admissible")&&p.includes("NormalizationBridge.admissible_next "+names[j].toLowerCase()+" ")&&p.includes("rw [hw"+names[j]+"] at he"),"public same-row next admissibility");
 ck("caller.iterate6",p.includes("have hSameQ : iterPairs f L 6 = (L + 3, q)")&&p.includes("simp only [iterPairs, hwF, hwA, hwE, hwD, hwU, hwR]"),"same sixth state");
 ck("caller.iterate7",p.includes("have hSameS : iterPairs f L 7 = (L + 4, s)")&&p.includes("simp only [iterPairs, hwF, hwA, hwE, hwD, hwU, hwR, hwQ]"),"same seventh state");
 ck("caller.S9",p.includes("have hS9 : s 9 = 3")&&p.includes("st.2 9) hSameS).trans hS9"),"exact ninth coefficient");
 ck("caller.prefix.take",p.includes("exact congrArg (fun xs : List Nat => xs.take 6) hQPrefix"),"entire first6 projection");
 const cascade=P.decl(C,"theorem physical_q1127161715_forward_cascade");
 ck("cascade.interface",cascade.names.length===5&&P.compact(cascade.domain).includes("[q0,q1,q2,q3,q4,q5]=[11,2,7,16,17,15]"),"existing Q15 public endpoint");
 ck("scope.no.extra.tail",!/\b(tail|completion|Canonical|Palindrome|FullProfiledRun|selected)\b/.test(d.domain)&&ledger.free_tail_bits_assumed===0,"only seven declared inputs");
 const findings=[
 {id:"full-type",text:"The exact seven public inputs and five conclusion fields match the complete imported audit and metadata."},
 {id:"actual-bits",text:"Both reflected premises refer to the actual supplied F and its actual nextColumns A at widthL+1. The F-prefix forces the growth needed for that width."},
 {id:"nine-propagation",text:"F reflected6 and A reflected7 propagate to13 through their known9 intervals using the actual bounded recurrence. These are derived seeds, not extra tail assumptions."},
 {id:"small-boundaries",text:"Later reflected seeds E12,D12,U11,R10,Q9 are forced by actual small coefficients0,0,0,0,3. No chosen interior completion is used."},
 {id:"whole-frames",text:"Every local input, forward carry, reflected carry, branch clock, emission and complete output word was independently reconstructed from the source header and Foundation formulas."},
 {id:"ledger",text:"The reconstructed seven records exactly match the saved author ledger, without executing the author builder, engine, parser or scan."},
 {id:"same-widths",text:"All seven changing-width maps use the SAME rows; admissibility and nextWidth are derived from the retained final carries."},
 {id:"iterates",text:"The exact sixth and seventh iterPairs pairs are proved, preserving Q-prefix6 and S9=3 on those same rows."},
 {id:"room",text:"WidthL>=13 suffices for every stated input/output index and gives9<L+4. No fixed total width is assumed."},
 {id:"helper-authority",text:"Six private primitives are literal copies of reviewed source066e and call public Foundation identities. All names and the iterPairs namespace are visible."},
 {id:"cascade",text:"The resulting Q prefix is exactly the public Q15 cascade input. Its later nongrowth clocks remain an existing separate theorem, not a hidden new premise."},
 {id:"status",text:"Source-only independent review; no native execution, original acquisition, controller, ref or main mutation. No actual196 occurrence is asserted."}
 ];
 return {schema:"p196.back-one-a-one.independent-review.v1",status:"PASS_SOURCE_API_AND_MATHEMATICS",checks:checks.length,findings:findings.length,source:I.bodies.Source.pin,audit:I.bodies.Audit.pin,checkResults:checks,findingsDetail:findings,independentlyReconstructedFrames:derived,authorCodeExecuted:false,native:false};
}
