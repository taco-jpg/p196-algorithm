"use strict";
function review(I){
 const H=new Function(I.utilities.hash.raw+";return {utf8,sha256,gitBlob};")();
 const P=new Function(I.utilities.parser.raw+";return {compact,decl,binders,trimComments};")();
 const pin=s=>({bytes:H.utf8(s).length,sha256:H.sha256(H.utf8(s)),git_blob:H.gitBlob(H.utf8(s))});
 const checks=[];const ok=(name,value,evidence)=>{if(!value)throw Error(name);checks.push({name,pass:true,...(evidence===undefined?{}:{evidence})});};
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const block=(s,m)=>{const p=s.indexOf(m);if(p<0)throw Error("missing block "+m);const z=s.slice(p+1).search(/\n(?:private theorem |theorem |def |#print axioms |end )/);return(z<0?s.slice(p):s.slice(p,p+1+z)).trim();};
 for(const [label,o]of Object.entries({source:I.target.source,audit:I.target.audit,metadata:I.target.metadata,oldSource:I.baseline.source,oldAudit:I.baseline.audit,oldReview:I.baseline.review,...I.dependencies,...I.utilities}))ok("complete-pin:"+label,same(pin(o.raw),o.pin),o.pin);
 const s=I.target.source.raw,a=I.target.audit.raw,old=I.baseline.source.raw,meta=JSON.parse(I.target.metadata.raw),r=JSON.parse(I.baseline.review.raw);
 ok("reused-independent320-status",r.status==="PASS_SOURCE_ONLY_UNCOMPILED",r.counts);
 ok("reused-independent320-checks",r.counts.checks===320||r.counts.passed===320||r.checks.length===320);
 const start=s.indexOf(I.construction.addition_marker),end=s.indexOf(I.construction.print_marker);
 ok("single-additive-marker",start>=0&&s.indexOf(I.construction.addition_marker,start+1)<0&&end>start);
 const add=s.slice(start,end);
 ok("whole-source-inverse",s.slice(0,start)+s.slice(end).replace(I.construction.new_print,"")===old);
 ok("whole-old-audit-prefix",a.startsWith(I.baseline.audit.raw));
 ok("all-old-public-types-body-preserved",["nongrowing_zero_low_one_back_output_bound","older_small_matched_eighth_restrictions"].every(n=>P.trimComments(block(s,"theorem "+n)).trim()===P.trimComments(block(old,"theorem "+n)).trim()));
 ok("old-matched-helper-literal",block(s,"private theorem growing_matched_next_from_previous_base")===block(old,"private theorem growing_matched_next_from_previous_base"));
 ok("unchanged-options",same([...s.matchAll(/^set_option .+$/gm)].map(x=>x[0]),[...old.matchAll(/^set_option .+$/gm)].map(x=>x[0])));
 ok("unchanged-imports",same([...s.matchAll(/^import .+$/gm)].map(x=>x[0]),[...old.matchAll(/^import .+$/gm)].map(x=>x[0])));
 ok("no-prohibited-proof-shortcuts",!/\b(sorry|admit|axiom|unsafe|native_decide|implemented_by)\b/.test(P.trimComments(add)));
 ok("no-bare-by-contra",!/\bby_contra\b/.test(add));
 const publics=[...s.matchAll(/^theorem (\w+)/gm)].map(x=>x[1]);
 ok("complete-three-public-inventory",same(publics,meta.endpoints.map(x=>x.name)));
 ok("exact-arities10-25-36",same(meta.endpoints.map(x=>x.arity),[10,25,36]));
 for(const ep of meta.endpoints){
  const d=P.decl(block(s,"theorem "+ep.name),"theorem "+ep.name);
  ok("argument-order:"+ep.name,same(d.names,ep.arguments));
  ok("literal-result:"+ep.name,d.result===ep.return_type);
  ok("metadata-header:"+ep.name,P.compact(d.header)===P.compact(ep.header));
  const callee=meta.module+"."+ep.name,ix=a.indexOf("  exact "+callee+" "),beg=a.lastIndexOf("\nexample",ix);
  const ex=P.decl(a.slice(beg+1,ix+2+callee.length+ep.arguments.join(" ").length+20),"example");
  ok("audit-domain:"+ep.name,P.compact(ex.domain)===P.compact(d.domain));
  ok("audit-result:"+ep.name,P.compact(ex.result)===P.compact(d.result));
  ok("audit-full-application:"+ep.name,a.includes("  exact "+callee+" "+ep.arguments.join(" ")+"\n"));
  ok("audit-axiom-print:"+ep.name,a.includes("#print axioms "+callee));
 }
 const private25=P.decl(block(add,"private theorem older_large_matched_eighth_restrictions"),"private theorem older_large_matched_eighth_restrictions");
 const private12=P.decl(block(add,"private theorem nongrowing_zero_low_to_zero_back_input_bound"),"private theorem nongrowing_zero_low_to_zero_back_input_bound");
 const public36=P.decl(block(add,"theorem older_large_matched_nine_frame_impossible"),"theorem older_large_matched_nine_frame_impossible");
 ok("private25-arity",private25.names.length===25);
 ok("private25-exact-result",P.compact(private25.result)==="m8≠15∧(m8=6→m9=9)");
 ok("private12-arity",private12.names.length===12);
 ok("private12-target-admissibility",private12.groups.some(g=>g.names[0]==="hr"&&g.type==="Admissible Q r"));
 ok("private12-exact-result",P.compact(private12.result)==="qi≤14");
 ok("public36-exact-false",public36.result==="False");
 for(const term of [
 "(hroom : 9<P)","(hwidth : Q=P+1)","(hm : Admissible Q m)","(hk : Admissible (Q+1) k)","(hj : Admissible (Q+1) j)",
 "(hmk : nextColumns m Q 9=k 9)","(hkj : nextColumns k (Q+1) 9=j 9)",
 "(hM8 : m 8=6 ∨ m 8=15)","backCarry s Q 8=1","x 7=3+9*backCarry x P 7",
 "carry k 9=0 ∧ backCarry k (Q+1) 9=1 ∧","backCarry j (Q+1) 9=0"])
 ok("full36-premise:"+term,public36.domain.includes(term));
 for(const q of ["w","v","s"]){
  for(const i of [8,9]){
   ok("actual-low-step:"+q+i,private25.body.includes("carry "+q+" "+(i+1)+"=("+q+" "+i+"+carry "+q+" "+i+")/10 := rfl"));
   ok("normalized-back-step:"+q+i,private25.body.includes("change backCarry "+q+" Q "+i+"=("+q+" "+i+"+backCarry "+q+" Q "+(i+1)+")/10"));
   ok("actual-value-bound:"+q+i,private25.body.includes("h"+q.toUpperCase()+i+"Bound := h"+q+".2.2.1 "+i));
   ok("normalized-balance:"+q+i,private25.body.includes("10*(carry "+q+" "+(i+1)+"+backCarry "+q+" Q "+i+")"));
  }
  for(const i of [8,9,10])ok("back-bit:"+q+i,private25.body.includes("back_bit "+q+" Q "+i+" h"+q));
 }
 for(const base of [5,6]){
  ok("matched-base-call:"+base,private25.body.includes("x w P 7 3 "+base+" hx hxg (hxw 8 (by omega)) (by omega)"));
  ok("matched-base-result:"+base,private25.body.includes("x 8="+base+"+9*backCarry x P 8"));
 }
 ok("normalized-X9-output",private25.body.includes("change output x 9+10*carry x 10=x 9+carry x 9 at hXOut9"));
 ok("normalized-X9-growing-balance",private25.body.includes("x 9+x 8+carry x 9+backCarry x P 9 at hX9Eq"));
 ok("public36-private25-complete-call",P.compact(public36.body).includes("xwvsmPQhxhw hv hs".replace(/\s/g,""))&&public36.body.includes("hxw hwv hvs hsm hLow hBack hX7 hXLow8"));
 ok("public36-private12-complete-call",public36.body.includes("k j (Q+1) 9 hk hj hkng hkj (by omega)\n    hNinth.1 hNinth.2.1 hNinth.2.2"));
 for(const line of ["have hM9 : m 9=9 := hOlder.2 hM8Six","have hMLow9 : carry m 9=0 := by omega","have hMLow10 : carry m 10=0 := by omega","have hMBack8 : backCarry m Q 8=0 := by omega","have hKLower : 15≤k 9 := by omega"])
 ok("public36-proof-step:"+line,public36.body.includes(line));
 const bits=[0,1],vals=Array.from({length:19},(_,i)=>i);
 function row(q,lo,back,nextBack){
  if(Math.floor((q+nextBack)/10)!==back)return null;
  const nextLow=Math.floor((q+lo)/10),out=(q+lo)%10+(q+nextBack)%10;
  return {q,lo,back,nextLow,nextBack,out};
 }
 function chain(lows,backs){
  const rows=[];
  for(const w of vals)for(const bw of bits){const W=row(w,lows[0],backs[0],bw);if(!W)continue;
   for(const bv of bits){const V=row(W.out,lows[1],backs[1],bv);if(!V)continue;
    for(const bs of bits){const S=row(V.out,lows[2],backs[2],bs);if(!S)continue;
     rows.push({W,V,S,m:S.out});
    }
   }
  }return rows;
 }
 const eighth=chain([0,1,0],[0,1,1]),e6=eighth.filter(r=>r.m===6),e15=eighth.filter(r=>r.m===15);
 ok("eighth-M6-exists",e6.length>0);
 ok("eighth-M15-exists",e15.length>0);
 for(const [m,rs,expected]of [[6,e6,[[8,16,13],[0,1,1],[0,0,0]]],[15,e15,[[9,18,17],[0,1,1],[0,0,1]]]]){
  for(let z=0;z<rs.length;z++){
   const r=rs[z];
   ok("eighth-correlated-profile:"+m+":"+z,same([[r.W.q,r.V.q,r.S.q],[r.W.nextLow,r.V.nextLow,r.S.nextLow],[r.W.nextBack,r.V.nextBack,r.S.nextBack]],expected),r);
  }
 }
 const matched=[];
 for(const w of [8,9])for(const b7 of bits)for(const b8 of bits)for(const b9 of bits)for(const x8 of vals){
  const x7=3+9*b7;
  if(Math.floor((x7+b8)/10)!==b7||Math.floor((x8+b9)/10)!==b8)continue;
  if((x8+b7)%10+(x7+b8)%10!==w)continue;
  const low9=Math.floor((x8+b7)/10),base=w-3;
  const m={w,x7,x8,b7,b8,b9,low9};
  ok("matched-eighth-independent:"+matched.length,x8===base+9*b8&&low9===b8,m);
  matched.push(m);
  for(const x9 of vals)for(const b10 of bits){
   if(Math.floor((x9+b10)/10)!==b9)continue;
   const w9=(x9+low9)%10+(x8+b9)%10;
   ok("growing-output-lower:"+matched.length+":"+x9+":"+b10,w9>=base-1);
  }
 }
 const n6=chain([0,1,1],[0,0,0]).filter(r=>r.W.q>=4);
 const n15=chain([0,1,1],[0,0,1]).filter(r=>r.W.q>=5);
 ok("M15-no-ninth-continuation",n15.length===0);
 ok("M6-ninth-continuation-exists",n6.length>0);
 for(let i=0;i<n6.length;i++)ok("M6-exact-ninth:"+i,same([n6[i].W.q,n6[i].V.q,n6[i].S.q,n6[i].m],[4,9,9,9]),n6[i]);
 const inputBounds=[];
 for(const q of vals)for(const b of bits)for(const rb of bits){
  const R=row(q,0,1,b);if(!R||Math.floor((R.out+rb)/10)!==0)continue;
  ok("private-input-upper:"+inputBounds.length,q<=14,{q,b,rb,target:R.out});inputBounds.push({q,b,rb,target:R.out});
 }
 ok("private-input-bound-sharp",inputBounds.some(x=>x.q===14));
 const final=[];
 for(const low8 of bits)for(const b9 of bits){
  const low9=Math.floor((6+low8)/10),low10=Math.floor((9+low9)/10),b8=Math.floor((6+b9)/10),k9=(9+low9)%10+(6+b9)%10;
  const st={low8,b9,low9,low10,b8,k9};final.push(st);
  ok("final-growing-contradiction:"+final.length,low9===0&&low10===0&&b8===0&&k9>=15&&k9>14,st);
 }
 return {schema:"p196-independent-source-delta-review-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",scope:I.scope,counts:{checks:checks.length,findings:I.findings.length},target:{source:I.target.source.pin,audit:I.target.audit.pin,metadata:I.target.metadata.pin},baseline:{source:I.baseline.source.pin,audit:I.baseline.audit.pin,review:I.baseline.review.pin,reproduction_git_blob:I.baseline.reproduction_git_blob},dependencies:Object.fromEntries(Object.entries(I.dependencies).map(([k,v])=>[k,v.pin])),publics:meta.endpoints.map(({name,arity,arguments:args,return_type})=>({name,arity,arguments:args,return_type})),checks,arithmetic:{eighth_all_count:eighth.length,eighth_M6:e6,eighth_M15:e15,matched_eighth:matched,ninth_M6:n6,ninth_M15:n15,nongrowing_input_bound:inputBounds,final_growing:final},findings:I.findings,limitations:I.limitations,reviewer_history:I.reviewer_history,performed:{independent_delta_source_review:true,whole_previous_source_inverse:true,full_type_and_audit_review:true,actual_carry_scalar_checks:true,previous_review_replay:false,author_builder_replay:false,old_census_replay:false,native_execution:false,ref_mutation:false}};
}
