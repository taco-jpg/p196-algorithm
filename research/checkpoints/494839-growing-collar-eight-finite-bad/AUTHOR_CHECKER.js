function checkPacket(p,H) {
 const rows=[];const ck=(name,pass,details)=>{rows.push({name,pass:!!pass,...(pass||details===undefined?{}:{details})});};
 const same=(a,b)=>H.equal(a,b);
 const api=p.api,s=api.subject.source_text,driver=api.public_type_audit.source_text;
 ck("own source full identity",same(H.textPin(s),api.subject.source));
 ck("driver full identity",same(H.textPin(driver),api.public_type_audit.source));
 ck("exact one project import",same([...s.matchAll(/^import\s+(\S+)/gm)].map(m=>m[1]),["P196.OriginalArithmeticGuard.GrowingCollarFamily"]));
 ck("no forbidden proof or evaluation command",!/\b(?:sorry|admit|native_decide|axiom)\b|^#eval\b/m.test(s));
 ck("eight kernel reduction sites",(s.match(/^\s*decide \+kernel$/gm)||[]).length===8);
 ck("existing badChain_rejected used twice",(s.match(/exact badChain_rejected M hc hs/g)||[]).length===2);
 ck("generic closure not redefined",!/^theorem\s+(?:badChain_rejected|ready_step_accepted|forwardChain_accepted)\b/m.test(s));
 ck("no generic trajectory iterator introduced",!/^def\s+(?:steps|orbit|iterate|scan)\b/m.test(s));
 ck("own source uncompiled",api.status==="SOURCE_ONLY_UNCOMPILED");
 ck("peer not asserted",api.independent_peer.status==="PENDING_NOT_ASSERTED");
 ck("no source evaluation",api.source_execution===0&&api.original_transition_evaluation===0&&api.finite_search===0&&api.provider_replay===0);
 ck("exact root requested case table",same(api.case_table,p.expectedCases));
 ck("14 public named declarations",api.own_declarations.length===14);
 ck("one anonymous computable instance",api.anonymous_instances.length===1);
 ck("14 imported full types",api.public_type_audit.examples.length===14);
 ck("11 exact source audits",same([...s.matchAll(/^#print axioms (\S+)/gm)].map(m=>api.subject.module+"."+m[1]),api.ordered_audits));
 ck("driver audits same ordered names",same([...driver.matchAll(/^#print axioms (\S+)/gm)].map(m=>m[1]),api.ordered_audits));
 ck("noncomputable before named driver namespace",driver.indexOf("noncomputable section")<driver.indexOf("namespace "+api.subject.module+".TypeAudit"));
 ck("driver namespace closes exactly",driver.trimEnd().endsWith("end "+api.subject.module+".TypeAudit"));
 for(const d of [...api.own_declarations,...api.anonymous_instances]){
  const label=d.qualified_name??"anonymous certificate Decidable";
  ck("own exact interval "+label,s.slice(d.source_start_utf16,d.source_end_utf16)===d.full_declaration);
  ck("own declaration identity "+label,same(H.textPin(d.full_declaration),d.declaration_identity));
  ck("own full header prefix "+label,d.full_declaration.startsWith(d.full_header));
  ck("own source binding "+label,same(d.source,api.subject.source));
  if(d.header_identity)ck("own header identity "+label,same(H.textPin(d.full_header),d.header_identity));
 }
 ck("instance unfolds only existing finite predicates",api.anonymous_instances[0].full_declaration.endsWith("  unfold FirstBadCertificate\n  infer_instance"));
 for(const ex of api.public_type_audit.examples){
  const d=api.own_declarations.find(x=>x.qualified_name===ex.qualified_name);
  ck("type full source header "+ex.qualified_name,!!d&&ex.source_header===d.full_header);
  ck("driver literal example "+ex.qualified_name,driver.includes(ex.example));
  ck("driver exact target "+ex.qualified_name,ex.example.endsWith(" := @"+ex.qualified_name));
 }
 const map=Object.fromEntries(p.closure.modules.map(u=>[u.module,u]));
 ck("13 complete modules",p.closure.modules.length===13);
 ck("12 exact actual providers",api.current_provider_catalogue.length===12);
 const seen=new Set(),active=new Set(),edges=[],sdk=[];let graphOK=true;
 function visit(m){if(active.has(m)){graphOK=false;return;}if(seen.has(m))return;const u=map[m];if(!u){graphOK=false;return;}active.add(m);for(const x of [...u.source_text.matchAll(/^import\s+(\S+)/gm)].map(z=>z[1])){if(x==="Std"||x.startsWith("Init"))sdk.push([m,x]);else{edges.push([m,x]);visit(x);}}active.delete(m);seen.add(m);}
 visit(api.subject.module);
 ck("all source modules reachable without cycle or hole",graphOK&&seen.size===13);
 ck("15 exact project edges",edges.length===15&&same(edges,api.graph.project_edges));
 ck("one exact Std edge",sdk.length===1&&same(sdk,api.graph.sdk_edges));
 for(const u of p.closure.modules){
  ck("whole source hash "+u.module,same(H.textPin(u.source_text),u.source));
  ck("whole source imports "+u.module,same([...u.source_text.matchAll(/^import\s+(\S+)/gm)].map(m=>m[1]),u.imports));
  if(u.module!==api.subject.module){
   const pv=api.current_provider_catalogue.find(x=>x.module===u.module);
   const basis=p.providerBasis.find(x=>x.module===u.module);
   ck("actual provider source "+u.module,!!pv&&same(pv.source,u.source));
   ck("actual provider authority "+u.module,!!pv&&same(pv,basis));
   ck("actual object full pin "+u.module,!!pv?.object&&/^[0-9a-f]{40}$/.test(pv.object.git_blob)&&/^[0-9a-f]{64}$/.test(pv.object.sha256)&&pv.object.bytes>0);
   ck("provider is actual PASS "+u.module,!!pv&&/PASS/.test(pv.status)&&u.status==="ACTUAL_PASS_PROVIDER");
  }else ck("new source not promoted",u.status==="SOURCE_ONLY_UNCOMPILED"&&u.provider===null);
 }
 ck("no AllParity or other pending source in cone",!p.closure.modules.some(x=>/OddNearFullAllParity|EvenCollarFamily|CanonicalGrowingEntry/.test(x.module)));
 ck("18 exact direct contracts",api.direct_defining_contracts.length===18);
 for(const c of api.direct_defining_contracts){
  const u=map[c.module],label=c.qualified_name??c.full_header;
  ck("contract source pin "+label,!!u&&same(u.source,c.source));
  ck("contract whole defining interval "+label,!!u&&u.source_text.slice(c.source_start_utf16,c.source_end_utf16)===c.full_declaration);
  ck("contract header pin "+label,same(H.textPin(c.full_header),c.header_identity));
  ck("contract declaration pin "+label,same(H.textPin(c.full_declaration),c.declaration_identity));
 }
 const sourceEdges=[],residualEdges=[];
 for(const c of p.prefixes.cases){
  const key=[c.a,c.h,c.k].join("_"),T=c.first_bad,raw=c.saved_prefix,expanded=c.expanded_rows;
  const original=p.originalHistories.rows.find(r=>r.a===c.a&&r.h===c.h&&r.k===c.k);
  const diagnostic=p.diagnostic.rows.find(r=>r.a===c.a&&r.h===c.h&&r.k===c.k);
  ck("original recorded time "+key,original?.firstBad===T&&diagnostic?.first_bad===T);
  ck("exact original saved prefix "+key,!!original&&same(raw,original.history.slice(0,T+1)));
  ck("eight-only case metadata "+key,p.expectedCases.some(x=>x.a===c.a&&x.h===c.h&&x.k===c.k&&x.first_bad===T));
  ck("prefix count "+key,raw.length===T+1&&expanded.length===T+1);
  for(let j=0;j<raw.length;j++){
   const rr=raw[j],er=expanded[j],pairs=rr.pairs.flatMap(([v,n])=>Array(n).fill(v));
   ck("saved time "+key+"/"+j,rr.t===j&&er.t===j);
   ck("lossless saved RLE expansion "+key+"/"+j,same(pairs,er.pairs)&&rr.center===er.center);
   ck("saved flag copied "+key+"/"+j,er.recorded_bad===rr.bad&&rr.bad===(j===T));
   ck("saved width copied "+key+"/"+j,er.recorded_width===rr.width&&rr.width===2*pairs.length+(rr.center===null?0:1));
  }
  function word(r){return "⟨["+r.pairs.join(", ")+"], "+(r.center===null?"none":"some "+r.center)+"⟩";}
  const expectedBlock="  | "+c.a+", "+c.h+", "+c.k+" => [\n"+expanded.slice(1).map((r,j,arr)=>"      "+word(r)+(j===arr.length-1?"]":",")).join("\n");
  ck("all literal source tail rows "+key,s.includes(expectedBlock));
  const cert=api.own_declarations.find(d=>d.name==="certificate_"+key);
  ck("exact certificate source and time "+key,cert?.full_header==="theorem certificate_"+key+" :\n    FirstBadCertificate (sourceWord "+c.a+" "+c.h+" "+c.k+") "+T+"\n      (recordedTail "+c.a+" "+c.h+" "+c.k+")");
  ck("closed proof only kernel decide "+key,cert?.full_declaration.trimEnd().endsWith(":= by\n  decide +kernel"));
  ck("residual time metadata "+key,c.residual_time===T-2);
  sourceEdges.push(T);residualEdges.push(T-2);
 }
 ck("exactly eight saved prefixes",p.prefixes.cases.length===8);
 ck("105 original and 89 residual edges",sourceEdges.reduce((a,b)=>a+b,0)===105&&residualEdges.reduce((a,b)=>a+b,0)===89);
 ck("first-Bad predicate binds original checker and strict prefix",s.includes("checkBadChain w tail = true ∧\n  FiniteBad ((w :: tail).getD t w) ∧\n  (∀ i : Fin t, ¬ FiniteBad ((w :: tail).getD i.val w))"));
 ck("first-Bad predicate binds SAME double image",s.includes("checkBadChain (stepWord (stepWord w)) (tail.drop 2) = true"));
 ck("source rejection selects checked field",s.includes("(recordedTail a h k) (recorded_certificates hh).2.1"));
 ck("image rejection selects residual checked field",s.includes("(recorded_certificates hh).2.2.2.2.2"));
 ck("eight case eliminator consumes exact certificates",p.expectedCases.every(c=>s.includes("exact certificate_"+[c.a,c.h,c.k].join("_"))));
 ck("no accepted canonical predecessor hypothesis",!s.includes("canonicalPredecessor")&&!s.includes("CanonicalGrowingEntry"));
 ck("complete two-file addition inverse",p.inverse.files.length===2&&p.inverse.files.every(f=>f.before===null&&same(H.textPin(f.after.text),f.after.pin)));
 ck("source inverse whole exact",p.inverse.files[0].after.text===s&&same(p.inverse.files[0].after.pin,api.subject.source));
 ck("driver inverse whole exact",p.inverse.files[1].after.text===driver&&same(p.inverse.files[1].after.pin,api.public_type_audit.source));
 return {schema:"P196_GROWING_COLLAR_EIGHT_FINITE_BAD_AUTHOR_STATIC_CHECKS_V1",comparisons:rows.length,findings:rows.filter(x=>!x.pass),rows,source_evaluation:0,transition_evaluation:0};
}