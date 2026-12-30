function checkForwardSource(src,own,called,refs,proc,stdout,base,contract,H){
 const checks=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),peq=(a,b)=>["git_blob","bytes","sha256"].every(k=>a[k]===b[k]);
 const ck=(name,ok)=>{checks.push({name,passed:!!ok});if(!ok)throw Error(name);};
 const texts=[{...src,module:"P196.W20ScalarT240.ActualPrefixForward"},...refs],map=new Map(texts.map(s=>[s.pin.git_blob,s]));
 ck("unchanged source833866",src.pin.git_blob==="833866648ac7576893da7d2960736e2f97e4bd41"&&peq(H.pin(src.text),src.pin));
 ck("four declarations",eq(own.map(r=>r.name),["forwardPrefix","partial_edge_forward","caps_forward_prefix","caps_forward_mem"]));
 for(const s of texts)ck("whole source "+s.module,peq(H.pin(s.text),s.pin));
 for(const [i,r] of [...own,...called].entries()){
  const p=r.source??r.source_pin,s=map.get(p.git_blob),a=r.start_byte??r.start_utf8,z=r.end_byte??r.end_utf8;
  ck("source binding "+i,!!s&&peq(s.pin,p));
  ck("UTF8 interval "+i,eq(H.utf8(s.text).slice(a,z),H.utf8(r.full)));
  ck("declaration reconstruction "+i,r.type+r.separator+r.body===r.full);
  for(const k of ["full","type","body"])ck(k+" pin "+i,peq(H.pin(r[k]),r[k+"_pin"]));
 }
 const names=Array.from(src.text.matchAll(/^#print axioms ([^\s]+)$/mg),m=>"W20ScalarT240.ActualPrefixForward."+m[1]);
 ck("three exact endpoints",names.length===3&&eq(names,contract.subjects[0].axiom_commands));
 ck("one exact import",eq(Array.from(src.text.matchAll(/^import ([^\s]+)$/mg),m=>m[1]),contract.subjects[0].imports));
 ck("no proof escape",!/\b(sorry|admit|axiom|native_decide|unsafe|run_tac)\b/.test(src.text));
 ck("full diagnostic process",eq(proc,contract.prior_forward_diagnostic.execution));
 ck("diagnostic source",peq(proc.source,src.pin)&&proc.source_unchanged===true);
 ck("original exit0",proc.exit_code===0);
 ck("unauthenticated distribution explicit",proc.runtime_provenance==="qualified reported Lean4.19; full distribution not authenticated");
 ck("official acceptance and object adoption false",proc.official_native_acceptance===false&&proc.object_adoption===false);
 ck("full original stdout",stdout===contract.prior_forward_diagnostic.stdout&&peq(H.pin(stdout),proc.log));
 const parsed=stdout.trimEnd().split("\n").map(x=>{const m=x.match(/^'([^']+)' depends on axioms: \[([^\]]*)\]$/);if(!m)throw Error("Original stdout grammar");return{declaration:m[1],axioms:m[2].split(", ")};});
 ck("source-bound original printed names",eq(names,parsed.map(x=>x.declaration)));
 ck("exact original axioms",eq(parsed,contract.prior_forward_diagnostic.axioms));
 ck("historical raw pin",peq(proc.object,contract.prior_forward_diagnostic.historical_raw_object));
 ck("same qualified Forward history",eq(base.qualified_forward_original,contract.prior_forward_diagnostic.qualified_forward_original));
 ck("23 foundation rows",contract.foundation_selected.length===23);
 for(const [i,r] of base.foundation_bundle.selected.entries())ck("unchanged foundation "+r.module,eq(r,contract.foundation_selected[i]));
 ck("old Forward object not installed",contract.original_objects.length===0);
 const expected={...base.imports};delete expected["P196.W20ScalarT240.LatePrefixTransport"];
 ck("exact24 import lists",eq(expected,contract.imports));
 const seen=new Set(),walk=m=>{if(m==="Std"||seen.has(m))return;ck("closed import "+m,Array.isArray(contract.imports[m]));seen.add(m);contract.imports[m].forEach(walk);};walk("P196.W20ScalarT240.ActualPrefixForward");
 ck("24 reachable nodes",seen.size===24);
 ck("no downstream recompilation",contract.downstream_recompiles===0);
 ck("no automatic adoption",contract.canonical_acceptance===false&&contract.ledger_changed===false);
 return{schema:"p196-forward-gap-source-independent-comparison-v1",status:"SOURCE_API_QUALIFICATION_CLOSED_CONTROLS_PENDING",count:checks.length,checks,counts:{own:4,called:7,whole_sources:4,prints:3,subjects:1,originals:23,nodes:24},original_process:proc,original_stdout:stdout,source_execution:0,payload_reads:0,host_calls:0};
}