function verifyLeftNativeStatic(){
 const G=eval(load("n2_GSource")),H=eval(load("n2_HSource")),B=load("n2_Blobs");
 const p=load("lnp_packet").value,I=load("lnp_inverse").value,A=load("lnp_api").value,P=load("lnp_plan").value,F=load("lnp_frozen_plan").value,R=load("lnp_required").value;
 const checks=[]; const eq=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b));
 const check=(id,pass,evidence={})=>checks.push({id,result:pass?"PASS":"FAIL",evidence});
 const raw=id=>{if(!B[id])throw Error("Missing ordinary input "+id);return B[id].text;};
 const json=id=>JSON.parse(raw(id)),pin=(id,s,expected)=>{const q=G.textPin(s);check(id,eq(q,{git_blob:expected.git_blob,sha256:expected.sha256,bytes:expected.bytes}),{actual:q,expected});};
 for(const item of load("lnp_manifest").value.all_unique_ordinary_payloads)pin("full-body:"+item.pin.git_blob,raw(item.pin.git_blob),item.pin);
 const inverseResults={};
 for(const [label,inv] of [["wrapper",I.wrapper],["workflow",I.workflow]]){
  let text=raw(inv.baseline.git_blob);pin(label+":baseline",text,inv.baseline);
  const stages=[];
  for(const [ix,g] of inv.groups.entries()){
   const key=label+":"+ix+":"+g.label;pin(key+":input",text,g.input);
   const starts=[];for(let j=0;(j=text.indexOf(g.before,j))>=0;j+=g.before.length)starts.push(j);
   check(key+":count",starts.length===g.occurrences&&g.regions.length===g.occurrences,{count:starts.length,expected:g.occurrences});
   const next=text.split(g.before).join(g.after);
   g.regions.forEach((r,k)=>check(key+":region:"+k,r.before_start_utf16===starts[k]&&r.before_end_utf16===starts[k]+g.before.length&&r.after_start_utf16===starts[k]+k*(g.after.length-g.before.length)&&r.after_end_utf16===r.after_start_utf16+g.after.length&&text.slice(r.before_start_utf16,r.before_end_utf16)===g.before&&next.slice(r.after_start_utf16,r.after_end_utf16)===g.after,{region:r}));
   pin(key+":output",next,g.output);stages.push({label:g.label,input:g.input,output:g.output,regions:g.regions});text=next;
  }
  check(label+":whole-forward",text===raw(inv.current.git_blob),{current:inv.current});
  for(const [ix,g] of [...inv.groups].reverse().entries()){const count=text.split(g.after).length-1;check(label+":reverse-count:"+ix,count===g.occurrences,{count,expected:g.occurrences});text=text.split(g.after).join(g.before);pin(label+":reverse-output:"+ix,text,g.input);}
  check(label+":whole-reverse",text===raw(inv.baseline.git_blob),{baseline:inv.baseline});
  inverseResults[label]=stages;
 }
 const oj=I.outer_json,old=json(oj.baseline.git_blob),cur=json(oj.current.git_blob);
 check("outer:old-serialization",JSON.stringify(old,null,2)+"\n"===raw(oj.baseline.git_blob));
 check("outer:current-serialization",JSON.stringify(cur,null,2)+"\n"===raw(oj.current.git_blob));
 let q=JSON.parse(JSON.stringify(old));
 for(const g of oj.roots){check("outer:before:"+g.key,eq(old[g.key],g.before));check("outer:after:"+g.key,eq(cur[g.key],g.after));q[g.key]=g.after;}
 check("outer:complete-forward",JSON.stringify(q,null,2)+"\n"===raw(oj.current.git_blob));
 for(const g of oj.roots)q[g.key]=g.before;
 check("outer:complete-reverse",JSON.stringify(q,null,2)+"\n"===raw(oj.baseline.git_blob));
 check("outer:exact-changed-roots",eq(Object.keys(old).filter(k=>!eq(old[k],cur[k])).sort(),oj.roots.map(x=>x.key).sort()));
 for(const k of Object.keys(old).filter(k=>!oj.roots.some(r=>r.key===k)))check("outer:unchanged-root:"+k,eq(old[k],cur[k]));
 for(const row of I.helper_whole_identity){const candidate=row.pin||row.current||row.source; if(!candidate)throw Error("Unrecognized helper record");pin("helper:"+candidate.git_blob,raw(candidate.git_blob),candidate);}
 const s=p.selected_controls,files={wrapper:s.wrapper,packer:s.packer,assembler:s.parts_assembler,restore:s.content_restore,diagnostic:s.diagnostic};
 const oldFiles={...files,wrapper:I.wrapper.baseline},derivedFunctions={};
 for(const [file,fp] of Object.entries(files)){
  const text=raw(fp.git_blob),oldText=raw(oldFiles[file].git_blob),currentDefs=[...text.matchAll(/^def ([A-Za-z_]\w*)\(/gm)],oldDefs=[...oldText.matchAll(/^def ([A-Za-z_]\w*)\(/gm)];
  const rows=A.function_api.complete_baseline_and_current_spans.filter(x=>x.file===file);
  check("functions:"+file+":complete-names",eq(currentDefs.map(x=>x[1]),rows.map(x=>x.name))&&eq(oldDefs.map(x=>x[1]),rows.map(x=>x.name)),{count:currentDefs.length});
  for(const [idx,row] of rows.entries()){
   for(const [kind,txt,defs] of [["baseline",oldText,oldDefs],["current",text,currentDefs]]){
    const span=row[kind],start=defs[idx].index,end=idx+1<defs.length?defs[idx+1].index:txt.length;
    check("function:"+file+":"+row.name+":"+kind+":complete-slice",span.start_utf16===start&&span.end_utf16===end&&txt.slice(start,end)===span.text,{start,end});
    pin("function:"+file+":"+row.name+":"+kind+":pin",span.text,span.pin);
   }
   const unchanged=row.baseline.text===row.current.text;
   check("function:"+file+":"+row.name+":disposition",unchanged===row.unchanged);
   if(!unchanged)check("function:"+file+":"+row.name+":only-schema",file==="wrapper"&&row.name==="common"&&row.baseline.text.replace(I.wrapper.groups[2].before,I.wrapper.groups[2].after)===row.current.text);
  }
  derivedFunctions[file]=currentDefs.map(x=>x[1]);
 }
 check("functions:65/64",A.function_api.complete_baseline_and_current_spans.length===65&&A.function_api.complete_baseline_and_current_spans.filter(x=>x.unchanged).length===64);
 const order=p.exact_scope.modules;
 for(const [label,v] of [["outer",P.proof.target_order],["frozen",F.target_order],["scope",A.scope.target_order],["rows",p.source_rows.map(x=>x.module)]])check("order:"+label,eq(v,order));
 check("source:exact-three-endpoint-counts",eq(p.source_rows.map(x=>x.endpoints.length),[5,3,3])&&P.proof.endpoint_count===11&&F.target_counts.printed_endpoints===11&&Object.keys(F.modules).length===3);
 const sourceFacts=[];
 for(const [idx,row] of p.source_rows.entries()){
  const text=raw(row.source.git_blob),mod=F.modules[row.module],imports=[...text.matchAll(/^import\s+([^\n]+)$/gm)].flatMap(x=>x[1].trim().split(/\s+/)),options=[...text.matchAll(/^set_option\s+[^\n]+$/gm)].map(x=>x[0]);
  pin("source:"+row.module,text,row.source);
  check("source:"+row.module+":imports",eq(imports,row.imports)&&eq(mod.imports,row.imports));
  check("source:"+row.module+":options",eq(options,row.options)&&eq(mod.options,row.options));
  check("source:"+row.module+":frozen-binding",mod.sha256===row.source.sha256&&mod.bytes===row.source.bytes&&mod.path===row.path);
  const prints=[...text.matchAll(/^#print axioms\s+(\S+)\s*$/gm)].map(x=>x[1]),ns=text.match(/^namespace\s+(\S+)\s*$/m)?.[1],resolved=prints.map(x=>x.includes(".")?x:ns+"."+x);
  check("source:"+row.module+":printed-endpoints",eq(resolved,row.endpoints)&&eq(mod.endpoints,row.endpoints));
  check("source:"+row.module+":raw-token-gate",!/\b(sorry|admit|axiom|native_decide|implemented_by)\b/.test(text));
  check("source:"+row.module+":public-API",eq(row,A.public_type_API[idx]));
  for(const x of row.public_types){const start=text.indexOf(x.source_header);check("source:"+x.endpoint+":header-unique",start>=0&&text.indexOf(x.source_header,start+1)<0&&text.slice(start+x.source_header.length).startsWith(" := by"));pin("source:"+x.endpoint+":type",x.source_header,x.statement_pin);check("source:"+x.endpoint+":statement",x.statement===x.source_header);}
  sourceFacts.push({module:row.module,source:row.source,imports,options,endpoints:resolved,public_types:row.public_types});
 }
 const map=json("7381d875a11e393d1f8d9784acedc30916167d6c"),base=json("15acb7d1388025ec7c8ab92f17d066e2d38bf37c"),names=Object.keys(R.records).sort();
 check("input:counts",Object.keys(map).length===623&&Object.keys(base).length===622&&names.length===100);
 for(const [name,record] of Object.entries(base))check("input:complete-original-record:"+name,eq(record,map[name]));
 const extra=Object.keys(map).filter(x=>!Object.hasOwn(base,x));
 check("input:sole-Crop-addition",eq(extra,["P196.NeutralNineCap.EightBulkLeftBoundaryCropClock"]));
 for(const name of names){check("required:"+name+":complete-record",eq(R.records[name],map[name])&&eq(map[name],base[name]));check("required:"+name+":target-excluded",!order.includes(name));}
 const depResults=[];
 for(const name of order){
  const accepted=new Set(),pending=new Set(),visiting=new Set();
  function walk(m){if(visiting.has(m))return;visiting.add(m);if(order.includes(m)){pending.add(m);F.modules[m].imports.filter(x=>x.startsWith("P196.")).forEach(walk);}else{if(!map[m])throw Error("Unresolved import "+m);accepted.add(m);map[m].imports.filter(x=>x.startsWith("P196.")).forEach(walk);}}
  F.modules[name].imports.filter(x=>x.startsWith("P196.")).forEach(walk);
  const an=[...accepted].sort(),pn=[...pending].sort(),expectedPending=order.slice(0,order.indexOf(name));
  check("dependency-walk:"+name+":accepted",eq(an,names)&&eq(an,R.per_target[name].names)&&R.per_target[name].count===100);
  check("dependency-walk:"+name+":pending",eq(pn,expectedPending.sort())&&eq(pn,[...A.scope.required_pending_predecessors[name]].sort())&&eq(pn,[...F.left_seam_heads_crop623_staging.exact_pending_ancestors[name]].sort()));
  check("dependency-walk:"+name+":Crop-not-required",!accepted.has(extra[0]));
  depResults.push({module:name,accepted:an,pending:pn});
 }
 check("limits:exact-baseline",eq(P.limits,old.limits)&&eq(P.limits,p.resources)&&eq(P.limits,A.resources));
 check("input:outer/frozen",eq(P.accepted_input,A.scope.actual_input_contract)&&P.proof.accepted_input_pairs===623&&F.native_input.pairs===623);
 check("proof:gate-current",P.proof.controller_sha256===A.proof_gate.gate.sha256&&P.proof.intake_sha256===A.proof_gate.validator.sha256&&P.proof.utility_sha256===A.proof_gate.utility.sha256);
 check("proof:frozen-plan-exact",P.proof.plan_sha256===load("lnp_frozen_plan").pin.sha256&&P.proof.plan_bytes===load("lnp_frozen_plan").pin.bytes);
 check("scope:no-acceptance",A.scope.new_gate_invoked===false&&A.scope.new_targets_verified===0&&A.scope.actual_native_result===null&&A.scope.native_context===null);
 const result={schema:"e8-left-seam-heads-native01-independent-static-checks-v1",subject:load("lnp_custody").value.subject,checks,count:checks.length,failures:checks.filter(x=>x.result!=="PASS"),derived:{inverseResults,functions:derivedFunctions,sources:sourceFacts,dependency_walks:depResults}};
 return result;
}
