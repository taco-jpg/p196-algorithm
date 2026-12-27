function derive337(input,H){
const {old,core,i,root,cat}=input;const prior=JSON.parse(old["selected333_pairs.json"]), checks=[];
const ok=(name,b)=>{checks.push({name,pass:!!b});if(!b)throw Error(name);};
ok("Core prior667 literal",JSON.stringify(core.pairs.slice(0,667))===JSON.stringify(JSON.parse(old["core667.json"]).pairs));
ok("Root original641 prior667 input literal",i.core_text===old["core667.json"]);
ok("Executed catalog equals prior333",JSON.stringify(cat.providers.original640)===JSON.stringify(prior));
ok("Executed plan exact catalog pin",i.plan.provider_catalog.sha256===H.pin(input.catalogText).sha256);
ok("Root accepted four exact",root.accepted.every((r,k)=>["module","imports","source_sha256","object_sha256"].every(f=>JSON.stringify(r[f])===JSON.stringify(core.pairs[667+k][f]))));
const byCore=new Map(core.pairs.map((r,k)=>[r.module,{...r,ordinal:k+1}]));
const targetMap=new Map(i.plan.targets.slice(4).map(t=>[t.module,t]));const closure=new Set(), seenT=new Set();
function visit(m){if(targetMap.has(m)){if(seenT.has(m))return;seenT.add(m);for(const dep of targetMap.get(m).direct_imports)if(dep.startsWith("P196."))visit(dep);}else{const row=byCore.get(m);ok("Known dependency "+m,!!row);if(closure.has(m))return;closure.add(m);for(const dep of row.imports)if(dep.startsWith("P196."))visit(dep);}}
for(const t of targetMap.values())visit(t.module);
const expected=new Set([...prior.map(r=>r.module),...core.pairs.slice(667).map(r=>r.module)]);
ok("Exact337 closure",closure.size===337&&[...closure].every(m=>expected.has(m)));
ok("Accepted161 outside closure",!closure.has("P196.UniformCapLeftTailDynamics.ShiftedPrefixCarryLifts"));
const selected=[];const rootOld="p196_native641_original640_copy333/lean",rootNew="p196_native641_six_zero_leading_remaining/lean";
for(const prev of prior){const r=JSON.parse(JSON.stringify(prev));r.original_location=rootOld;r.provenance="ORIGINAL641_SELECTED333_INPUT";for(const kind of ["source","object"]){const e=r[kind];e.archive_suffix=rootOld+"/"+e.relative;e.original_absolute_path="/home/runner/work/_temp/"+e.archive_suffix;e.full_archive_member=null;e.crc32=null;e.archive_mode=null;}selected.push(r);}
for(const r0 of root.accepted){const r={ordinal:r0.ordinal,module:r0.module,imports:r0.imports,source_sha256:r0.source_sha256,object_sha256:r0.object_sha256,original_location:rootNew,provenance:"ORIGINAL641_ACCEPTED_SUCCESS_PREFIX"};for(const [kind,ext]of [["source",".lean"],["object",".olean"]]){const rel=r.module.replace(/\./g,"/")+ext;const suffix=rootNew+"/"+rel;r[kind]={relative:rel,original_absolute_path:"/home/runner/work/_temp/"+suffix,archive_suffix:suffix,full_archive_member:null,crc32:null,archive_mode:null,bytes:r0[kind+"_bytes"],sha256:r[kind+"_sha256"],mode:"0444",mode_semantics:"COPIED_DESTINATION_ONLY_NOT_AN_ARCHIVE_MODE_PIN"};}selected.push(r);}
selected.sort((a,b)=>a.ordinal-b.ordinal);const proofBytes=selected.reduce((s,r)=>s+r.source.bytes+r.object.bytes,0);
const scope={authority:671,publication:"c27e7bb1360b11ded1d9ca5ad0d8d30e17bcc660",targets:i.plan.targets.length-4,theorem_bodies:i.plan.targets.slice(4).reduce((s,t)=>s+t.theorem_body_count,0),audits:i.plan.targets.slice(4).reduce((s,t)=>s+t.expected_audits.length,0),accepted_pairs:selected.length,proof_bodies:2*selected.length,proof_bytes:proofBytes,runtime_bodies:1,runtime_bytes:560416578,total_bodies:2*selected.length+1,total_bytes:proofBytes+560416578,archive_bytes:1094801889,minimum_transport_free_bytes:1094801889+proofBytes+560416578+64*1024*1024};
return {checks,selected,scope,closure:selected.map(r=>({ordinal:r.ordinal,module:r.module,imports:r.imports,source_sha256:r.source_sha256,object_sha256:r.object_sha256}))};}
