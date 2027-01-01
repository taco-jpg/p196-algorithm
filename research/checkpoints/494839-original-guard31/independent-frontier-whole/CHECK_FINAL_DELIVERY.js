function(I,H){
const checks=[],eq=(a,b)=>H.canonical(a)===H.canonical(b),ck=(id,a,b=true)=>checks.push({id,pass:eq(a,b)}),pin=p=>({git_blob:p.git_blob,bytes:p.bytes,sha256:p.sha256}),D=k=>JSON.parse(I[k].raw);
const api=D("api"),index=D("index"),map=D("map"),append=D("append"),handoff=D("handoff"),inter=D("interface"),m=D("manifest"),rows=[...map.files,...append.files],byPath=Object.fromEntries(rows.map(r=>[r.path,r]));
ck("API current interface",api.interface,pin(I.interface.pin));ck("index API",index.api,pin(I.api.pin));ck("index interface",index.interface,pin(I.interface.pin));ck("append base map",append.base_map,pin(I.map.pin));
for(const [k,p] of Object.entries(api.artifacts)){const expected=["controller","authority","workflow"].includes(k)?I[k].pin:inter.artifacts[k];ck("canonical artifact "+k,p,pin(expected));}
ck("fixed full source order",api.fixed_source_order,m.build_order.map((t,i)=>({index:i,module:t.module,source:t.source,driver:t.public_type_audit.source,types:t.public_type_count,audits:t.audits.length,author_api:t.author_api,peer:t.independent_peer})));
ck("API exact counts",api.counts,m.counts);ck("type table",api.complete_89_type_bindings,m.public_types);ck("source bundle",api.whole_source_driver_bundle,m.source_bundle);ck("dependency graph",api.complete_63_module_graph,m.current_dependency_bindings);ck("current owner",api.current_source_owner_qualification,m.current_owner_qualification);
for(const [k,p] of Object.entries(m.guard30_consumption_snapshot))ck("actual30 immutable "+k,api.actual30[k],p);ck("actual945 context",api.actual30.current_context,m.current_consumption_context);
ck("saved49 reused peer",api.saved49_component.peer,pin(I.saved49_peer.pin));ck("saved49 literal helper",api.saved49_component.helper,m.adopted_guard30_helper);ck("saved49 exact descriptor",api.saved49_component.descriptor,m.adopted_guard30_descriptor);
ck("whole output contract unchanged",api.output_contract,D("base_api").output_contract);
ck("finding preserved",api.audit_metadata_qualification.finding.git_blob,"745c830514bf931c8844840649cc13716dc75004");ck("metadata inverse current",api.audit_metadata_qualification.correction,pin(I.correction.pin));
ck("corrected Root whole freeze",api.root_freeze.whole_inverse,pin(I.freeze.pin));ck("only five permitted fields",api.root_freeze.permitted_fields,inter.root_freeze.permitted_fields);
for(const k of ["controller","authority","workflow"]){ck("index frozen "+k,index.canonical_frozen[k],pin(I[k].pin));ck("map frozen "+k,map.canonical_overrides[k],pin(I[k].pin));}
ck("source/order retained",handoff.source_driver_validator_unchanged,true);ck("all source scope counts",index.source_scope,{providers:49,sources:14,public_types:89,ordered_audits:66,source_bytes:213148,driver_bytes:78858});
const root="research/checkpoints/494839-original-guard31";
for(const [path,key] of [[root+"/CONTROLLER.py","controller"],[root+"/AUTHORITY.json","authority"],[root+"/MANIFEST.json","manifest"],[root+"/SELECTION.json","selection"],[".github/workflows/research-494839-original-guard31-once.yml","workflow"]])ck("canonical physical path "+path,pin(byPath[path]),pin(I[key].pin));
ck("unique physical paths",new Set(rows.map(r=>r.path)).size,rows.length);ck("all fixed scope paths",rows.every(r=>r.path.startsWith(root+"/")||r.path===".github/workflows/research-494839-original-guard31-once.yml"));ck("no activation publication",rows.every(r=>!r.path.endsWith("/ACTIVATE.json")));ck("no active Lean publication",rows.every(r=>!r.path.endsWith(".lean")));
for(const r of rows)ck("whole text readback "+r.path,pin(H.textPin(I.references[r.git_blob].raw)),pin(r));
return{schema:"FRONTIER_GUARD31_FINAL_AUTHOR_DELIVERY_JOINS_V1",comparisons:checks.length,findings:checks.filter(x=>!x.pass),checks,author_paths:rows.length};
}
