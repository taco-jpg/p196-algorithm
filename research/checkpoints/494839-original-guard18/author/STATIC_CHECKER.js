function checkGuard18(B,H){
const checks=[],q=(name,pass)=>checks.push({name,pass:!!pass}),Jcache={},J=k=>Jcache[k]||(Jcache[k]=JSON.parse(B[k].raw)),pinEq=(x,p)=>["git_blob","bytes","sha256"].every(k=>x[k]===p[k]),C=x=>JSON.parse(JSON.stringify(x)),serialize=x=>JSON.stringify(x,null,2)+"\n";
for(const [k,r]of Object.entries(B))q("input identity "+k,pinEq(H.textPin(r.raw),r.pin));
const m=J("manifest"),s=J("selection"),a=J("authority"),g=J("graph"),o=J("overlay"),types=J("types"),bundle=J("source_bundle"),ts=m.build_order,prior=J("prior_manifest");
for(const k of ["build_order","counts","source_bundle","public_types","source_reviews","current_dependency_bindings","current_parent_selection_overlay","guard17_restoration","prior_guard17_public_type_audits","root361_copy"])q("selection field "+k,H.equal(s[k],m[k]));
for(const k of ["counts","source_reviews","current_dependency_bindings","current_parent_selection_overlay","guard17_restoration","prior_guard17_public_type_audits","root361_copy","limits"])q("authority field "+k,H.equal(a[k],m[k]));
q("disabled authority",a.status==="AUTHOR_DISABLED_PENDING_ROOT_FREEZE"&&a.execution_authorized===false);
q("same limits",H.equal(m.limits,{timeout_seconds:1200,address_space_bytes:6442450944,jobs:1})&&H.equal(m.runtime,prior.runtime));
q("five subjects",ts.length===5&&new Set(ts.map(x=>x.module)).size===5&&new Set(ts.map(x=>x.source.git_blob)).size===5);
q("source bytes",ts.reduce((n,x)=>n+x.source.bytes,0)===53684);
q("ordered audit count",ts.reduce((n,x)=>n+x.audits.length,0)===47);
q("type count",ts.reduce((n,x)=>n+x.public_type_count,0)===65);
const keys=["even","stockcut","width","cofinal","pump"];
for(let i=0;i<ts.length;i++){
 const t=ts[i],api=J(keys[i]+"_api"),peer=J(keys[i]+"_peer"),src=api.subject.source_text||api.source_text,d=api.driver||api.public_type_driver||api.public_type_audit||api.imported_type_driver,dr=d.source_text,p=t.source_authority_binding;
 q(t.module+" source bytes",pinEq(H.textPin(src),t.source)&&H.equal(bundle.rows[i].source,t.source)&&bundle.rows[i].full_source===src);
 q(t.module+" source API",H.equal(p.api_source_path.reduce((o,k)=>o[k],api),t.source));
 q(t.module+" distinct peer",H.equal(p.peer_source_path.reduce((o,k)=>o[k],peer),t.source)&&peer.status===p.peer_status);
 q(t.module+" driver peer",H.equal(peer.driver,t.public_type_audit.source)&&H.equal(d.source,peer.driver));
 q(t.module+" driver identity",pinEq(H.textPin(dr),d.source));
 q(t.module+" imports",H.equal(Array.from(src.matchAll(/^import\s+(\S+)$/gm),x=>x[1]),t.imports));
 q(t.module+" source audit labels",H.equal(src.split("\n").filter(x=>x.startsWith("#print axioms ")),t.literal_ordered_audits));
 q(t.module+" type audit labels",H.equal(dr.split("\n").filter(x=>x.startsWith("#print axioms ")),t.public_type_audit.literal_ordered_audits));
 q(t.module+" full examples",Array.from(dr.matchAll(/^example\b/gm)).length===t.public_type_count);
 q(t.module+" full type names",types.new_modules[i].rows.every(x=>x.example.includes(x.name)&&dr.includes(x.example)&&src.includes(x.complete_type_header)));
 q(t.module+" type descriptors",H.equal(types.drivers[i],t.public_type_audit)&&types.new_modules[i].rows.length===t.public_type_count);
 q(t.module+" no proof bypass",!/\b(?:sorry|admit|native_decide|unsafe)\b|^\s*(?:axiom|#eval)\b/m.test(src)&&!/\b(?:sorry|admit|native_decide|unsafe)\b|^\s*(?:axiom|#eval)\b/m.test(dr));
 q(t.module+" literal type label/full name correspondence",t.public_type_audit.literal_ordered_audits.every((x,j)=>x==="#print axioms "+t.audits[j]||x==="#print axioms "+t.audits[j].slice(t.module.length+1)));
}
const r=J("pass_descriptor"),ad=J("adoption"),batch=J("batch"),inv=J("inventory"),cache=J("cache"),rev=J("root_review");
q("original statuses",H.equal(batch.results.map(x=>x.status),["PASS","PASS","REJECTED","PASS"]));
q("original no endpoint reentry",H.equal(inv.original_endpoint_acquisitions,{metadata:1,job_logs:1,artifact_metadata:1})&&inv.original_run_reexecutions===0);
q("original custody counts",inv.file_count===842&&inv.files.length===842&&inv.chunk_count===906&&inv.raw_bytes===5210355&&inv.files.reduce((n,x)=>n+x.pin.bytes,0)===5210355);
q("Root original review",rev.comparisons===129&&rev.findings.length===0&&rev.checks.every(x=>x.pass===true));
q("three exact original admissions",r.rows.length===3&&ad.accepted.length===3&&H.equal(r.rows.map(x=>x.index),[0,1,3]));
q("current failed source excluded",r.original_failed.length===1&&r.original_failed[0].source.git_blob!==ts[0].source.git_blob&&r.original_failed[0].module===ts[0].module);
for(let i=0;i<r.rows.length;i++){
 const x=r.rows[i],p=ad.accepted[i],rec=JSON.parse(B["original_"+x.receipt.git_blob].raw),qual=JSON.parse(B["original_"+x.qualified_receipt.git_blob].raw),ty=JSON.parse(B["original_"+x.imported_type_receipt.git_blob].raw);
 q(x.module+" exact Root whole row",Object.entries(p).every(([k,v])=>H.equal(x[k],v)));
 q(x.module+" source/type pass",rec.status==="PASS"&&ty.status==="PASS"&&qual.status==="PASS"&&qual.usable_fresh_object===true);
 q(x.module+" source audits",H.equal(rec.printed_axioms,p.source_audits)&&rec.printed_axioms.length===x.source_audit_count);
 q(x.module+" imported types",ty.public_type_count===x.imported_public_type_count&&H.equal(ty.printed_axioms,p.public_types.audits));
 q(x.module+" original batch/cache",H.equal(qual,batch.results.find(z=>z.index===x.index))&&H.equal(cache.verified_new_guard_objects[i],{module:x.module,fresh:{index:x.index,source:x.source,object:x.object,origin:"ORIGINAL_GUARD17_SOURCE_BUILD"}}));
 for(const item of [...Object.values(x.evidence),...Object.values(x.type_evidence)])q(x.module+" custody "+item.path,H.equal(inv.files.find(z=>z.path===item.path)?.pin,item.pin));
}
q("native copied62",g.providers.slice(0,62).length===62&&g.providers.slice(0,62).reduce((n,x)=>n+x.object.bytes,0)===46252208);
q("prior native authority",H.equal(g.providers.slice(0,59),J("prior_graph").providers));
const cp=J("copy_plan"),cd=J("copy_descriptor"),peer=J("copy_peer"),by=new Map(cp.providers.map(x=>[x.module,x]));
q("copy component frozen pin",H.equal(peer.subject.helper,B.copy_helper.pin)&&H.equal(peer.subject.descriptor,B.copy_descriptor.pin)&&H.equal(m.root361_copy.helper,B.copy_helper.pin));
q("copy narrowed scope",m.root361_copy.new_full_public_type_credit===0&&cd.counts.full_public_type_audits_granted===0&&m.counts.root361_new_full_public_type_credit===0);
q("copy21 topology",H.equal(g.providers.slice(62).map(x=>x.module),cd.copy_modules)&&g.providers.slice(62).every(x=>H.equal(x.source,by.get(x.module).source)&&H.equal(x.object,by.get(x.module).object)));
q("Foundation reuse",g.providers.filter(x=>x.module===cd.overlap.module).length===1);
q("combined83",g.providers.length===83&&new Set(g.providers.map(x=>x.module)).size===83&&g.providers.reduce((n,x)=>n+x.object.bytes,0)===55186880);
let seen=new Map(g.providers.map(x=>[x.module,x]));const edges=[];
for(const t of ts){for(const name of t.imports){const p=seen.get(name);q(t.module+" resolved "+name,!!p);if(p)edges.push({from:t.module,to:name,kind:p.selected?"EARLIER_SELECTED_NEW_SOURCE":(p.new_full_public_type_credit===0?"ORIGINAL_ROOT361_QUALIFIED_PROVIDER":"ACTUAL_QUALIFIED_PROVIDER"),source:p.source,...(p.object?{object:p.object}:{selected_index:p.index})});}seen.set(t.module,{...t,selected:true});}
q("all eight literal dependency edges",H.equal(edges,g.selected_import_edges)&&edges.length===8);
q("only StockCut fresh dependency",H.equal(edges.filter(x=>x.kind==="EARLIER_SELECTED_NEW_SOURCE").map(x=>[x.from,x.to]),[[ts[4].module,ts[1].module]]));
q("current three parents",H.equal(o.current_qualified_parents,g.providers.slice(59,62)));
q("prior types retained",types.counts.prior_passed_public_types===557&&types.counts.external_root361_full_public_type_credit===0&&types.prior_guard17_passed_modules.reduce((n,x)=>n+x.rows.length,0)===37);
const block=(raw,kind,name)=>{const re=new RegExp("^"+kind+" "+name+"\\b","m"),m=re.exec(raw);if(!m)return null;const tail=raw.slice(m.index),end=/\n(?=(?:def |class |if __name__))/g.exec(tail);return(end?tail.slice(0,end.index):tail).replace(/\s+$/,"")+"\n";};
let literal=0;for(const m0 of B.prior_controller.raw.matchAll(/^(def|class) (\w+)\b/gm)){if(["activation_guard","validate_inputs","main"].includes(m0[2]))continue;q("literal prior component "+m0[2],block(B.prior_controller.raw,m0[1],m0[2])===block(B.controller.raw,m0[1],m0[2]));literal++;}
q("all38 old components",literal===38);
q("namespace isolation",B.wrapper.raw.includes('namespace={"__name__":"p196_root361_copy_only"')&&B.wrapper.raw.includes('exec(compile(helper_raw.decode("utf-8"),str(helper_path),"exec"),namespace)'));
q("external archives outside evidence",B.wrapper.raw.includes('copy_root=OUT.parent/')&&B.wrapper.raw.includes('original_evidence=copy_root/"evidence"'));
q("new origin",B.main.raw.includes('"origin":"ORIGINAL_GUARD18_SOURCE_BUILD"'));
q("scope counts emitted separately",B.main.raw.includes('"prior_fresh_objects_copied":len(native_restored)')&&B.main.raw.includes('"root361_new_full_public_type_audits":0'));
for(const name of ["controller_inverse","workflow_inverse"]){const x=J(name);let f=x.original_full_source;for(const op of x.operations){q(name+" forward region "+op.before_start_utf16,f.slice(op.before_start_utf16,op.before_start_utf16+op.before.length)===op.before);f=f.slice(0,op.before_start_utf16)+op.after+f.slice(op.before_start_utf16+op.before.length);}q(name+" whole forward",f===x.current_full_source);for(const op of [...x.operations].reverse()){q(name+" reverse region "+op.after_start_utf16,f.slice(op.after_start_utf16,op.after_start_utf16+op.after.length)===op.after);f=f.slice(0,op.after_start_utf16)+op.before+f.slice(op.after_start_utf16+op.after.length);}q(name+" whole reverse",f===x.original_full_source);}
for(const key of ["manifest","selection","authority","source_bundle","types","graph","overlay"]){const x=J("inverse_"+key),old=J("prior_"+key),now=J(key);let f=C(old);for(const op of x.operations){if(op.after_present)f[op.field]=C(op.after);else delete f[op.field];}f=Object.fromEntries(x.current_top_level_field_order.map(k=>[k,f[k]]));q("whole JSON forward "+key,serialize(f)===B[key].raw);let back=C(now);for(const op of [...x.operations].reverse()){if(op.before_present)back[op.field]=C(op.before);else delete back[op.field];}back=Object.fromEntries(x.original_top_level_field_order.map(k=>[k,back[k]]));q("whole JSON reverse "+key,serialize(back)===B["prior_"+key].raw);}
let fa=C(a);fa.status="ROOT_FROZEN_ORIGINAL_GUARD_FRESH_CACHE";fa.execution_authorized=true;q("exact Root authority two fields",serialize(fa)===B.frozen_authority.raw);
let fc=B.controller.raw.replace('PLAN_STATUS="AUTHOR_DISABLED_PENDING_ROOT_FREEZE"','PLAN_STATUS="ROOT_FROZEN_ORIGINAL_GUARD_FRESH_CACHE"').replace("AUTHORITY_PIN="+JSON.stringify(B.authority.pin),"AUTHORITY_PIN="+JSON.stringify(B.frozen_authority.pin));q("exact Root controller two assignments",fc===B.frozen_controller.raw);
q("exact Root workflow assignment",B.workflow.raw.replace("CONTROLLER_PIN="+JSON.stringify(B.controller.pin),"CONTROLLER_PIN="+JSON.stringify(B.frozen_controller.pin))===B.frozen_workflow.raw);
return{schema:"P196_ORIGINAL_GUARD18_AUTHOR_STATIC_CHECKS_V1",comparisons:checks.length,findings:checks.filter(x=>!x.pass),checks,source_execution:0,controller_execution:0,provider_execution:0,endpoint_acquisitions:0};
}