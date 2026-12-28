(function VerifySeventhSource02(D,G,H){
const checks=[],same=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b)),ck=(name,ok,detail)=>checks.push({check:name,result:ok?"PASS":"FAIL",detail});
const text=k=>D[k].text,obj=k=>JSON.parse(text(k)),pin=k=>D[k].pin;
for(const [key,v] of Object.entries(D))ck("complete_input_identity:"+key,same(G.textPin(v.text),v.pin),v.pin);
const old=text("old_source"),cur=text("source"),inv=obj("source_inverse"),a=obj("source_API"),oa=obj("old_source_API"),dep=obj("dependencies"),od=obj("old_dependencies"),req=obj("required105"),map=obj("actual625_map"),root=obj("actual625_root"),target=obj("failed_target"),log=text("strict_log"),diagnosis=obj("diagnosis_and_repair");
ck("exact_failed_source_digest",target.source_sha256===pin("old_source").sha256,target.source_sha256);
ck("exact_failed_stage",target.status==="failed"&&target.stage==="strict_compile"&&target.build.exit_code===1&&!target.build.wall_timeout,{stage:target.stage,seconds:target.build.seconds});
ck("exact_failed_log_digest",target.build.log_sha256===pin("strict_log").sha256,pin("strict_log"));
ck("full_diagnostic_error_set",log.includes(":236:3: error: unknown tactic")&&log.includes(":232:16: error: unsolved goals")&&(log.match(/: error:/g)||[]).length===2,"two diagnostic lines, one unsupported command and its unsolved enclosing proof");
ck("no_endpoint_credit_from_print",diagnosis.endpoint_credit.module_accepted===false&&diagnosis.endpoint_credit.first_endpoint_accepted===false&&diagnosis.endpoint_credit.second_endpoint_accepted===false&&log.includes("sorryAx"),diagnosis.endpoint_credit);
ck("one_exact_source_region",inv.regions.length===1,inv.regions.length);
let forward=old,reverse=cur;
for(const r of inv.regions){ck("source_old_region",old.slice(r.start_utf16,r.old_end_utf16)===r.before,r);ck("source_new_region",cur.slice(r.start_utf16,r.new_end_utf16)===r.after,r);forward=forward.slice(0,r.start_utf16)+r.after+forward.slice(r.old_end_utf16);reverse=reverse.slice(0,r.start_utf16)+r.before+reverse.slice(r.new_end_utf16);}
ck("source_forward_exact",forward===cur,pin("source"));ck("source_reverse_exact",reverse===old,pin("old_source"));
ck("exact_unsupported_tactic_repair",inv.regions[0].before==="  by_contra hn\n"&&inv.regions[0].after==="  apply Classical.byContradiction\n  intro hn\n",inv.regions[0]);
ck("unknown_tactic_removed",!/\bby_contra\b/.test(cur),"source02");
ck("forbidden_tokens_absent",!/\b(sorry|admit|axiom|native_decide|implemented_by)\b/.test(cur),"same native raw source-token policy");
for(const re of [/^import .+$/gm,/^set_option .+$/gm,/^namespace .+$/gm,/^#print axioms .+$/gm])ck("unchanged_source_directives:"+String(re),same(old.match(re),cur.match(re)),cur.match(re));
ck("own_declaration_count",a.own_declarations.length===17&&oa.own_declarations.length===17,17);
let changed=[];
for(let i=0;i<a.own_declarations.length;i++){const r=a.own_declarations[i],o=oa.own_declarations[i],label=r.name;
ck("header_exact:"+label,r.header===o.header&&same(r.header_pin,o.header_pin),r.header_pin);
ck("current_header_span:"+label,cur.slice(r.start_utf16,r.type_end_utf16)===r.header&&same(G.textPin(r.header),r.header_pin),[r.start_utf16,r.type_end_utf16]);
ck("current_whole_span:"+label,cur.slice(r.start_utf16,r.end_utf16)===r.text&&same(G.textPin(r.text),r.pin),r.pin);
ck("original_whole_span:"+label,old.slice(o.start_utf16,o.end_utf16)===o.text&&same(G.textPin(o.text),o.pin),o.pin);
if(r.text!==o.text)changed.push(label);
if(label!=="ten_thirteen_seventh_lower")ck("whole_definition_unchanged:"+label,r.text===o.text&&same(r.pin,o.pin),r.pin);}
ck("only_private_proof_changed",same(changed,["ten_thirteen_seventh_lower"]),changed);
ck("public_count",a.public_endpoints.length===2,2);
for(let i=0;i<2;i++){const r=a.public_endpoints[i],o=oa.public_endpoints[i];ck("public_header_exact:"+r.name,r.header===o.header&&same(r.header_pin,o.header_pin),r.header);ck("public_entire_body_exact:"+r.name,same(r.pin,o.pin)&&cur.slice(r.start_utf16,r.end_utf16)===old.slice(o.start_utf16,o.end_utf16),r.pin);ck("public_current_offsets:"+r.name,cur.slice(r.start_utf16,r.type_end_utf16)===r.header,[r.start_utf16,r.type_end_utf16]);}
const pool={};
for(const p of a.complete_provider_sources){const v=D["provider_"+p.key];pool[p.pin.git_blob]=v.text;ck("complete_provider_identity:"+p.module,same(v.pin,p.pin)&&same(G.textPin(v.text),p.pin),p.pin);ck("accepted_provider_source:"+p.module,map[p.module]?.source_sha256===p.pin.sha256,{module:p.module,source:map[p.module]?.source_sha256});}
pool[pin("source").git_blob]=cur;
ck("all_suppliers_unchanged",same(a.supplier_spans,oa.supplier_spans)&&a.supplier_spans.length===55,55);
for(const r of a.supplier_spans){const t=pool[r.source.git_blob];ck("supplier_body:"+r.provider_key+"."+r.name,t?.slice(r.start_utf16,r.end_utf16)===r.text&&same(G.textPin(r.text),r.pin),r.pin);ck("supplier_header:"+r.provider_key+"."+r.name,t?.slice(r.start_utf16,r.type_end_utf16)===r.header&&same(G.textPin(r.header),r.header_pin),r.header_pin);}
ck("complete_alias_count",a.complete_private_macro_bindings.length===15,15);
for(const b of a.complete_private_macro_bindings){const decl=b.declaration,source=pool[b.source.git_blob];ck("private_alias_supplier:"+b.macro,!!source&&source.slice(decl.start_utf16,decl.end_utf16)===decl.text&&decl.private===true&&same(G.textPin(decl.text),decl.pin),{source:b.source,declaration:decl.pin});const rows=[...a.own_declarations,...a.supplier_spans].filter(r=>same(r.pin,b.macro_declaration_pin));ck("private_alias_macro:"+b.macro,rows.length===1&&pool[b.macro_source.git_blob]?.includes(rows[0].text)&&same([...rows[0].text.matchAll(/\x60([A-Za-z0-9_.]+)/g)].map(x=>x[1]),[b.module,b.qualified_declaration]),b.macro_declaration_pin);}
ck("accepted_core_term_examples",diagnosis.accepted_term_availability.exact_existing_uses.length===3,diagnosis.accepted_term_availability.source);
for(const r of diagnosis.accepted_term_availability.exact_existing_uses)ck("accepted_core_term_use:"+r.start_utf16,pool[diagnosis.accepted_term_availability.source.git_blob]?.slice(r.start_utf16,r.end_utf16)===r.text&&same(G.textPin(r.text),r.pin)&&r.text==="apply Classical.byContradiction\n    intro hn",r);
ck("actual625_full_map_count",Object.keys(map).length===625,625);
ck("actual625_root_map_binding",same(root.actual_input.map,pin("actual625_map"))&&root.actual_input.pairs===625,root.actual_input);
ck("target_not_in_accepted_input",!(a.module in map),a.module);
ck("required105_count",req.count===105&&Object.keys(req.records).length===105,105);
ck("complete105_current_dependency_binding",same(dep.complete_required105_records,req.records)&&dep.required_project_dependency_count===105,105);
for(const [m,r] of Object.entries(req.records))ck("complete_accepted_record:"+m,same(map[m],r),{module:m,source:r.source_sha256,object:r.object_sha256});
for(const [m,r] of Object.entries(od.complete_required104_records))ck("historical104_unchanged:"+m,same(dep.complete_required104_records[m],r)&&same(req.records[m],r),{module:m,source:r.source_sha256,object:r.object_sha256});
ck("current_input_exact",same(dep.accepted_input.map,pin("actual625_map"))&&same(dep.accepted_input.admission,pin("actual625_root"))&&same(dep.runtime_admission_obligation.admission,pin("actual625_root")),dep.accepted_input);
ck("accepted_sixth_record_exact",same(root.added.exact_record,map[root.added.module])&&root.added.module===a.imports[0],{module:root.added.module,source:root.added.source,object:root.added.object});
const seen=new Set(),compiler=new Set();function visit(m){if(!m.startsWith("P196.")){compiler.add(m);return;}if(seen.has(m))return;const r=req.records[m];if(!r)throw Error("missing dependency "+m);seen.add(m);for(const n of r.imports)visit(n);}a.imports.forEach(visit);
ck("exact_transitive_closure",same([...seen].sort(),Object.keys(req.records).sort()),{count:seen.size});
ck("exact_compiler_imports",same([...compiler].sort(),req.compiler_imports.slice().sort()),[...compiler].sort());
ck("current_order_exact",same(dep.ordered_required_modules,req.ordered_required_modules),req.ordered_required_modules.length);
const mi=obj("metadata_inverse");
function applyGroups(base,groups,back){const result=JSON.parse(JSON.stringify(base));for(const x of groups){let q=result;for(const k of x.path.slice(0,-1))q=q[k];const k=x.path.at(-1),present=back?x.after_present:x.before_present,value=back?x.after:x.before;ck("json_preimage:"+back+":"+JSON.stringify(x.path),Object.prototype.hasOwnProperty.call(q,k)===present&&(!present||same(q[k],value)),null);if(back?x.before_present:x.after_present)q[k]=back?x.before:x.after;else delete q[k];}return result;}
for(const doc of mi.documents){const before=doc.role==="source_API"?oa:od,after=doc.role==="source_API"?a:dep;ck("metadata_forward:"+doc.role,same(applyGroups(before,doc.groups,false),after),doc.after);ck("metadata_reverse:"+doc.role,same(applyGroups(after,doc.groups,true),before),doc.before);}
ck("all_current_source_operations_zero",Object.values(diagnosis.actions).every(x=>x===0),diagnosis.actions);
return {schema:"p196.e8-phase-nine-seventh-source02.static-checks.v1",status:checks.every(x=>x.result==="PASS")?"PASS_SOURCE_REPAIR_API_AND_DEPENDENCIES_UNCOMPILED":"FAIL",check_count:checks.length,passed:checks.filter(x=>x.result==="PASS").length,failed:checks.filter(x=>x.result==="FAIL").length,checks};
})