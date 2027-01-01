function checkContactQuotients(a,parents,inverse,H){
const rows=[],eq=(label,x,y)=>rows.push({label,pass:H.equal(x,y)}),ok=(label,b)=>eq(label,!!b,true);
const source=a.whole_source_utf8,driver=a.complete_public_type_driver.whole_utf8,closure=a.complete_source_closure,mods=new Map(closure.modules.map(r=>[r.module,r]));
eq("source:identity",H.textPin(source),a.subject.source);eq("driver:identity",H.textPin(driver),a.subject.driver);
eq("source:import",[...source.matchAll(/^import (.+)$/gm)].map(m=>m[1]),["P196.CarrySwitchOriginalFixedContacts"]);
eq("source:own_count",a.own_declarations.length,9);eq("source:private_count",a.own_declarations.filter(r=>r.visibility==="private").length,6);eq("source:public_count",a.own_declarations.filter(r=>r.visibility==="public").length,3);
eq("driver:example_count",[...driver.matchAll(/^example\b/gm)].length,3);eq("driver:noncomputable",driver.includes("noncomputable section"),true);
ok("source:no_unchecked_escape",!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(source));
ok("source:correct_namespace",source.includes("namespace "+a.subject.namespace));
for(const d of a.own_declarations){
eq("own:source_owner:"+d.name,d.source,a.subject.source);
eq("own:header_slice:"+d.name,source.slice(d.source_start_utf16,d.source_start_utf16+d.full_header.length),d.full_header);
eq("own:body_slice:"+d.name,source.slice(d.source_start_utf16,d.source_end_utf16),d.full_declaration);
eq("own:header_hash:"+d.name,H.textPin(d.full_header),d.header_identity);
eq("own:body_hash:"+d.name,H.textPin(d.full_declaration),d.declaration_identity);
eq("own:namespace:"+d.name,d.qualified_name,a.subject.namespace+"."+d.name);
}
for(const [i,r]of a.public_types.entries()){
const d=a.own_declarations.find(x=>x.name===r.name);
eq("type:header:"+i,r.full_header,d.full_header);eq("type:full_type:"+i,r.full_type,d.full_type);
eq("type:example_slice:"+i,driver.slice(r.driver_start_utf16,r.driver_end_utf16),r.full_imported_example);
eq("type:example_hash:"+i,H.textPin(r.full_imported_example),r.example_identity);
eq("type:header_render:"+i,r.full_imported_example.slice(0,r.full_imported_example.indexOf(" := by")),r.full_header.replace(/^theorem\s+[A-Za-z0-9_]+/,"example"));
ok("type:exact_call:"+i,r.full_imported_example.includes("exact "+d.qualified_name+" "));
eq("type:current_source:"+i,r.source,a.subject.source);eq("type:current_driver:"+i,r.driver,a.subject.driver);
}
const sa=[...source.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1].trim()),da=[...driver.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1].trim());
eq("audits:source_order",sa,a.ordered_audits.map(r=>r.source_label));
eq("audits:driver_order",da,a.ordered_audits.map(r=>r.qualified_name));eq("audits:count",sa.length,3);
for(const r of a.literal_private_adapter_copies){
const p=parents.find(x=>H.equal(x.subject.source,r.parent_source));ok("copy:parent:"+r.name,!!p);
const d=p.own_declarations.find(x=>x.name===r.name);
eq("copy:literal:"+r.name,r.full_declaration,d.full_declaration);
eq("copy:current:"+r.name,source.slice(r.current_span.start_utf16,r.current_span.end_utf16),r.full_declaration);
eq("copy:identity:"+r.name,H.textPin(r.full_declaration),r.identity);
}
const inherited=parents.flatMap(p=>[...p.direct_defining_contracts.contracts,...p.own_declarations]);
eq("contracts:count",a.direct_defining_contracts.contracts.length,42);
for(const r of a.direct_defining_contracts.contracts){
const p=inherited.find(x=>x.module===r.module&&x.name===r.name&&H.equal(x.source,r.source));
ok("contract:closed_parent_locator:"+r.module+"."+r.name,!!p);
if(p){eq("contract:header:"+r.module+"."+r.name,r.full_header,p.full_header);eq("contract:body:"+r.module+"."+r.name,r.full_declaration,p.full_declaration);}
eq("contract:owner:"+r.module+"."+r.name,r.source,mods.get(r.module).source);
eq("contract:header_hash:"+r.module+"."+r.name,H.textPin(r.full_header),r.header_identity);
eq("contract:body_hash:"+r.module+"."+r.name,H.textPin(r.full_declaration),r.declaration_identity);
const m=mods.get(r.module);if(m.full_source_utf8)eq("contract:full_owner_slice:"+r.module+"."+r.name,m.full_source_utf8.slice(r.source_start_utf16,r.source_end_utf16),r.full_declaration);
}
eq("closure:module_count",mods.size,60);eq("closure:topological_count",closure.topological_order.length,60);eq("closure:root",closure.root,a.subject.module);
const pos=new Map(closure.topological_order.map((n,i)=>[n,i]));let edgeCount=0;
for(const r of closure.modules){
ok("closure:unique_topology:"+r.module,pos.has(r.module));
ok("closure:complete_source_pin:"+r.module,typeof r.source.git_blob==="string"&&r.source.git_blob.length===40&&r.source.bytes>0&&r.source.sha256.length===64);
if(r.full_source_utf8){eq("closure:full_text_pin:"+r.module,H.textPin(r.full_source_utf8),r.source);eq("closure:full_text_imports:"+r.module,[...r.full_source_utf8.matchAll(/^import (.+)$/gm)].map(m=>m[1]),r.imports);}
for(const d of r.imports){if(["Std","Lean"].includes(d)||d.startsWith("Init"))continue;edgeCount++;ok("closure:dependency_order:"+r.module+"->"+d,pos.has(d)&&pos.get(d)<pos.get(r.module));}
}
eq("closure:edge_count",edgeCount,81);eq("closure:edge_records",closure.project_edges.length,81);
eq("closure:available_count",closure.modules.filter(r=>r.object&&r.object.git_blob).length,46);
eq("closure:pending_count",closure.modules.filter(r=>!r.object||!r.object.git_blob).length,14);
eq("closure:artifact_gaps",closure.counts.affine_carrier_gaps,0);
const fragment=mods.get("P196.CarrySwitchProfileFragments");
eq("authority:fragment_source",fragment.source.git_blob,"a105104b592887e73f5e6e88cd3633052ae420e9");
eq("authority:fragment_object",fragment.object.git_blob,"997b6929d99896dc0a9db8c513616c405451b04c");
eq("authority:fragment_types",fragment.current_status_reference.scope.full_public_types,24);
eq("authority:fragment_audits",fragment.current_status_reference.scope.ordered_named_audits,4);
eq("authority:physical_current",mods.get("P196.CarrySwitchPhysicalProfileSuccessor").source.git_blob,"592c2c6944d0d1ff72075173495c48d87c0882cb");
eq("authority:physical_uncompiled",mods.get("P196.CarrySwitchPhysicalProfileSuccessor").object,null);
for(const p of a.current_authority.affine_artifacts.providers){
const r=mods.get(p.module);eq("affine:source:"+p.module,r.source,p.source);eq("affine:object:"+p.module,r.object,p.object);
eq("affine:no_new_type_credit:"+p.module,p.new_full_type_credit,0);eq("affine:no_new_theorem_credit:"+p.module,p.new_mathematical_credit,0);
if(p.kind==="EXACT_ORIGINAL_ACCEPTED_OBJECT_RESTORED")eq("affine:original_key:"+p.module,p.recomputed_original_key,p.original_accepted_key);
else{eq("affine:original_object_unknown",p.original_object_identity,null);eq("affine:no_original_equality",p.fresh_object_original_key_equality_claimed,false);eq("affine:named_audits",p.named_audits.length,5);eq("affine:zero_fulltypes",p.full_public_type_count,0);}
}
eq("inverse:additions",inverse.additions.length,2);
for(const x of inverse.additions){eq("inverse:absent_before:"+x.path,x.before,{exists:false});eq("inverse:complete_after:"+x.path,H.textPin(x.after_utf8),x.after);}
eq("inverse:unchanged_fixed",inverse.unchanged_parents[0],parents[0].subject);
eq("inverse:unchanged_mixed",inverse.unchanged_parents[1],parents[1].subject);
eq("source:explicit_same_witness",a.public_types[2].full_header.includes("∀ H T Q : Nat, ∃ n t : Nat, T≤n ∧ Q<t/p"),true);
eq("source:retained_core",a.public_types[2].full_header.includes("FixedContactCore q L threshold c p i0 g r i v n t"),true);
eq("source:all_phase_reserve",a.public_types[2].full_header.includes("(∀ j, j≤p →"),true);
eq("source:native_pending",a.status,"SOURCE_ONLY_UNCOMPILED");eq("source:zero_execution",Object.values(a.execution).every(x=>x===0),true);
return{schema:"P196_ORIGINAL_CONTACT_QUOTIENTS_AUTHOR_CHECKS_V1",count:rows.length,failures:rows.filter(r=>!r.pass),rows,qualification:"Static text/data checks only; proof validity remains for independent source review and future native Lean.",execution:a.execution};
}
