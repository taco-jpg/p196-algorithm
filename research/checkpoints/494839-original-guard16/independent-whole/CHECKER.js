function sha256Binary(s){const n=s.length,total=Math.ceil((n+9)/64)*64,byte=i=>i<n?s.charCodeAt(i):i===n?128:i>=total-8?Math.floor(n*8/2**(8*(total-1-i)))&255:0;const k=[],h=[];for(let p=2;k.length<64;p++){let q=true;for(let d=2;d*d<=p;d++)if(p%d===0){q=false;break;}if(q){if(h.length<8)h.push((Math.sqrt(p)%1*4294967296)|0);k.push((Math.cbrt(p)%1*4294967296)|0);}}const R=(x,n)=>(x>>>n)|(x<<(32-n)),w=[];for(let o=0;o<total;o+=64){for(let j=0;j<16;j++)w[j]=(byte(o+4*j)<<24)|(byte(o+4*j+1)<<16)|(byte(o+4*j+2)<<8)|byte(o+4*j+3);for(let j=16;j<64;j++){const x=w[j-15],y=w[j-2];w[j]=(w[j-16]+(R(x,7)^R(x,18)^(x>>>3))+w[j-7]+(R(y,17)^R(y,19)^(y>>>10)))|0;}let[A,B,C,D,E,F,G,H]=h;for(let j=0;j<64;j++){const u=(H+(R(E,6)^R(E,11)^R(E,25))+((E&F)^(~E&G))+k[j]+w[j])|0,v=((R(A,2)^R(A,13)^R(A,22))+((A&B)^(A&C)^(B&C)))|0;H=G;G=F;F=E;E=(D+u)|0;D=C;C=B;B=A;A=(u+v)|0;}for(const[j,v]of[A,B,C,D,E,F,G,H].entries())h[j]=(h[j]+v)|0;}return h.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}
function sha1Binary(s){const n=s.length,total=Math.ceil((n+9)/64)*64,w=new Int32Array(80),rot=(x,k)=>(x<<k)|(x>>>(32-k));let h0=0x67452301,h1=0xefcdab89|0,h2=0x98badcfe|0,h3=0x10325476,h4=0xc3d2e1f0|0;const byte=i=>i<n?s.charCodeAt(i):i===n?128:i>=total-8?Math.floor(n*8/2**(8*(total-1-i)))&255:0;for(let o=0;o<total;o+=64){for(let j=0;j<16;j++){const q=o+4*j;w[j]=(byte(q)<<24)|(byte(q+1)<<16)|(byte(q+2)<<8)|byte(q+3);}for(let j=16;j<80;j++)w[j]=rot(w[j-3]^w[j-8]^w[j-14]^w[j-16],1);let a=h0,b=h1,c=h2,d=h3,e=h4;for(let j=0;j<80;j++){const f=j<20?(b&c)|(~b&d):j<40?b^c^d:j<60?(b&c)|(b&d)|(c&d):b^c^d,k=j<20?0x5a827999:j<40?0x6ed9eba1:j<60?0x8f1bbcdc:0xca62c1d6,t=(rot(a,5)+f+e+k+w[j])|0;e=d;d=c;c=rot(b,30);b=a;a=t;}h0=(h0+a)|0;h1=(h1+b)|0;h2=(h2+c)|0;h3=(h3+d)|0;h4=(h4+e)|0;}return[h0,h1,h2,h3,h4].map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}
function textPin(raw){const b=unescape(encodeURIComponent(raw));return{git_blob:sha1Binary("blob "+b.length+"\0"+b),bytes:b.length,sha256:sha256Binary(b)};}
function equal(a,b){if(a===b)return true;if(a===null||b===null||typeof a!=="object"||typeof b!=="object")return false;if(Array.isArray(a)!==Array.isArray(b))return false;const ka=Object.keys(a).sort(),kb=Object.keys(b).sort();return ka.length===kb.length&&ka.every((k,i)=>k===kb[i]&&equal(a[k],b[k]));}

function sha256Text(raw){return sha256Binary(unescape(encodeURIComponent(raw)));}

function reviewGuard16Control(m) {
const C=[]; const eq=(a,b)=>equal(a,b); const ck=(name,ok,details)=>C.push({name,passed:!!ok,...(!ok?{details}: {})});
function pin(name,raw,p){ck(name,eq(textPin(raw),{git_blob:p.git_blob,bytes:p.bytes,sha256:p.sha256}));}
function roundtrip(name,d,before,after) {
 ck(name+".whole_before",d.before===before);ck(name+".whole_after",d.after===after);
 let cur=before;for(const [i,o] of d.operations.entries()){ck(name+".forward_site."+i,cur.slice(o.before_start_utf16,o.before_start_utf16+o.before.length)===o.before);cur=cur.slice(0,o.before_start_utf16)+o.after+cur.slice(o.before_start_utf16+o.before.length);}
 ck(name+".forward",cur===after);
 for(const [i,o] of [...d.operations].reverse().entries()){ck(name+".reverse_site."+i,cur.slice(o.after_start_utf16,o.after_start_utf16+o.after.length)===o.after);cur=cur.slice(0,o.after_start_utf16)+o.before+cur.slice(o.after_start_utf16+o.after.length);}
 ck(name+".reverse",cur===before);
}
function bodies(s){const re=/^(?:def|class) ([A-Za-z_]\w*)[(:]/gm;const a=[...s.matchAll(re)];const z=s.indexOf("\nif __name__");return Object.fromEntries(a.map((x,i)=>[x[1],s.slice(x.index,a[i+1]?.index??(z>=0?z+1:s.length)).trimEnd()+"\n"]));}
for(const name of ["controller","parent_controller","main","validation","workflow","return_helper"])pin(name,m[name].raw,m[name].pin);
const d=m.controller_inverse;roundtrip("controller",d,m.parent_controller.raw,m.controller.raw);
const old=bodies(m.parent_controller.raw),now=bodies(m.controller.raw);
ck("controller.function_count",Object.keys(now).filter(x=>x!=="SafeRedirect").length===39);
ck("controller.no_removed_functions",Object.keys(old).every(n=>n in now));
ck("controller.only_added_return_helper",eq(Object.keys(now).filter(n=>!(n in old)),["restore_original_guard15_return"]));
for(const n of m.interface.preserved_functions)ck("literal_function."+n,now[n]===old[n]);
ck("literal_SafeRedirect",old.SafeRedirect===now.SafeRedirect);
ck("literal_failure_footer",m.parent_controller.raw.slice(m.parent_controller.raw.indexOf("\nif __name__"))===m.controller.raw.slice(m.controller.raw.indexOf("\nif __name__")));
ck("current_main_component",now.main===m.main.raw.trimEnd()+"\n");
ck("current_validation_component",now.validate_inputs===m.validation.raw.trimEnd()+"\n");
ck("closed_return_helper_component",now.restore_original_guard15_return===m.return_helper.raw.trimEnd()+"\n");
roundtrip("main",m.main_inverse,old.main.trimEnd()+"\n",now.main.trimEnd()+"\n");
roundtrip("validation",m.validation_inverse,old.validate_inputs.trimEnd()+"\n",now.validate_inputs.trimEnd()+"\n");
roundtrip("workflow",m.workflow_inverse,m.workflow_inverse.before,m.workflow.raw);
ck("only_generation_activation_guard",old.activation_guard.replaceAll("original-guard15","original-guard16")===now.activation_guard);
ck("manifest_pin",m.controller.raw.includes("MANIFEST_PIN="+JSON.stringify(m.manifest.pin)));
ck("authority_pin",m.controller.raw.includes("AUTHORITY_PIN="+JSON.stringify(m.authority.pin)));
ck("disabled_plan",m.controller.raw.includes('PLAN_STATUS="AUTHOR_DISABLED_PENDING_ROOT_FREEZE"'));
const main=now.main;
ck("no_held_type_audit_reentry",!main.includes("quarantined_type")&&!main.includes("qualification[")&&!main.includes("restore_original_guard14_quarantine("));
ck("qualified_return_after_53",main.indexOf("restore_original_guard15_return(")>main.indexOf("restore_original_guard14_passes("));
ck("return_before_runtime",main.indexOf("restore_original_guard15_return(")<main.indexOf("lean=install_runtime(m)"));
ck("single_current_source_loop",(main.match(/for index,target in enumerate\(m\["build_order"\]\):/g)||[]).length===1);
ck("single_source_invocation_site",(main.match(/invoke_original_guard\(/g)||[]).length===1);
ck("single_type_invocation_site",(main.match(/import_type_audit\(/g)||[]).length===1);
ck("correct_current_origin",main.includes('"origin":"ORIGINAL_GUARD16_SOURCE_BUILD"')&&!main.includes('"origin":"ORIGINAL_GUARD15_SOURCE_BUILD"'));
ck("exact_copy_count",main.includes('len(ready)==len(restored)==54')&&main.includes('==42338552'));
ck("zero_prior_type_reexecution",main.includes('"prior_passed_type_audit_reexecutions":0')&&main.includes('"quarantined_imported_type_audit_compiler_invocations":0')&&main.includes('"prior_guard15_public_type_audit_compiler_invocations":0'));
ck("zero_provider_recompilation",main.includes('require(dependency_calls==0 and')&&main.includes('"restored_provider_compiler_invocations":0'));
const f=m.freeze;
for(const n of ["authority","controller","workflow"]) { const x=f[n]; pin("freeze.before."+n,x.before_text,x.before);pin("freeze.after."+n,x.after_text,x.after);ck("freeze.current."+n,x.before_text===m[n].raw); }
let A=JSON.parse(f.authority.before_text),B=JSON.parse(f.authority.after_text);A.status="ROOT_FROZEN_ORIGINAL_GUARD_FRESH_CACHE";A.execution_authorized=true;ck("freeze.authority_only_two",eq(A,B));
let c=f.controller.before_text;c=c.replace('PLAN_STATUS="AUTHOR_DISABLED_PENDING_ROOT_FREEZE"','PLAN_STATUS="ROOT_FROZEN_ORIGINAL_GUARD_FRESH_CACHE"');c=c.replace("AUTHORITY_PIN="+JSON.stringify(f.authority.before),"AUTHORITY_PIN="+JSON.stringify(f.authority.after));ck("freeze.controller_only_two",c===f.controller.after_text);
let w=f.workflow.before_text.replace("CONTROLLER_PIN="+JSON.stringify(f.controller.before),"CONTROLLER_PIN="+JSON.stringify(f.controller.after));ck("freeze.workflow_only_one",w===f.workflow.after_text);
ck("freeze_all_bodies_literal",eq(bodies(f.controller.before_text),bodies(f.controller.after_text)));
ck("freeze_five_fields",f.changed_fields===5&&f.source_changes===0&&f.function_body_changes===0&&!f.activated);
ck("freeze_manifest_unchanged",eq(f.manifest_unchanged,m.manifest.pin));ck("freeze_selection_unchanged",eq(f.selection_unchanged,m.selection.pin));
return {schema:"P196_GUARD16_INDEPENDENT_CONTROL_STATIC_REVIEW_V1",comparisons:C.length,failures:C.filter(x=>!x.passed),checks:C,execution:{controller:0,helper:0,source:0,provider:0,original_endpoints:0}};
}
function reviewGuard16Data(m){
 const C=[];const ck=(name,ok)=>C.push({name,passed:!!ok});const eq=equal;
 const p=x=>({git_blob:x.git_blob,bytes:x.bytes,sha256:x.sha256});
 const path=(o,a)=>a.reduce((v,k)=>v?.[k],o);
 const raw=pin=>m.contracts[pin.git_blob]?.raw;
 const doc=pin=>JSON.parse(raw(pin));
 const M=m.manifest,S=m.selection,A=m.authority,G=m.graph,T=m.types,B=m.bundle,O=m.overlay,R=m.restorations;
 const current={manifest:M,selection:S,authority:A,source_bundle:B,public_types:T,dependency_graph:G,parent_overlay:O};
 const old={};
 for(const [k,d]of Object.entries(m.inverses)){
  ck("data_inverse."+k+".before_hash",eq(textPin(d.before_text),p(d.before)));
  ck("data_inverse."+k+".after_hash",eq(textPin(d.after_text),p(d.after)));
  const a=JSON.parse(d.before_text),b=JSON.parse(d.after_text);old[k]=a;
  ck("data_inverse."+k+".current",eq(b,current[k]));
  const keys=[...new Set([...Object.keys(a),...Object.keys(b)])].filter(x=>!eq(a[x],b[x]));
  ck("data_inverse."+k+".exact_changed_keys",eq([...keys].sort(),d.top_level_changes.map(x=>x.key).sort()));
  let f=JSON.parse(d.before_text);for(const q of d.top_level_changes){
   ck("data_inverse."+k+".before."+q.key,Object.hasOwn(f,q.key)===q.before_present&&(!q.before_present||eq(f[q.key],q.before)));
   if(q.after_present)f[q.key]=q.after;else delete f[q.key];
  }ck("data_inverse."+k+".forward",eq(f,b));
  for(const q of [...d.top_level_changes].reverse()){
   ck("data_inverse."+k+".after."+q.key,Object.hasOwn(f,q.key)===q.after_present&&(!q.after_present||eq(f[q.key],q.after)));
   if(q.before_present)f[q.key]=q.before;else delete f[q.key];
  }ck("data_inverse."+k+".reverse",eq(f,a));
 }
 const authKeys=["selection","counts","historical_dependency_authority","current_consumption_context","restoration","guard2_restoration","guard3_restoration","guard4_restoration","guard5_quarantine","guard6_restoration","guard7_restoration","guard8_restoration","guard8_quarantine","guard9_restoration","historical_guard9_quarantined_public_type_audit","current_dependency_bindings","source_reviews","historical_guard10_computational_probe","current_parent_selection_overlay","guard10_restoration","guard11_restoration","guard12_restoration","guard13_restoration","guard14_restoration","guard14_quarantine","quarantined_public_type_audit","guard15_restoration","historical_guard15_same_object_qualification","prior_guard15_public_type_audits"];
 for(const k of authKeys)ck("authority_manifest."+k,eq(M[k],A[k]));
 const selectionKeys=["build_order","counts","limits","restoration","guard2_restoration","guard3_restoration","guard4_restoration","guard5_quarantine","guard6_restoration","guard7_restoration","guard8_restoration","guard8_quarantine","guard9_restoration","historical_guard9_quarantined_public_type_audit","current_dependency_bindings","source_bundle","public_types","source_reviews","current_parent_selection_overlay","guard10_restoration","guard11_restoration","guard12_restoration","guard13_restoration","guard14_restoration","guard14_quarantine","quarantined_public_type_audit","guard15_restoration","historical_guard15_same_object_qualification","prior_guard15_public_type_audits"];
 for(const k of selectionKeys)ck("selection_manifest."+k,eq(M[k],S[k]));
 ck("all_fixed_counts",eq(M.counts,m.interface.counts));
 ck("unchanged_limits",eq(M.limits,old.manifest.limits)&&eq(M.limits,{timeout_seconds:1200,address_space_bytes:6442450944,jobs:1}));
 ck("unchanged_runtime",eq(M.runtime,old.manifest.runtime));
 ck("authority_disabled",A.status==="AUTHOR_DISABLED_PENDING_ROOT_FREEZE"&&A.execution_authorized===false);
 ck("no_dependency_build_authority",A.dependency_cache_rebuild_authorized===false&&A.dependency_cache_source_ids.length===0&&A.restored_provider_compiler_invocations===0&&A.automatic_retry_allowed===false);
 ck("no_current_held_audit",A.quarantined_original_objects_copied===0&&A.quarantined_imported_type_audit_invocations_max===0&&G.quarantined.length===0);
 for(const [k,v]of Object.entries(R.guard15_restoration.prior_restorations))ck("literal_prior_restoration."+k,eq(M[k],v)&&eq(M[k],old.manifest[k]));
 ck("literal_old53_provider_graph",eq(G.providers.slice(0,53),old.dependency_graph.providers));
 const r15=R.guard15_restoration,q14=R.guard14_quarantine;
 const qr=m.outcomes[r15.batch.git_blob],batch15=JSON.parse(qr.raw),qualified=m.return_docs.qualification,acceptance=m.return_docs.acceptance;
 ck("return_descriptor_manifest",eq(M.guard15_restoration,m.return_descriptor_pin));
 ck("return_original_manifest",eq(r15.original_manifest,m.inverses.manifest.before)&&eq(M.historical_guard15_manifest,r15.original_manifest));
 ck("return_actual_qualification",eq(M.historical_guard15_same_object_qualification,r15.qualification.pin)&&eq(qualified,batch15.quarantined_object_qualification)&&eq(qualified,r15.accepted.current_qualification.whole));
 ck("return_actual_pass",qualified.status==="PASS"&&qualified.ready===true&&qualified.corrected_imported_type_audit.status==="PASS"&&qualified.original_proof_recompilations===0);
 ck("return_same_object",eq(qualified.object,q14.object)&&eq(qualified.source,q14.source)&&eq(G.providers[53].object,q14.object)&&eq(G.providers[53].source,q14.source));
 ck("return_audit_evidence_copied",eq(M.prior_guard15_public_type_audits.map(x=>x.receipt),batch15.imported_type_audit_results));
 ck("return_old_quarantine_type_exact",eq(T.prior_guard15_passed_modules[0],old.public_types.quarantined_module));
 ck("return_old_driver_preserved",eq(T.historical_guard15_quarantine_type_contract.driver,old.public_types.quarantined_driver)&&eq(M.quarantined_public_type_audit,old.manifest.quarantined_public_type_audit));
 for(const k of Object.keys(old.public_types).filter(k=>k==="core"||/^prior_guard\d+_passed_modules$/.test(k)))ck("literal_prior_type_contract."+k,eq(T[k],old.public_types[k]));
 const fixed=[["db90e3a8515222268a1984ac78c5ea05d61989df",6,4],["15ebb17bc6b50c7a61b326528918e63a66d53a47",11,8],["5c60364a3d98f3f29bc6dfc6d040ec66121b24f5",17,13],["e67ae14b81e0967a82232ce15b3f208a91065dfc",6,4],["e3df7f128bb1410b04781631c47ce63c30016085",16,13],["8c187c8a6ebe1db95019ff1de6d29ca0e339fbdb",8,10],["7046fffb2c5920c1324822459005e946d277dd5d",7,7]];
 ck("fixed_seven_ids",eq(M.build_order.map(t=>t.source.git_blob),fixed.map(x=>x[0])));
 ck("authority_ids",eq(A.source_ids,A.new_guard_source_ids)&&eq(A.source_ids,fixed.map(x=>x[0])));
 ck("source_byte_total",M.build_order.reduce((n,t)=>n+t.source.bytes,0)===56374&&B.source_byte_total===56374);
 ck("ordered_audit_total",M.build_order.reduce((n,t)=>n+t.audits.length,0)===59);
 ck("type_total",T.new_modules.reduce((n,t)=>n+t.rows.length,0)===71&&T.counts.current_public_types===71);
 ck("prior_type_total",Object.entries(T).filter(([k])=>k==="core"||/^prior_guard\d+_passed_modules$/.test(k)).reduce((n,[k,v])=>n+(k==="core"?v.rows.length:v.reduce((a,b)=>a+b.rows.length,0)),0)===467);
 ck("provider_count_bytes",G.providers.length===54&&new Set(G.providers.map(x=>x.module)).size===54&&G.providers.reduce((n,x)=>n+x.object.bytes,0)===42338552);
 const pkeys=["restoration","guard2_restoration","guard3_restoration","guard4_restoration","guard6_restoration","guard7_restoration","guard8_restoration","guard9_restoration","guard10_restoration","guard11_restoration","guard12_restoration","guard13_restoration","guard14_restoration"];
 const allproviders=pkeys.flatMap(k=>R[k].rows).concat([r15.accepted]);
 ck("all_provider_source_objects",eq(G.providers.map(r=>[r.module,r.source,r.object]),allproviders.map(r=>[r.module,r.source,r.object])));
 const consumed=new Set(JSON.parse(m.outcomes[M.current_consumption_context.git_blob].raw).consumed_source_ids);
 for(const w of Object.values(m.outcomes)){const o=JSON.parse(w.raw);for(const r of o.results||[])if(r.source?.git_blob)consumed.add(r.source.git_blob);}
 for(const [i,t]of M.build_order.entries()){
  ck("fresh_subject."+i,!consumed.has(t.source.git_blob)&&!G.providers.some(x=>x.source.git_blob===t.source.git_blob));
  ck("selected_status."+i,t.status==="FRESH_NEW_SOURCE_UNCOMPILED"&&t.role==="new_guard_source"&&t.partition==="new_original_target_source"&&t.evidence_kind==="LEAN_THEOREM_AND_DEFINITION_SOURCE");
 }
 const seen=new Map(G.providers.map(p=>[p.module,p]));const edges=[];
 for(const [i,t]of M.build_order.entries()){
  const sr=raw(t.source),dr=raw(t.public_type_audit.source),api=doc(t.author_api),peer=doc(t.independent_peer),b=t.source_authority_binding;
  ck("source_identity."+i,eq(textPin(sr),p(t.source)));
  ck("source_bundle."+i,eq(B.rows[i].source,t.source)&&B.rows[i].full_source===sr&&B.rows[i].module===t.module);
  ck("source_api_peer."+i,eq(path(api,b.api_source_path),t.source)&&eq(path(peer,b.peer_source_path),t.source)&&peer.status===b.peer_status);
  const own=api.subjects?.find(x=>x.module===t.module)||api.subject,decls=api.own_declarations||own.own_declarations,pub=api.public_types||own.public_declarations;
  ck("whole_api_source."+i,own.source_text===sr);
  const imports=sr.split(/\r?\n/).filter(x=>/^import /.test(x)).map(x=>x.slice(7).trim());
  ck("literal_imports."+i,eq(imports,t.imports));
  ck("index_and_path."+i,t.index===i&&t.new_subject_index===i&&t.relative_source===t.module.replaceAll(".","/")+".lean");
  ck("literal_source_options."+i,eq(sr.split(/\r?\n/).filter(x=>x.startsWith("set_option ")),t.options));
  ck("literal_source_audits."+i,eq(sr.split(/\r?\n/).filter(x=>x.startsWith("#print axioms ")),t.literal_ordered_audits)&&eq(api.ordered_audits||own.ordered_audits,t.audits));
  ck("source_audit_label_policy."+i,t.literal_ordered_audits.length===t.audits.length&&t.literal_ordered_audits.every((x,j)=>x==="#print axioms "+t.audits[j]||x==="#print axioms "+t.audits[j].replace(t.module+".","")));
  ck("source_no_bypass."+i,!/\b(?:sorry|admit|native_decide|unsafe)\b|^\s*(?:axiom|#eval)\b/m.test(sr));
  const d=t.public_type_audit,da=t.driver_authority,dp=doc(da.independent_peer);
  ck("driver_identity."+i,eq(textPin(dr),p(d.source)));
  ck("driver_peer."+i,eq(path(dp,da.peer_driver_path),d.source)&&dp.status===da.peer_status);
  ck("driver_api_text."+i,(api.imported_type_driver?.source_text||own.driver_text)===dr);
  ck("driver_counts."+i,d.public_type_count===fixed[i][1]&&T.new_modules[i].rows.length===fixed[i][1]&&(dr.match(/^example\b/gm)||[]).length===fixed[i][1]);
  ck("driver_audits."+i,eq(d.audits,t.audits)&&eq(dr.split(/\r?\n/).filter(x=>x.startsWith("#print axioms ")),d.literal_ordered_audits));
  ck("driver_audit_label_policy."+i,d.literal_ordered_audits.length===d.audits.length&&d.literal_ordered_audits.every((x,j)=>x==="#print axioms "+d.audits[j]||x==="#print axioms "+d.audits[j].replace(t.module+".","")));
  ck("driver_no_bypass."+i,!/\b(?:sorry|admit|native_decide|unsafe)\b|^\s*(?:axiom|#eval)\b/m.test(dr));
  ck("driver_table."+i,eq(T.drivers[i],d)&&eq(M.new_source_public_type_audits[i],d)&&eq(M.public_type_audits_by_module[t.module],d));
  ck("module_type_binding."+i,T.new_modules[i].module===t.module&&eq(T.new_modules[i].source,t.source)&&pub.length===T.new_modules[i].rows.length);
  for(const [j,row]of T.new_modules[i].rows.entries()){
   const decl=decls.find(x=>x.qualified_name===row.name),a=pub.find(x=>x.qualified_name===row.name);
   ck("full_type."+i+"."+j,!!decl&&!!a&&row.full_type===decl.full_type&&row.full_type===a.full_type&&row.complete_type_header===decl.full_header&&row.complete_type_header===a.full_header&&eq(row.author_declaration,decl));
   ck("source_header."+i+"."+j,!!decl&&sr.slice(decl.source_start_utf16,decl.source_start_utf16+decl.full_header.length)===decl.full_header);
   ck("source_whole_declaration."+i+"."+j,!!decl&&sr.slice(decl.source_start_utf16,decl.source_end_utf16).trimEnd()===decl.full_declaration);
   ck("exact_type_example."+i+"."+j,dr.includes(row.example)&&row.example.includes(row.driver_full_type)&&row.example.includes(row.name));
  }
  for(const name of t.imports){const q=seen.get(name);ck("closed_import."+i+"."+name,!!q);if(q)edges.push({from:t.module,to:name,...("index"in q?{kind:"EARLIER_SELECTED_NEW_SOURCE",index:q.index,source:q.source}:{kind:"ACTUAL_QUALIFIED_PROVIDER",source:q.source,object:q.object})});}
  seen.set(t.module,{index:i,source:t.source});
 }
 ck("exact_graph_edges",eq(edges,G.selected_import_edges));
 ck("exact_graph_counts",eq(G.counts,{providers:54,quarantined:0,selected:7,modules:61,selected_import_edges:11,missing:0,cycles:0}));
 ck("exact_graph_subjects",eq(G.selected,M.build_order.map(t=>Object.fromEntries(["index","module","source","imports","role","partition","evidence_kind"].map(k=>[k,t[k]])))));
 ck("current_overlay_original_outcomes",eq(O.original_failed,acceptance.failed)&&eq(O.original_uninvoked,batch15.uninvoked));
 ck("current_overlay_return",eq(O.current_qualified_parents,G.providers.slice(-1))&&eq(O.historical_same_object_qualification,M.historical_guard15_same_object_qualification));
 ck("current_overlay_selected",eq(O.selected_subjects,M.build_order.map(t=>({module:t.module,source:t.source,author_api:t.author_api})))&&eq(O.current_selected_dependencies,edges.filter(e=>e.kind==="EARLIER_SELECTED_NEW_SOURCE")));
 ck("no_native_claims",O.source_execution===0&&O.provider_replay===0&&G.source_execution===0&&S.source_execution==="NONE_AUTHOR_PREPARATION_ONLY");
 return{schema:"P196_GUARD16_INDEPENDENT_DATA_SOURCE_TYPE_JOINS_V1",comparisons:C.length,failures:C.filter(x=>!x.passed),checks:C,execution:{controller:0,helper:0,source:0,provider:0,original_endpoints:0}};
}
function reviewGuard16Delivery(m){
const C=[];const ck=(n,v)=>C.push({name:n,passed:!!v});const eq=equal;
const {api:A,index:I,map:PM,append:P,handoff:H,interface:F,freeze:Z,reads,inputs}=m;
const frozen=Object.fromEntries(["authority","controller","workflow"].map(k=>[k,Z[k].after]));
for(const k of ["authority","controller","workflow"]){
 ck("author_disabled."+k,eq(A.disabled_controls[k],inputs[k].pin));
 ck("author_frozen."+k,eq(A.frozen_controls[k],frozen[k])&&eq(I.root_frozen_controls[k],frozen[k])&&eq(PM.root_frozen_controls[k],frozen[k])&&eq(H.frozen_controls[k],frozen[k]));
 ck("frozen_remote_text."+k,reads[frozen[k].git_blob]?.raw===Z[k].after_text);
}
ck("whole_controller",eq(A.whole_controller.source,inputs.controller.pin)&&A.whole_controller.full_source===inputs.controller.raw);
ck("whole_workflow",eq(A.whole_workflow.source,inputs.workflow.pin)&&A.whole_workflow.full_source===inputs.workflow.raw);
for(const[k,v]of [["authority","authority"],["manifest","manifest"],["selection","selection"],["current_graph","graph"],["current_parent_overlay","parent_overlay"]])
 ck("embedded_current."+k,eq(A[k].pin,inputs[v].pin)&&eq(A[k].full,JSON.parse(inputs[v].raw)));
const T=JSON.parse(inputs.types.raw),M=JSON.parse(inputs.manifest.raw);
ck("type_pin",eq(A.public_types.pin,inputs.types.pin));
ck("whole_current_type_rows",eq(A.public_types.current_modules,T.new_modules)&&eq(A.public_types.prior_guard15_passed_modules,T.prior_guard15_passed_modules));
ck("no_current_held_audit",A.held_audit===null&&A.public_types.quarantined_module===null&&A.copied_return.current_imported_type_invocations===0&&A.copied_return.original_proof_recompilations===0);
ck("closed_return_descriptor",eq(A.copied_return.descriptor,inputs.return_descriptor.pin)&&eq(A.copied_return.full_descriptor,JSON.parse(inputs.return_descriptor.raw)));
ck("whole_source_bundle",eq(A.source_bundle,inputs.source_bundle.pin));
ck("components_exact",eq(A.components,F.components));
ck("inverse_records",eq(A.inverse_records.controller,F.inverses.controller)&&eq(A.inverse_records.data,F.inverses.data)&&eq(A.inverse_records.root_freeze,inputs.freeze_inverse.pin));
ck("counts_limits",eq(A.counts,F.counts)&&eq(A.limits,F.limits)&&eq(I.counts,F.counts));
ck("preserved_function_names",eq(A.preserved_function_inventory.map(x=>x.name),F.preserved_functions));
for(const x of A.preserved_function_inventory)ck("function_literal_identity."+x.name,eq(x.before_identity,x.after_identity));
ck("only_current_changed",eq(A.changed_existing_functions,["activation_guard","validate_inputs","main"])&&eq(A.added_functions,["restore_original_guard15_return"]));
for(const[i,t]of M.build_order.entries()){
 const x=A.subjects[i]; const {full_source,full_driver,...rest}=x;
 ck("complete_subject."+i,eq(rest,t)&&full_source===m.contracts[t.source.git_blob].raw&&full_driver===m.contracts[t.public_type_audit.source.git_blob].raw);
 ck("source_review."+i,eq(A.source_reviews[i],{module:t.module,source:t.source,api:t.author_api,source_peer:t.independent_peer,driver_authority:t.driver_authority}));
}
ck("index_api_pin",eq(I.api,inputs.author_api.pin)&&eq(H.api,I.api)&&eq(PM.author_api,I.api));
ck("index_map_pin",eq(I.publication_map,inputs.author_map.pin)&&eq(H.base_map,inputs.author_map.pin)&&eq(P.base_map,inputs.author_map.pin));
ck("handoff_index",eq(H.index,inputs.author_index.pin));
ck("interface_pin",eq(A.interface,inputs.interface.pin)&&eq(I.interface,inputs.interface.pin)&&eq(H.interface,inputs.interface.pin));
const entries=[...PM.entries,...P.entries],byPath=new Map(entries.map(e=>[e.path,e]));
ck("exact_path_count",entries.length===87&&byPath.size===87&&PM.entries.length===83&&P.entries.length===4);
ck("activation_excluded",!entries.some(e=>e.path===F.physical_paths.activation)&&P.includes_activation===false);
for(const e of entries){const r=reads[e.sha];ck("whole_readback."+e.path,!!r&&r.readback&&eq(textPin(r.raw),{git_blob:e.sha,bytes:e.bytes,sha256:e.sha256})&&e.mode==="100644"&&e.type==="blob");}
for(const k of ["controller","authority","workflow"])ck("primary_frozen_path."+k,byPath.get(F.physical_paths[k])?.sha===frozen[k].git_blob);
for(const k of ["manifest","selection"])ck("primary_data_path."+k,byPath.get(F.physical_paths[k])?.sha===inputs[k].pin.git_blob);
for(const t of M.build_order)for(const [k,p]of [["source",t.source],["driver",t.public_type_audit.source]])ck("physical_subject."+t.index+"."+k,entries.some(e=>e.sha===p.git_blob&&e.bytes===p.bytes&&e.sha256===p.sha256));
ck("copy_context",eq(A.copied_return.prior_qualified_receipt,M.historical_guard15_same_object_qualification));
ck("source_scope_unexpanded",I.source_scope?.length===undefined||I.source_scope.length===7);
return{schema:"P196_GUARD16_INDEPENDENT_FINAL_API_MAP_JOIN_V1",comparisons:C.length,failures:C.filter(x=>!x.passed),checks:C,paths_read_back:87,unique_blobs_read_back:86,execution:{source:0,provider:0,controller:0,helper:0,original_endpoints:0,ref_mutations:0}};
}
function makeGuard16Inputs(texts,refs){
 function w(pin){const raw=texts[pin.git_blob];if(typeof raw!=="string"||!equal(textPin(raw),{git_blob:pin.git_blob,bytes:pin.bytes,sha256:pin.sha256}))throw Error("Input identity mismatch "+pin.git_blob);return{raw,pin,readback:true};}
 const p=Object.fromEntries(Object.entries(refs.primary).map(([k,v])=>[k,w(v)])),j=k=>JSON.parse(p[k].raw);
 const control=Object.fromEntries(["controller","parent_controller","main","validation","workflow","return_helper","manifest","selection","authority"].map(k=>[k,p[k]]));
 for(const k of ["controller_inverse","main_inverse","validation_inverse","workflow_inverse","interface"])control[k]=j(k);control.freeze=j("freeze_inverse");
 const data={};for(const[k,n]of Object.entries({manifest:"manifest",selection:"selection",authority:"authority",graph:"graph",types:"types",bundle:"source_bundle",overlay:"parent_overlay",interface:"interface"}))data[k]=j(n);
 data.inverses=Object.fromEntries(Object.entries(refs.data_inverses).map(([k,v])=>[k,JSON.parse(w(v).raw)]));
 data.contracts=Object.fromEntries(refs.contracts.map(v=>[v.git_blob,w(v)]));
 data.restorations=Object.fromEntries(Object.entries(refs.restorations).map(([k,v])=>[k,JSON.parse(w(v).raw)]));
 data.outcomes=Object.fromEntries(refs.outcomes.map(v=>[v.git_blob,w(v)]));
 data.return_docs=Object.fromEntries(Object.entries(refs.return_documents).map(([k,v])=>[k,JSON.parse(w(v).raw)]));data.return_descriptor_pin=p.return_descriptor.pin;
 const delivery={};for(const[k,n]of Object.entries({api:"author_api",index:"author_index",map:"author_map",append:"author_append",handoff:"author_handoff",interface:"interface",freeze:"freeze_inverse"}))delivery[k]=j(n);
 delivery.reads=Object.fromEntries(refs.author_delivery.map(e=>[e.sha,w({git_blob:e.sha,bytes:e.bytes,sha256:e.sha256})]));delivery.contracts=data.contracts;delivery.inputs=p;
 return{control,data,delivery};
}
function reviewGuard16(texts,refs){const m=makeGuard16Inputs(texts,refs),groups={control:reviewGuard16Control(m.control),data:reviewGuard16Data(m.data),delivery:reviewGuard16Delivery(m.delivery)};return{groups,comparisons:Object.values(groups).reduce((n,g)=>n+g.comparisons,0),open_findings:Object.values(groups).flatMap(g=>g.failures)};}
