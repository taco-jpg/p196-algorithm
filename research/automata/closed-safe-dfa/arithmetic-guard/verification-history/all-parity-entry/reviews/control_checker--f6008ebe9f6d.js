function sha256Binary(s){const n=s.length,total=Math.ceil((n+9)/64)*64,byte=i=>i<n?s.charCodeAt(i):i===n?128:i>=total-8?Math.floor(n*8/2**(8*(total-1-i)))&255:0;const k=[],h=[];for(let p=2;k.length<64;p++){let q=true;for(let d=2;d*d<=p;d++)if(p%d===0){q=false;break;}if(q){if(h.length<8)h.push((Math.sqrt(p)%1*4294967296)|0);k.push((Math.cbrt(p)%1*4294967296)|0);}}const R=(x,n)=>(x>>>n)|(x<<(32-n)),w=[];for(let o=0;o<total;o+=64){for(let j=0;j<16;j++)w[j]=(byte(o+4*j)<<24)|(byte(o+4*j+1)<<16)|(byte(o+4*j+2)<<8)|byte(o+4*j+3);for(let j=16;j<64;j++){const x=w[j-15],y=w[j-2];w[j]=(w[j-16]+(R(x,7)^R(x,18)^(x>>>3))+w[j-7]+(R(y,17)^R(y,19)^(y>>>10)))|0;}let[A,B,C,D,E,F,G,H]=h;for(let j=0;j<64;j++){const u=(H+(R(E,6)^R(E,11)^R(E,25))+((E&F)^(~E&G))+k[j]+w[j])|0,v=((R(A,2)^R(A,13)^R(A,22))+((A&B)^(A&C)^(B&C)))|0;H=G;G=F;F=E;E=(D+u)|0;D=C;C=B;B=A;A=(u+v)|0;}for(const[j,v]of[A,B,C,D,E,F,G,H].entries())h[j]=(h[j]+v)|0;}return h.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}
function sha1Binary(s){const n=s.length,total=Math.ceil((n+9)/64)*64,w=new Int32Array(80),rot=(x,k)=>(x<<k)|(x>>>(32-k));let h0=0x67452301,h1=0xefcdab89|0,h2=0x98badcfe|0,h3=0x10325476,h4=0xc3d2e1f0|0;const byte=i=>i<n?s.charCodeAt(i):i===n?128:i>=total-8?Math.floor(n*8/2**(8*(total-1-i)))&255:0;for(let o=0;o<total;o+=64){for(let j=0;j<16;j++){const q=o+4*j;w[j]=(byte(q)<<24)|(byte(q+1)<<16)|(byte(q+2)<<8)|byte(q+3);}for(let j=16;j<80;j++)w[j]=rot(w[j-3]^w[j-8]^w[j-14]^w[j-16],1);let a=h0,b=h1,c=h2,d=h3,e=h4;for(let j=0;j<80;j++){const f=j<20?(b&c)|(~b&d):j<40?b^c^d:j<60?(b&c)|(b&d)|(c&d):b^c^d,k=j<20?0x5a827999:j<40?0x6ed9eba1:j<60?0x8f1bbcdc:0xca62c1d6,t=(rot(a,5)+f+e+k+w[j])|0;e=d;d=c;c=rot(b,30);b=a;a=t;}h0=(h0+a)|0;h1=(h1+b)|0;h2=(h2+c)|0;h3=(h3+d)|0;h4=(h4+e)|0;}return[h0,h1,h2,h3,h4].map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}
function textPin(raw){const b=unescape(encodeURIComponent(raw));return{git_blob:sha1Binary("blob "+b.length+"\0"+b),bytes:b.length,sha256:sha256Binary(b)};}
function equal(a,b){if(a===b)return true;if(a===null||b===null||typeof a!=="object"||typeof b!=="object")return false;if(Array.isArray(a)!==Array.isArray(b))return false;const ka=Object.keys(a).sort(),kb=Object.keys(b).sort();return ka.length===kb.length&&ka.every((k,i)=>k===kb[i]&&equal(a[k],b[k]));}

function sha256Text(raw){return sha256Binary(unescape(encodeURIComponent(raw)));}

function guard11CoreChecks(q,H){
 const checks=[];const c=(label,pass)=>checks.push({label,pass:!!pass});const eq=H.equal,pin=H.textPin;
 const raw=p=>{const w=q.bag[p.git_blob];if(!w)throw Error("missing "+p.git_blob);return w.raw;},obj=p=>JSON.parse(raw(p));
 const m=JSON.parse(q.manifest.raw),s=JSON.parse(q.selection.raw),a=JSON.parse(q.authority.raw),it=JSON.parse(q.interface.raw),tpl=JSON.parse(q.template.raw);
 const inv=JSON.parse(q.controller_inverse.raw),wi=JSON.parse(q.workflow_inverse.raw);
 const split=s=>{const x=[...s.matchAll(/^def (\w+)\(/gm)];return Object.fromEntries(x.map((r,i)=>[r[1],s.slice(r.index,i+1<x.length?x[i+1].index:s.indexOf('\nif __name__',r.index)>=0?s.indexOf('\nif __name__',r.index):s.length)]));};
 const before=split(q.parent.raw),after=split(q.controller.raw);
 function invert(label,old,current,edits){let f=old;for(let i=0;i<edits.length;i++){const e=edits[i],p=e.before_start_utf16;c(label+" forward slice "+i,f.slice(p,p+e.before.length)===e.before);f=f.slice(0,p)+e.after+f.slice(p+e.before.length);}c(label+" forward whole",f===current);let r=current;for(let i=edits.length-1;i>=0;i--){const e=edits[i],p=e.after_start_utf16;c(label+" reverse slice "+i,r.slice(p,p+e.after.length)===e.after);r=r.slice(0,p)+e.before+r.slice(p+e.after.length);}c(label+" reverse whole",r===old);}
 for(const k of ["controller","controller_inverse","authority","manifest","selection","workflow","workflow_inverse","interface","template","parent"])c("whole input "+k,eq(pin(q[k].raw),q[k].pin));
 c("executed parent pin",eq(inv.parent,q.parent.pin));
 c("whole parent embedded",inv.before_source===q.parent.raw);
 c("whole successor embedded",inv.after_source===q.controller.raw&&eq(inv.after,q.controller.pin));
 invert("controller",inv.before_source,inv.after_source,inv.edits);
 invert("workflow",wi.before_source,wi.after_source,wi.edits);
 c("workflow executed donor",eq(wi.before,q.parent_workflow.pin)&&wi.before_source===q.parent_workflow.raw);
 c("workflow current exact",eq(wi.after,q.workflow.pin)&&wi.after_source===q.workflow.raw);
 c("old32 new33 functions",Object.keys(before).length===32&&Object.keys(after).length===33);
 const changed=Object.keys(before).filter(n=>before[n]!==after[n]);
 c("only three current functions changed",eq(changed,["activation_guard","validate_inputs","main"]));
 c("one additive restorer",eq(Object.keys(after).filter(n=>!before[n]),["restore_original_guard10_passes"]));
 for(const n of inv.function_preservation.literal_old_functions)c("literal old function "+n,before[n]===after[n]);
 c("new helper exact whole body",after.restore_original_guard10_passes.trimEnd()===q.helper.raw.trimEnd());
 invert("validate component",before.validate_inputs,after.validate_inputs,inv.validate_component_edits);
 invert("main component",before.main,after.main,inv.main_component_edits);
 c("activation only generation path change",before.activation_guard.replaceAll("original-guard10-ACTIVATE.json","original-guard11-ACTIVATE.json")===after.activation_guard);
 const tail=s=>s.slice(s.indexOf('\nif __name__'));
 c("failure boundary literal",tail(q.parent.raw)===tail(q.controller.raw));
 const cls=s=>s.slice(s.indexOf("class SafeRedirect"),s.indexOf("\ndef ",s.indexOf("class SafeRedirect")));
 c("redirect class literal",cls(q.parent.raw)===cls(q.controller.raw));
 c("disabled status literal",q.controller.raw.includes('PLAN_STATUS="DISABLED_PENDING_ROOT_FREEZE"')&&a.status==="DISABLED_PENDING_ROOT_FREEZE"&&a.execution_authorized===false);
 const literal=n=>JSON.parse(q.controller.raw.match(new RegExp("^"+n+"=(.*)$","m"))[1]);
 c("controller manifest constant",eq(literal("MANIFEST_PIN"),q.manifest.pin));
 c("controller authority constant",eq(literal("AUTHORITY_PIN"),q.authority.pin));
 c("limits unchanged6GiB1200j1",eq(m.limits,{timeout_seconds:1200,address_space_bytes:6442450944,jobs:1})&&eq(a.limits,m.limits));
 for(const k of ["selection","counts","historical_dependency_authority","current_consumption_context","restoration","guard2_restoration","guard3_restoration","guard4_restoration","guard5_quarantine","guard6_restoration","guard7_restoration","guard8_restoration","guard8_quarantine","guard9_restoration","historical_guard9_quarantined_public_type_audit","current_dependency_bindings","source_reviews","historical_guard10_computational_probe","current_parent_selection_overlay","guard10_restoration"])c("authority manifest "+k,eq(a[k],m[k]));
 for(const k of ["build_order","counts","limits","restoration","guard2_restoration","guard3_restoration","guard4_restoration","guard5_quarantine","guard6_restoration","guard7_restoration","guard8_restoration","guard8_quarantine","guard9_restoration","historical_guard9_quarantined_public_type_audit","current_dependency_bindings","source_bundle","public_types","source_reviews","current_parent_selection_overlay","guard10_restoration"])c("selection manifest "+k,eq(s[k],m[k]));
 c("selection binding",eq(m.selection,q.selection.pin)&&eq(a.selection,q.selection.pin));
 c("manifest current schema",m.schema==="P196_ORIGINAL_GUARD11_NATIVE_MANIFEST_V1"&&s.schema==="P196_ORIGINAL_GUARD11_EXACT_SELECTION_V1");
 c("current task",m.task===a.task&&m.task==="root494839-original-guard11");
 c("result scope",m.result_scope===a.result_scope&&m.result_scope==="ACTUAL_LEAN_SOURCE_COMPILATION_ORDERED_AXIOMS_AND_IMPORTED_TYPES");
 for(const k of ["dependency_cache_rebuild_authorized","automatic_retry_allowed","separate_official_object_checker"])c("authority false "+k,a[k]===false);
 for(const k of ["restored_provider_compiler_invocations","historical_objects_copied","historical_registry_or_ledger_writes","prior_imported_type_audit_reexecutions","quarantined_original_objects_copied","quarantined_proof_source_recompilations","quarantined_imported_type_audit_invocations_max"])c("authority zero "+k,a[k]===0);
 c("authority one entry",a.source_invocations_per_identity_in_this_run===1&&a.prior_fresh_objects_copied===34);
 const history=obj(m.historical_dependency_authority),ledger=obj(m.current_consumption_context);
 c("closed historical reference only",history.status==="ALL_47_TRANSITIVE_NONSTD_PROVIDER_PAIRS_MATCH_PREVIOUS_ACCEPTANCE"&&history.count===47&&history.records.length===47&&history.provider_native_calls===0);
 c("803 unique earlier consumed IDs",ledger.count===803&&ledger.consumed_source_ids.length===803&&new Set(ledger.consumed_source_ids).size===803);
 const rk=["restoration","guard2_restoration","guard3_restoration","guard4_restoration","guard5_quarantine","guard6_restoration","guard7_restoration","guard8_restoration","guard9_restoration","guard10_restoration"];
 const desc=Object.fromEntries(rk.map(k=>[k,obj(m[k])]));
 const batches=rk.map(k=>obj(desc[k].batch)),priors=rk.map(k=>obj(desc[k].original_manifest));
 for(let i=0;i<rk.length;i++){c("historical runtime "+rk[i],eq(priors[i].runtime,m.runtime));c("historical limits "+rk[i],eq(priors[i].limits,m.limits));}
 const original=priors[9],b10=batches[9],r10=desc.guard10_restoration;
 c("exact latest original pin",eq(r10.original_manifest,q.parent_manifest.pin)&&eq(r10.original_controller,q.parent.pin));
 for(const[k,p]of Object.entries(r10.prior_restorations))c("latest prior descriptor "+k,eq(m[k],p)&&eq(original[k],p));
 const entered=new Set(batches.flatMap(b=>b.results.map(r=>r.source.git_blob)));
 const targets=m.build_order,ids=targets.map(t=>t.source.git_blob);
 c("three exact distinct subjects",targets.length===3&&new Set(ids).size===3&&new Set(targets.map(t=>t.module)).size===3);
 c("exact source identity order",eq(ids,["7b758be62084109346291acf87bf039d22c9ef7b","110efb58aaf91bd7639dcf588de0c4bd171b0fe2","dd4bc6363860901721ca19d74cf6c849ffad3971"]));
 c("authority subject IDs",eq(ids,a.source_ids)&&eq(ids,a.new_guard_source_ids)&&eq(a.dependency_cache_source_ids,[]));
 for(const id of ids){c("no previous source process "+id,!entered.has(id));c("no803 historical consumption "+id,!ledger.consumed_source_ids.includes(id));}
 c("source bytes29872",targets.reduce((n,t)=>n+t.source.bytes,0)===29872);
 c("source audits25",targets.reduce((n,t)=>n+t.audits.length,0)===25);
 const graph=obj(m.current_dependency_bindings);
 c("graph exact counts",eq(graph.counts,{providers:34,selected:3,modules:37,selected_import_edges:4,missing:0,cycles:0}));
 c("graph no quarantine",eq(graph.quarantined,[]));
 const providerRows=rk.filter(k=>k!=="guard5_quarantine").flatMap(k=>desc[k].rows);
 c("34 complete provider identities",providerRows.length===34&&new Set(providerRows.map(x=>x.module)).size===34);
 c("graph complete34 equality",eq(graph.providers.map(r=>[r.module,r.source,r.object]),providerRows.map(r=>[r.module,r.source,r.object])));
 const previousGraph=obj(JSON.parse(q.parent_manifest.raw).current_dependency_bindings);
 c("old31 exact ordered prefix",eq(graph.providers.slice(0,31),previousGraph.providers));
 c("provider bytes34169576",providerRows.reduce((n,r)=>n+r.object.bytes,0)===34169576);
 for(const id of ids)c("no copied provider source "+id,!providerRows.some(r=>r.source.git_blob===id));
 const bundle=obj(m.source_bundle),types=obj(m.public_types),overlay=obj(m.current_parent_selection_overlay);
 c("whole three-source bundle",bundle.schema==="P196_ORIGINAL_GUARD11_COMPLETE_SOURCE_BUNDLE_V1"&&bundle.rows.length===3&&bundle.source_byte_total===29872);
 c("current overlay source-only status",overlay.status==="CURRENT_SELECTION_BINDINGS_NOT_NATIVE_ACCEPTANCE");
 c("current overlay selected repair",eq(overlay.selected_repair,targets[0].source));
 c("current overlay consumed old source",eq(overlay.historical_consumed_source,original.build_order[2].source)&&eq(overlay.original_batch,r10.batch));
 c("unchanged consumer/API bindings",eq(overlay.historical_consumer_apis,targets.slice(1).map(t=>t.author_api))&&eq(overlay.unchanged_consumer_sources,targets.slice(1).map(t=>t.source)));
 c("five direct imported contract joins",overlay.contracts.length===5);
 for(let i=0;i<overlay.contracts.length;i++){const r=overlay.contracts[i];c("overlay source pair "+i,eq(r.current_selected_source,targets[0].source)&&eq(r.historical_source,original.build_order[2].source));c("overlay complete type "+i,r.complete_type===r.historical_declaration.full_header&&r.complete_type===r.current_declaration.full_header);c("overlay complete body "+i,r.historical_declaration.full_declaration===r.current_declaration.full_declaration);c("overlay declaration physically current "+i,raw(targets[0].source).includes(r.current_declaration.full_declaration));}
 const seen=new Set(providerRows.map(r=>r.module));
 const getPath=(o,path)=>path.reduce((v,k)=>v[k],o);
 for(let i=0;i<targets.length;i++){
  const t=targets[i],src=raw(t.source),driver=raw(t.public_type_audit.source),row=bundle.rows[i],pre="subject"+i+" ";
  c(pre+"complete source pin",eq(pin(src),t.source));
  c(pre+"indices and role",t.index===i&&t.new_subject_index===i&&t.role==="new_guard_source"&&t.relative_source===t.module.replaceAll(".","/")+".lean");
  c(pre+"imports exact",[...src.matchAll(/^import (\S+)/gm)].map(x=>x[1]).join("\n")===t.imports.join("\n"));
  c(pre+"topological order",t.imports.every(n=>seen.has(n)||["Std","Lean"].includes(n)));
  c(pre+"options exact",eq(src.split("\n").filter(x=>x.startsWith("set_option ")),t.options));
  c(pre+"ordered source audit lines",eq(src.split("\n").filter(x=>x.startsWith("#print axioms ")),t.literal_ordered_audits));
  c(pre+"whole bundled source",row.module===t.module&&eq(row.source,t.source)&&row.role===t.role&&row.full_source===src);
  c(pre+"no bypass/eval",!/\b(?:sorry|admit|native_decide|unsafe)\b|^\s*(?:axiom|#eval)\b/m.test(src));
  const api=obj(t.author_api),peer=obj(t.independent_peer),binding=t.source_authority_binding;
  c(pre+"exact author source",eq(getPath(api,binding.api_source_path),t.source));
  c(pre+"exact distinct peer source",eq(getPath(peer,binding.peer_source_path),t.source)&&peer.status===binding.peer_status);
  c(pre+"manifest exact peer row",eq(m.source_reviews.subjects[i],{module:t.module,source:t.source,author_api:t.author_api,independent_peer:t.independent_peer,source_authority_binding:binding}));
  c(pre+"proof source scope",t.evidence_kind==="LEAN_THEOREM_AND_DEFINITION_SOURCE");
  c(pre+"complete driver pin",eq(pin(driver),t.public_type_audit.source));
  c(pre+"driver exact type count",(driver.match(/^example\b/gm)||[]).length===t.public_type_audit.public_type_count);
  c(pre+"driver ordered audits",eq(driver.split("\n").filter(x=>x.startsWith("#print axioms ")),t.audits.map(x=>"#print axioms "+x)));
  c(pre+"driver no bypass",!/\b(?:sorry|admit|native_decide|unsafe)\b|^\s*(?:axiom|#eval)\b/m.test(driver));
  c(pre+"driver noncomputable scope",driver.includes("noncomputable section"));
  c(pre+"type dictionary source",types.new_modules[i].module===t.module&&eq(types.new_modules[i].source,t.source));
  c(pre+"type descriptor exact",eq(m.new_source_public_type_audits[i],t.public_type_audit)&&eq(types.drivers[i],t.public_type_audit));
  for(const r of types.new_modules[i].rows){c(pre+"type header "+r.name,src.slice(r.source_start_utf16).startsWith(r.full_type));c(pre+"driver whole example "+r.name,driver.includes(r.example));c(pre+"declaration source "+r.name,eq(r.author_declaration.source,t.source));c(pre+"whole declaration "+r.name,src.includes(r.author_declaration.full_declaration));}
  seen.add(t.module);
 }
 const t=targets[0],old=original.build_order[2],repair=obj(t.measured_repair.inverse);
 for(const k of ["imports","options","audits","literal_ordered_audits","public_type_audit"])c("measured exact retained "+k,eq(t[k],old[k]));
 c("measured old descriptor exact",eq(t.historical_guard10_descriptor,old)&&eq(t.original_guard10_source,old.source)&&t.original_guard10_index===2);
 c("measured actual failure",b10.results[2].status==="REJECTED"&&eq(b10.results[2].source,old.source)&&t.original_guard10_disposition==="REJECTED");
 c("measured source-only fresh",t.status==="FRESH_MEASURED_REPAIR_UNCOMPILED"&&t.partition==="measured_guard10_repair");
 c("measured original receipt",eq(obj(t.measured_repair.original_receipt),b10.results[2].original));
 c("measured consumed target",eq(obj(t.measured_repair.original_consumed).target,old)&&obj(t.measured_repair.original_consumed).status==="CONSUMED_BEFORE_PROCESS_ENTRY");
 c("measured diagnostic bytes",pin(raw(t.measured_repair.original_stdout)).bytes===b10.results[2].original.stdout.bytes&&pin(raw(t.measured_repair.original_stdout)).sha256===b10.results[2].original.stdout.sha256);
 c("measured whole source inverse",repair.original.source_text.replace(repair.region.before,repair.region.after)===raw(t.source)&&raw(t.source).replace(repair.region.after,repair.region.before)===repair.original.source_text);
 c("measured unchanged driver",eq(repair.unchanged.driver,t.public_type_audit.source));
 c("two new-source dispositions",targets.slice(1).every(t=>t.status==="FRESH_NEW_SOURCE_UNCOMPILED"&&t.partition==="new_guarded_collar_source"));
 const priorSizes={core:[19],prior_guard3_passed_modules:[15,18,6],prior_guard4_passed_modules:[18,9,10,16,12],prior_guard6_passed_modules:[27,6],prior_guard7_passed_modules:[28,3,6,2],prior_guard8_passed_modules:[24,2,6,11],prior_guard9_passed_modules:[14,5,10,8],prior_guard10_passed_modules:[11,3,4],new_modules:[11,12,7]};
 for(const[k,v]of Object.entries(priorSizes))c("public type count "+k,eq(k==="core"?[types.core.rows.length]:types[k].map(r=>r.rows.length),v));
 c("new30 prior293 totals",types.new_modules.reduce((n,r)=>n+r.rows.length,0)===30&&Object.entries(priorSizes).filter(([k])=>k!=="new_modules").flatMap(([,v])=>v).reduce((a,b)=>a+b,0)===293);
 c("three exact module-to-driver entries",eq(m.public_type_audits_by_module,Object.fromEntries(targets.map((t,i)=>[t.module,m.new_source_public_type_audits[i]]))));
 c("latest passed type receipts retained",eq(m.prior_guard10_public_type_audits.map(x=>x.receipt),b10.imported_type_audit_results));
 c("prior probe only original data",eq(m.historical_guard10_computational_probe,r10.historical_computational_probe)&&m.counts.bounded_computational_sources===0&&m.counts.bounded_computational_eval_commands===0);
 c("old invocation function literal",before.invoke_original_guard===after.invoke_original_guard&&before.import_type_audit===after.import_type_audit&&before.install_runtime===after.install_runtime);
 c("source consumption before entry retained",after.invoke_original_guard.indexOf("SOURCE_CONSUMED.json")<after.invoke_original_guard.indexOf("subprocess.Popen"));
 c("main current34 restoration before runtime",after.main.indexOf("restore_original_guard10_passes")<after.main.indexOf("install_runtime"));
 c("main blocked imports yield no-entry",after.main.includes('"status":"EXPLICIT_UNINVOKED"')&&after.main.includes('uninvoked.append(row);continue'));
 c("main readiness only qualified pass",after.main.indexOf('if final["status"]=="PASS":')<after.main.indexOf('ready[target["module"]]'));
 c("failed imported audit deletes temporary object",after.main.includes('final["status"]="IMPORT_TYPE_AUDIT_REJECTED";dest.unlink()'));
 c("no old quarantine or prior type invocation",!after.main.includes("restore_original_guard5_quarantine(")&&!after.main.includes("restore_original_guard8_quarantine(")&&!after.main.includes('import_type_audit(m["prior_'));
 c("no current probe evaluation",!after.main.includes("#eval")&&!after.main.includes("computational_probe="));
 for(const[k,key]of Object.entries({controller:"controller",authority:"authority",workflow:"workflow",manifest:"manifest",selection:"selection",controller_inverse:"controller_inverse",workflow_inverse:"workflow_inverse",restoration_helper:"helper",restoration_descriptor:"descriptor",restoration_inverse:"helper_inverse"}))c("interface exact "+k,eq(it[k],q[key].pin));
 for(const k of ["controller","authority","workflow","manifest","selection"])c("template exact "+k,eq(tpl[k],q[k].pin));
 c("template is disabled",tpl.status==="DISABLED_TEMPLATE_NOT_AN_ACTIVATION"&&tpl.stage_commit==="ROOT_STAGE_COMMIT_REQUIRED"&&tpl.automatic_retry_allowed===false);
 c("interface source counts",eq(it.counts,m.counts)&&eq(it.limits,m.limits));
 c("interface fixed three order",eq(it.source_order.map(x=>x.source),targets.map(x=>x.source)));
 c("interface five final freeze assignments",it.root_freeze.exact_assignment_count===5&&it.root_freeze.authority_assignments.length===2&&it.root_freeze.controller_assignments.length===2&&it.root_freeze.workflow_assignments.length===1);
 return {schema:"P196_GUARD11_INDEPENDENT_CONTROL_DATA_CHECKS_V1",comparison_count:checks.length,open_findings:checks.filter(x=>!x.pass),checks,controller_execution:0,source_execution:0,provider_replay:0,binary_acquisition:0,endpoint_acquisition:0};
}
