function sha256Binary(s){const n=s.length,total=Math.ceil((n+9)/64)*64,byte=i=>i<n?s.charCodeAt(i):i===n?128:i>=total-8?Math.floor(n*8/2**(8*(total-1-i)))&255:0;const k=[],h=[];for(let p=2;k.length<64;p++){let q=true;for(let d=2;d*d<=p;d++)if(p%d===0){q=false;break;}if(q){if(h.length<8)h.push((Math.sqrt(p)%1*4294967296)|0);k.push((Math.cbrt(p)%1*4294967296)|0);}}const R=(x,n)=>(x>>>n)|(x<<(32-n)),w=[];for(let o=0;o<total;o+=64){for(let j=0;j<16;j++)w[j]=(byte(o+4*j)<<24)|(byte(o+4*j+1)<<16)|(byte(o+4*j+2)<<8)|byte(o+4*j+3);for(let j=16;j<64;j++){const x=w[j-15],y=w[j-2];w[j]=(w[j-16]+(R(x,7)^R(x,18)^(x>>>3))+w[j-7]+(R(y,17)^R(y,19)^(y>>>10)))|0;}let[A,B,C,D,E,F,G,H]=h;for(let j=0;j<64;j++){const u=(H+(R(E,6)^R(E,11)^R(E,25))+((E&F)^(~E&G))+k[j]+w[j])|0,v=((R(A,2)^R(A,13)^R(A,22))+((A&B)^(A&C)^(B&C)))|0;H=G;G=F;F=E;E=(D+u)|0;D=C;C=B;B=A;A=(u+v)|0;}for(const[j,v]of[A,B,C,D,E,F,G,H].entries())h[j]=(h[j]+v)|0;}return h.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}
function sha1Binary(s){const n=s.length,total=Math.ceil((n+9)/64)*64,w=new Int32Array(80),rot=(x,k)=>(x<<k)|(x>>>(32-k));let h0=0x67452301,h1=0xefcdab89|0,h2=0x98badcfe|0,h3=0x10325476,h4=0xc3d2e1f0|0;const byte=i=>i<n?s.charCodeAt(i):i===n?128:i>=total-8?Math.floor(n*8/2**(8*(total-1-i)))&255:0;for(let o=0;o<total;o+=64){for(let j=0;j<16;j++){const q=o+4*j;w[j]=(byte(q)<<24)|(byte(q+1)<<16)|(byte(q+2)<<8)|byte(q+3);}for(let j=16;j<80;j++)w[j]=rot(w[j-3]^w[j-8]^w[j-14]^w[j-16],1);let a=h0,b=h1,c=h2,d=h3,e=h4;for(let j=0;j<80;j++){const f=j<20?(b&c)|(~b&d):j<40?b^c^d:j<60?(b&c)|(b&d)|(c&d):b^c^d,k=j<20?0x5a827999:j<40?0x6ed9eba1:j<60?0x8f1bbcdc:0xca62c1d6,t=(rot(a,5)+f+e+k+w[j])|0;e=d;d=c;c=rot(b,30);b=a;a=t;}h0=(h0+a)|0;h1=(h1+b)|0;h2=(h2+c)|0;h3=(h3+d)|0;h4=(h4+e)|0;}return[h0,h1,h2,h3,h4].map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}
function textPin(raw){const b=unescape(encodeURIComponent(raw));return{git_blob:sha1Binary("blob "+b.length+"\0"+b),bytes:b.length,sha256:sha256Binary(b)};}
function equal(a,b){if(a===b)return true;if(a===null||b===null||typeof a!=="object"||typeof b!=="object")return false;if(Array.isArray(a)!==Array.isArray(b))return false;const ka=Object.keys(a).sort(),kb=Object.keys(b).sort();return ka.length===kb.length&&ka.every((k,i)=>k===kb[i]&&equal(a[k],b[k]));}

function sha256Text(raw){return sha256Binary(unescape(encodeURIComponent(raw)));}

function guard7RestorationReview(p,H){
const out=[],E=H.equal,P=H.textPin,core=x=>({git_blob:x.git_blob,bytes:x.bytes,sha256:x.sha256});
const C=(label,a,b)=>{const pass=E(a,b);out.push({label,pass,...(pass?{}:{actual:a,expected:b})});};
const K=(label,a,b)=>{for(const[k,v]of Object.entries(b))C(label+"."+k,a?.[k],v);};
const B=(label,x)=>C(label,!!x,true),J=x=>JSON.parse(x.raw),bag=p.original_text_members;
const W=pin=>{if(!bag[pin.git_blob])throw Error("Unfetched text "+pin.git_blob);return bag[pin.git_blob];};
const R=pin=>J(W(pin));
for(const[k,w]of Object.entries(p))if(w&&typeof w.raw==="string")C("subject_pin."+k,P(w.raw),core(w.pin));
for(const[k,w]of Object.entries(bag)){C("text_lookup."+k,w.pin.git_blob,k);C("text_pin."+k,P(w.raw),core(w.pin));C("text_readback."+k,w.readback,true);}
const d=J(p.descriptor),a=J(p.addition_inverse),f=J(p.correction_inverse);
const apply=(s,ops,label)=>{for(const[i,o]of ops.entries()){C(label+"."+i+".removed",s.slice(o.offset_utf16,o.offset_utf16+o.remove.length),o.remove);s=s.slice(0,o.offset_utf16)+o.insert+s.slice(o.offset_utf16+o.remove.length);}return s;};
K("addition",a,{complete_before:"",complete_after:p.held_helper.raw,before:P(""),after:p.held_helper.pin,descriptor:p.descriptor.pin});
C("addition.forward",apply(a.complete_before,a.sequential_operations,"addition.forward"),a.complete_after);
C("addition.reverse",apply(a.complete_after,a.reverse_operations,"addition.reverse"),a.complete_before);
K("correction",f,{complete_before:p.held_helper.raw,complete_after:p.current_helper.raw,prior:p.held_helper.pin,current:p.current_helper.pin});
C("correction.count",f.operations.length,1);
K("correction.literal",f.operations[0],{remove:'inventory["counts"]["files"]',insert:'inventory["counts"]["raw_files"]'});
C("correction.forward",apply(f.complete_before,f.operations,"correction.forward"),f.complete_after);
C("correction.reverse",apply(f.complete_after,[...f.operations].reverse().map(x=>({...x,remove:x.insert,insert:x.remove})),"correction.reverse"),f.complete_before);
K("descriptor",d,{schema:"P196_ORIGINAL_GUARD7_EXACT_GUARD6_PASS_RESTORATION_V1",status:"COPY_TWO_ALREADY_QUALIFIED_OBJECTS_WITHOUT_REEXECUTION",transport:"PUBLISHED_AUTHENTICATED_ORIGINAL_GIT_BLOBS",source_compiler_invocations:0,provider_compiler_invocations:0,imported_type_audit_invocations:0,original_endpoint_requests:0,historical_registry_or_ledger_writes:0,separate_official_object_checker:false,automatic_retry_allowed:false});
const run={run_id:52950585732,job_id:163938975301,head:"23cd20bbd3dcdf12aac0819b7d9ea3b81c5451b5",attempt:1};
C("run",d.original_run,run);
const inv=R(d.inventory),review=R(d.root_custody_review),accept=R(d.root_acceptance);
K("inventory",inv,{original_run:run.run_id,original_job:run.job_id,original_head:run.head,all_decoded_byte_identities_verified:true,all_raw_blobs_published:true});
C("inventory.members",inv.files.length,266);C("inventory.raw_files",inv.counts.raw_files,266);B("inventory.old_files_absent",!("files"in inv.counts));
C("inventory.byte_sum",inv.files.reduce((n,r)=>n+r.bytes,0),3765528);
C("inventory.path_uniqueness",new Set(inv.files.map(x=>x.path)).size,266);
const indexed=Object.fromEntries(inv.files.map(x=>[x.path,core(x)]));
K("custody",review,{status:"ORIGINAL_FAILURE_FULLY_PRESERVED_TWO_QUALIFIED_ADMISSIONS",inventory:d.inventory,batch:d.batch,fresh_cache:d.cache});
K("custody.counts",review.counts,{findings:0,accepted_objects_total:19});
K("acceptance",accept,{schema:"P196_ROOT494839_GUARD6_ACCEPTED_TWO_V1",status:"LEAN419_SOURCE_AND_EXACT_IMPORTED_TYPE_VERIFIED",run:run.run_id,job:run.job_id,custody_review:d.root_custody_review});
C("acceptance.rows",accept.accepted.length,2);
const member=(label,x,read=true)=>{C(label+".inventory",indexed[x.path],x.pin);if(read){C(label+".pin",P(W(x.pin).raw),x.pin);return W(x.pin).raw;}};
const controls={};for(const[k,x]of Object.entries(d.control_members))controls[k]=JSON.parse(member("control."+k,x));
const b=controls.batch,cache=controls.cache,m=controls.manifest,historical=R(d.historical_guard5_quarantine);
for(const[k,v]of Object.entries({batch:d.batch,cache:d.cache,manifest:d.original_manifest,selection:d.original_selection,authority:d.original_authority}))C("control_binding."+k,d.control_members[k].pin,v);
K("activation",controls.activation,{controller:d.original_controller,authority:d.original_authority,manifest:d.original_manifest,selection:d.original_selection});
K("authority",controls.authority,{manifest:d.original_manifest,selection:d.original_selection});
K("batch",b,{manifest:d.original_manifest,selection:d.original_selection,run_id:run.run_id,head:run.head,attempt:1,source_compiler_invocations:3,new_guard_source_compiler_invocations:3,dependency_cache_compiler_invocations:0,restored_provider_compiler_invocations:0,prior_fresh_objects_copied:17,quarantined_original_objects_copied:1,quarantined_original_proof_recompilations:0,imported_type_audit_compiler_invocations:2,quarantined_imported_type_audit_compiler_invocations:1});
C("batch.indices",b.results.map(x=>x.index),[0,2,3]);C("batch.statuses",b.results.map(x=>x.status),["REJECTED","PASS","REJECTED"]);C("batch.uninvoked",b.uninvoked.map(x=>x.index),[1]);
K("batch.uninvokedrow",b.uninvoked[0],{status:"EXPLICIT_UNINVOKED",compiler_invocations:0});
K("cache",cache,{copied_dependency_count:17,rows:[]});C("cache.old_rows",cache.restored_rows.length,17);C("cache.new_rows",cache.verified_new_guard_objects.length,1);
for(const[k,v]of Object.entries(d.prior_restorations))C("prior_descriptor."+k,m[k],v);C("prior_quarantine",m.guard5_quarantine,d.historical_guard5_quarantine);
C("new.indices",d.rows.map(x=>x.restored_index),[17,18]);C("new.modules",d.rows.map(x=>x.module),["P196.OriginalForwardImage.FiniteNFA","P196.OriginalArithmeticGuard.CollaredNine"]);
const ready=new Set(cache.restored_rows.map(x=>x.module));C("prior.unique",ready.size,17);C("prior.bytes",cache.restored_rows.reduce((n,x)=>n+x.object.bytes,0),23344616);
const ax=s=>Array.from(s.matchAll(/'([^']+)'\s+(?:depends on axioms:\s*\[([\s\S]*?)\]|(does not depend on any axioms))/g)).map(x=>({declaration:x[1],axioms:x[3]?[]:x[2].split(",").map(z=>z.trim()).filter(Boolean)}));
const streams=(label,raw,receipt,names)=>{for(const k of["stdout","stderr"]){const pin=P(raw[k]);K(label+"."+k,pin,receipt[k]);}C(label+".empty_error",raw.stderr,"");const rows=ax(raw.stdout);C(label+".ordered_names",rows.map(x=>x.declaration),names);C(label+".exact_axioms",rows,receipt.printed_axioms);B(label+".allowed_axioms",rows.every(x=>x.axioms.every(v=>["propext","Classical.choice","Quot.sound"].includes(v))));};
for(const[i,row]of d.rows.entries()){
const l="row."+i;K(l+".admitted",row,accept.accepted[i]);
const raw={},typed={};for(const[k,item]of Object.entries(row.evidence)){const v=member(l+".proof."+k,item,k!=="object");if(k!=="object")raw[k]=v;}
for(const[k,item]of Object.entries(row.type_evidence))typed[k]=member(l+".type."+k,item);
const proof=JSON.parse(raw.receipt),qold=JSON.parse(raw.qualified_receipt),consumed=JSON.parse(raw.consumed),started=JSON.parse(raw.process_started),audit=JSON.parse(typed.receipt),entry=JSON.parse(typed.entry);
for(const[k,pin]of Object.entries({source:row.source,object:row.object,receipt:row.receipt}))C(l+".proof_binding."+k,row.evidence[k].pin,pin);
C(l+".type_receipt_binding",row.type_evidence.receipt.pin,row.imported_type_receipt);C(l+".type_source_binding",row.type_descriptor.source,row.type_evidence.source.pin);
C(l+".ordered_declarations",row.audits,row.ordered_declarations);C(l+".target_audits",row.audits,row.original_target.audits);
K(l+".proof",proof,{status:"PASS",exit_code:0,adoptable_object:true,original_invocations:1,source:row.source,module:row.module,candidate_object:row.object,limits:m.limits,dependency_cache_compiler_invocations:0,new_guard_source_compiler_invocations:1});
streams(l+".proof_stream",raw,proof,row.audits);C(l+".audit_count",proof.printed_axioms.length,row.source_audit_count);
K(l+".consumed",consumed,{status:"CONSUMED_BEFORE_PROCESS_ENTRY",target:row.original_target,limits:m.limits,role:"new_guard_source",reentry_allowed:false});
C(l+".command_length",consumed.command.length,6);C(l+".command_options",consumed.command.slice(1,4),["-j","1","-o"]);C(l+".command_source",consumed.command[5],row.original_target.relative_source);
K(l+".process",started,{module:row.module,source:row.source,role:"new_guard_source",dependency_cache_compiler_invocations:0,new_guard_source_compiler_invocations:1});
B(l+".pid",Number.isInteger(started.pid)&&started.pid>0);
K(l+".type_receipt",audit,{status:"PASS",exit_code:0,limits:m.limits,source:row.type_descriptor.source,public_type_count:row.imported_public_type_count,original_subject_proof_recompilations:0,accepted_provider_source_invocations:0,separate_official_object_checker:false});
C(l+".type_count",row.type_descriptor.public_type_count,row.imported_public_type_count);B(l+".type_in_batch",b.imported_type_audit_results.some(x=>E(x,audit)));
streams(l+".type_stream",typed,audit,row.type_descriptor.audits);
K(l+".type_entry",entry,{source:audit.source,command:audit.command,limits:m.limits,accepted_provider_source_invocations:0,original_subject_proof_recompilations:0,automatic_retry_allowed:false});
if(i===0){
K(l+".historical",row,{kind:"SAME_ORIGINAL_GUARD5_OBJECT_QUALIFIED_IN_GUARD6",original_target:historical.original_subject,source:historical.source,object:historical.object,type_descriptor:historical.new_driver});
C(l+".current_driver",row.type_descriptor,m.quarantined_public_type_audit);C(l+".old_qualified_pin",row.evidence.qualified_receipt.pin,row.original_failed_qualified_receipt);
K(l+".old_qualification",qold,{status:"IMPORT_TYPE_AUDIT_REJECTED",usable_fresh_object:false,original:proof});
const oldtyped={};for(const[k,item]of Object.entries(row.old_type_evidence))oldtyped[k]=member(l+".old_type."+k,item);
const oa=JSON.parse(oldtyped.receipt);C(l+".old_type_record",oa,qold.imported_type_audit);K(l+".old_type_status",oa,{status:"REJECTED",exit_code:1,source:historical.old_driver});
for(const k of["stdout","stderr"])K(l+".old_"+k,P(oldtyped[k]),oa[k]);C(l+".old_stderr",oldtyped.stderr,"");
const q=JSON.parse(member(l+".qualification",row.qualification_member));
C(l+".new_qualification_pin",row.qualification_member.pin,row.qualified_receipt);C(l+".batch_qualification",q,b.quarantined_object_qualification);C(l+".cache_qualification",q,cache.quarantined_object_qualification);
K(l+".new_qualification",q,{status:"PASS",ready:true,source:row.source,object:row.object,original_qualified_receipt:qold,corrected_imported_type_audit:audit,historical_qualification_overwritten:false,original_proof_recompilations:0,proof_source_compiler_invocations:0,provider_source_compiler_invocations:0,original_endpoint_requests:0});
}else{
K(l+".original",row,{kind:"ORIGINAL_GUARD6_FRESH_OBJECT",index:2,original_target:m.build_order[2]});
C(l+".qualified_batch",qold,b.results[1]);K(l+".qualified",qold,{status:"PASS",usable_fresh_object:true,original:proof,imported_type_audit:audit});
C(l+".qualified_pin",row.evidence.qualified_receipt.pin,row.qualified_receipt);C(l+".driver",row.type_descriptor,m.new_source_public_type_audits[2]);
C(l+".cache_object",cache.verified_new_guard_objects[0],{module:row.module,fresh:{index:2,source:row.source,object:row.object,origin:"ORIGINAL_GUARD6_SOURCE_BUILD"}});
}
const imports=raw.source.split(/\r?\n/).filter(x=>/^import\s/.test(x)).flatMap(x=>x.replace(/^import\s+/,"").trim().split(/\s+/));
C(l+".literal_imports",imports,row.imports);C(l+".target_imports",imports,row.original_target.imports);
B(l+".ready_imports",imports.every(x=>ready.has(x)||["Lean","Std","Init"].some(v=>x===v||x.startsWith(v+"."))));B(l+".new_module",!ready.has(row.module));ready.add(row.module);
}
C("ready.final_count",ready.size,19);C("ready.added_bytes",d.rows.reduce((n,r)=>n+r.object.bytes,0),2135976);
C("ready.final_bytes",cache.restored_rows.reduce((n,r)=>n+r.object.bytes,0)+d.rows.reduce((n,r)=>n+r.object.bytes,0),25480592);
C("counts.added_audits",d.rows.reduce((n,r)=>n+r.audits.length,0),d.counts.added_source_audits);C("counts.added_types",d.rows.reduce((n,r)=>n+r.imported_public_type_count,0),d.counts.added_public_types);
C("counts.final_audits",d.counts.prior_source_audits+d.counts.added_source_audits,254);C("counts.final_types",d.counts.prior_public_types+d.counts.added_public_types,156);
const s=p.current_helper.raw;
for(const lit of ['dest.open("xb")','dest.chmod(0o444)','not dest.exists()','No ready object replaced','os.fsync(f.fileno())','Original rejected type stdout','historical_qualification_overwritten','RESTORED_GUARD6_CACHE.json','return ready,restored'])B("body_boundary."+lit,s.includes(lit));
B("body.no_execution_call",!/\b(?:invoke|audit_imported_types|subprocess|Popen|urlopen|requests|exec|eval)\s*\(/.test(s));
B("body.no_retry",!/\b(?:retry|sleep)\s*\(/.test(s));
return {schema:"P196_FRONTIER_GUARD7_RESTORATION_STATIC_CHECKS_V1",status:"STATIC_TEXT_AND_AUTHENTICATED_RECORD_COMPARISONS_ONLY",subject:p.current_helper.pin,descriptor:p.descriptor.pin,checks:out,counts:{comparisons:out.length,findings:out.filter(x=>!x.pass).length},findings:out.filter(x=>!x.pass),executed_source:false,binary_fetches:0,original_endpoint_requests:0};
}
function reviewGuard7ControlCore(p,H,fn){
const E=H.equal,P=H.textPin,out=[],used=new Set();
const C=(label,a,b)=>{const pass=E(a,b);out.push({label,pass,...(pass?{}:{actual:a,expected:b})});},B=(label,x)=>C(label,!!x,true);
const core=x=>({git_blob:x.git_blob,bytes:x.bytes,sha256:x.sha256}),J=x=>JSON.parse(x.raw);
const W=key=>{const w=p[key];used.add(w.pin.git_blob);C("pin."+key,P(w.raw),core(w.pin));return w;};
const c=W("controller"),iv=J(W("controller_inverse")),a=J(W("authority")),m=J(W("manifest")),s=J(W("selection")),w=W("workflow"),wi=J(W("workflow_inverse")),it=J(W("interface")),tm=J(W("template"));
const old=iv.complete_before,cur=c.raw;
C("controller.prior",P(old),iv.prior);C("controller.before_identity",iv.prior.git_blob,"a7278658b43fa76eda2a94d2381590c0da2ddda3");
C("controller.after",iv.complete_after,cur);C("controller.current_pin",iv.current,c.pin);
const apply=(raw,ops,label)=>{for(const[i,o]of ops.entries()){C(label+"."+i+".removed",raw.slice(o.offset_utf16,o.offset_utf16+o.remove.length),o.remove);raw=raw.slice(0,o.offset_utf16)+o.insert+raw.slice(o.offset_utf16+o.remove.length);}return raw;};
C("controller.forward",apply(old,iv.sequential_operations,"controller.forward"),cur);
C("controller.reverse",apply(cur,iv.reverse_operations,"controller.reverse"),old);
C("controller.operation_count",iv.sequential_operations.length,5);
C("controller.retained_count",iv.retained_function_names.length,24);C("controller.reported_retained",iv.retained_function_count,24);
const oldnames=Array.from(old.matchAll(/^def (\w+)\(/gm)).map(x=>x[1]),names=Array.from(cur.matchAll(/^def (\w+)\(/gm)).map(x=>x[1]);
C("controller.names_added",names.filter(x=>!oldnames.includes(x)),["restore_original_guard6_passes"]);
C("controller.names_removed",oldnames.filter(x=>!names.includes(x)),[]);
C("controller.changed_function_names",oldnames.filter(x=>fn(old,x,0)!==fn(cur,x,0)),["activation_guard","validate_inputs","main"]);
for(const name of iv.retained_function_names)C("retained_function."+name,fn(cur,name,0),fn(old,name,0));
C("activation.only_generation_filename",fn(cur,"activation_guard",0),fn(old,"activation_guard",0).replaceAll("original-guard6-ACTIVATE.json","original-guard7-ACTIVATE.json"));
C("restoration.embedded_source",fn(cur,"restore_original_guard6_passes",0).trimEnd()+"\n",p.helper.raw);
C("restoration.helper_pin",iv.current_restoration_helper,p.helper.pin);
const tail=x=>x.slice(x.lastIndexOf("\nif __name__")+1);
C("entry_tail.literal",tail(cur),tail(old));C("entry_tail.pin",P(tail(cur)),iv.retained_entry_tail);
const assignment=(text,name)=>{const x=text.match(new RegExp("^"+name+"=(.*)$","m"));return x?JSON.parse(x[1]):null;};
C("controller.disabled_status",assignment(cur,"PLAN_STATUS"),"DISABLED_PENDING_ROOT_FREEZE");
C("controller.authority_binding",assignment(cur,"AUTHORITY_PIN"),p.authority.pin);C("controller.manifest_binding",assignment(cur,"MANIFEST_PIN"),p.manifest.pin);
C("controller.task",assignment(cur,"TASK"),"root494839-original-guard7");
C("controller.workflow_path",assignment(cur,"WORKFLOW_PATH"),it.paths.workflow);C("controller.checkpoint_path",assignment(cur,"CHECKPOINT_ROOT"),it.paths.controller.replace(/\/CONTROLLER\.py$/,""));
const main=fn(cur,"main",0),val=fn(cur,"validate_inputs",0);
const restores=Array.from(main.matchAll(/\b(restore_original_guard\w*)\(/g)).map(x=>x[1]);
C("main.restoration_order",restores,["restore_original_guard1","restore_original_guard2_passes","restore_original_guard3_passes","restore_original_guard4_passes","restore_original_guard6_passes"]);
B("main.old_quarantine_not_invoked",!main.includes("restore_original_guard5_quarantine("));
C("main.subject_invoke_calls",(main.match(/invoke_original_guard\(/g)||[]).length,1);
C("main.new_type_audit_calls",(main.match(/import_type_audit\(/g)||[]).length,1);
B("main.validate_before_restore",main.indexOf("validate_inputs(a)")<main.indexOf("restore_original_guard1"));
B("main.restore_before_runtime",main.indexOf("restore_original_guard6_passes")<main.indexOf("install_runtime(m)"));
B("main.blockers_before_entry",main.indexOf("if blockers:")<main.indexOf("receipt=invoke_original_guard"));
B("main.failed_imported_object_removed",main.includes('final["status"]="IMPORT_TYPE_AUDIT_REJECTED";dest.unlink()'));
B("main.readiness_after_type_pass",main.indexOf('if final["status"]=="PASS":')>main.indexOf('if audit["status"]!="PASS":'));
for(const lit of ['"restored_provider_compiler_invocations":0','"prior_passed_type_audit_reexecutions":0','"prior_guard6_public_type_audit_compiler_invocations":0','"historical_registry_or_ledger_writes":0','"automatic_retry_allowed":False'])B("main.zero_boundary."+lit,main.includes(lit));
B("main.return_requires_all_pass",main.includes('return 0 if len(results)==m["counts"]["new_guard_sources"] and all(r["usable_fresh_object"] for r in results) else 1'));
for(const lit of ['not set(ids).intersection(entered)','not set(ids).intersection(consumed)','len(set(ids))==8','len(types["core"]["rows"])==19','"No accepted or consumed proof reentry"'])B("validate.boundary."+lit,val.includes(lit));
C("workflow.before_pin",P(wi.complete_before),wi.prior);C("workflow.after_pin",P(wi.complete_after),wi.current);C("workflow.current",wi.complete_after,w.raw);
const wl0=wi.complete_before.split("\n"),wl1=w.raw.split("\n");C("workflow.line_count",wl0.length,wl1.length);
const diffs=wl0.map((v,i)=>({i,before:v,after:wl1[i]})).filter(x=>x.before!==x.after);
C("workflow.changed_lines",diffs.map(x=>x.i+1),[1,6,11,26,27,42,61,62,65,68,73,74]);
for(const d of diffs){if(d.i===0||d.i===64)continue;if(d.i===25)C("workflow.controller_pin",assignment(wl1[d.i].trim(),"CONTROLLER_PIN"),c.pin);else C("workflow.generation_line."+d.i,d.after,d.before.replaceAll("guard6","guard7"));}
for(const lit of ["contents: read","actions: read","cancel-in-progress: false","github.run_attempt == 1",'nxt.remove_header("Authorization")','assert identity(raw)==CONTROLLER_PIN','if: always()','uses: actions/upload-artifact@v4','if-no-files-found: error'])B("workflow.boundary."+lit,w.raw.includes(lit));
B("workflow.no_checkout",!w.raw.includes("actions/checkout"));B("workflow.no_write_permission",!/\b(?:contents|actions):\s*write/.test(w.raw));
for(const key of ["controller","authority","manifest","selection","workflow"])C("interface.pin."+key,it.pins[key],p[key].pin);
C("interface.template",it.activation_template,p.template.pin);C("interface.counts",it.counts,m.counts);C("interface.limits",it.limits,m.limits);
for(const key of ["controller","authority","manifest","selection","workflow"])C("template."+key,tm[key],p[key].pin);
C("template.disabled",tm.status,"DISABLED_PENDING_ROOT_ACTIVATION");C("template.stage_slot",tm.stage_commit,"ROOT_SUPPLIES_EXACT_PREPARED_STAGE_COMMIT");C("template.no_retry",tm.automatic_retry_allowed,false);
const fz=J(W("freeze_inverse")),fa=W("frozen_authority"),fc=W("frozen_controller"),fw=W("frozen_workflow");
C("freeze.fields",fz.changes,5);C("freeze.no_other_fields",fz.other_fields_changed,false);C("freeze.no_source_entry",fz.source_invocations,0);
for(const key of ["authority","controller","workflow"]){C("freeze."+key+".before",fz[key].before,p[key].raw);C("freeze."+key+".after",fz[key].after,p["frozen_"+key].raw);C("freeze."+key+".prior",fz[key].prior,p[key].pin);C("freeze."+key+".current",fz[key].current,p["frozen_"+key].pin);}
const ap=JSON.parse(p.authority.raw);ap.status="ROOT_FROZEN_ORIGINAL_GUARD_FRESH_CACHE";ap.execution_authorized=true;
C("freeze.authority.two_fields",JSON.stringify(ap,null,2)+"\n",fa.raw);
const cp=cur.replace(/^PLAN_STATUS=.*$/m,'PLAN_STATUS="ROOT_FROZEN_ORIGINAL_GUARD_FRESH_CACHE"').replace(/^AUTHORITY_PIN=.*$/m,"AUTHORITY_PIN="+JSON.stringify(fa.pin));
C("freeze.controller.two_assignments",cp,fc.raw);
const wp=w.raw.replace(/^(\s*)CONTROLLER_PIN=.*$/m,(_,indent)=>indent+"CONTROLLER_PIN="+JSON.stringify(fc.pin));
C("freeze.workflow.one_pin",wp,fw.raw);
C("freeze.manifest",fz.manifest,p.manifest.pin);C("freeze.selection",fz.selection,p.selection.pin);
for(const name of names)C("freeze.function."+name,fn(fc.raw,name,0),fn(cur,name,0));
C("freeze.workflow_pin",assignment(fw.raw.match(/^\s*CONTROLLER_PIN=.*$/m)[0].trim(),"CONTROLLER_PIN"),fc.pin);
return {schema:"P196_FRONTIER_GUARD7_CONTROL_CORE_STATIC_CHECKS_V1",counts:{comparisons:out.length,findings:out.filter(x=>!x.pass).length},checks:out,findings:out.filter(x=>!x.pass),used_text_pins:[...used],source_execution:false,controller_execution:false};
}
function reviewGuard7Intake(p,H){
const out=[],used=new Set(),E=H.equal,P=H.textPin;
const C=(label,a,b)=>{const pass=E(a,b);out.push({label,pass,...(pass?{}:{actual:a,expected:b})});},B=(label,x)=>C(label,!!x,true);
const K=(label,a,b)=>{for(const[k,v]of Object.entries(b))C(label+"."+k,a?.[k],v);};
const core=x=>({git_blob:x.git_blob,bytes:x.bytes,sha256:x.sha256});
const W=pin=>{const w=p.bag[pin.git_blob];if(!w)throw Error("Missing required text "+pin.git_blob);if(!used.has(pin.git_blob)){C("text_identity."+pin.git_blob,P(w.raw),core(pin));used.add(pin.git_blob);}return w;},J=pin=>JSON.parse(W(pin).raw);
const m=J(p.manifest.pin),a=J(p.authority.pin),s=J(p.selection.pin),types=J(p.type_packet.pin),bundle=J(p.source_bundle.pin),dp=J(p.five_driver_packet.pin),deps=J(p.dependency_bindings.pin);
K("manifest",m,{schema:"P196_ORIGINAL_GUARD7_FOLLOWUP_MANIFEST_V1",task:"root494839-original-guard7",result_scope:"ACTUAL_LEAN_SOURCE_BUILD_ORDERED_AXIOMS_AND_IMPORTED_PUBLIC_TYPES"});
for(const k of ["task","result_scope","limits","selection","counts","historical_dependency_authority","current_consumption_context","restoration","guard2_restoration","guard3_restoration","guard4_restoration","guard5_quarantine","guard6_restoration","source_reviews","current_dependency_bindings"])C("authority_equal."+k,a[k],m[k]);
K("authority",a,{status:"DISABLED_PENDING_ROOT_FREEZE",execution_authorized:false,dependency_cache_rebuild_authorized:false,source_invocations_per_identity_in_this_run:1,prior_fresh_objects_copied:19,restored_provider_compiler_invocations:0,historical_objects_copied:0,historical_registry_or_ledger_writes:0,automatic_retry_allowed:false,separate_official_object_checker:false,prior_imported_type_audit_reexecutions:0,quarantined_original_objects_copied:0,quarantined_proof_source_recompilations:0,quarantined_imported_type_audit_invocations_max:0});
C("all_source_peers",a.source_reviews.all_selected_source_peers_closed,true);
C("selection.schema",s.schema,"P196_ORIGINAL_GUARD7_FOLLOWUP_SELECTION_V1");
for(const k of ["build_order","counts","limits","restoration","guard2_restoration","guard3_restoration","guard4_restoration","guard5_quarantine","guard6_restoration","source_bundle","public_types","source_reviews","current_dependency_bindings"])C("selection_equal."+k,s[k],m[k]);
C("limits",m.limits,{timeout_seconds:1200,address_space_bytes:6442450944,jobs:1});
const history=J(m.historical_dependency_authority),ledger=J(m.current_consumption_context);
K("history",history,{status:"ALL_47_TRANSITIVE_NONSTD_PROVIDER_PAIRS_MATCH_PREVIOUS_ACCEPTANCE",count:47,provider_native_calls:0});C("history.records",history.records.length,47);
C("ledger.count",ledger.count,803);C("ledger.length",ledger.consumed_source_ids.length,803);C("ledger.unique",new Set(ledger.consumed_source_ids).size,803);
const keys=["restoration","guard2_restoration","guard3_restoration","guard4_restoration","guard5_quarantine","guard6_restoration"];
const r=keys.map(k=>J(m[k])),prior=r.map(x=>J(x.original_manifest)),batch=r.map(x=>J(x.batch));
for(let i=0;i<r.length;i++){C("historical."+i+".runtime",prior[i].runtime,m.runtime);C("historical."+i+".limits",prior[i].limits,m.limits);
 C("historical."+i+".manifest",batch[i].manifest,r[i].original_manifest);C("historical."+i+".selection",batch[i].selection,r[i].original_selection);
 for(let j=0;j<i;j++)if(keys[j]!=="guard5_quarantine"||i===5)C("historical."+i+"."+keys[j],prior[i][keys[j]],m[keys[j]]);
}
const runs=[52932851288,52936714817,52939475273,52943525384,52946897886,52950585732];
const heads=["56565d7b06b2dcefe605af6047f0139a7272a8fd","c0bf360d6f944af9b646794a78ab0c9a099430eb","1b8dd7f25b463b8a494349ea2b124aa01b0043f0","90d5ae85278419e111c7b13d47525efda33b7fd3","1bb553c81dea605e3dc2f742686402beac5ced6a","23cd20bbd3dcdf12aac0819b7d9ea3b81c5451b5"];
const indices=[[0,1,2,3,4,5,6,7],[0,1,2,3],[0,1,2,4,5],[0,1,2,3,4,6],[0,3],[0,2,3]];
const statuses=[["PASS","PASS","PASS","PASS","PASS","PASS","PASS","REJECTED"],["PASS","PASS","REJECTED","REJECTED"],["PASS","PASS","REJECTED","PASS","REJECTED"],["PASS","PASS","PASS","REJECTED","PASS","PASS"],["IMPORT_TYPE_AUDIT_REJECTED","REJECTED"],["REJECTED","PASS","REJECTED"]];
for(let i=0;i<6;i++){K("batch."+i,batch[i],{run_id:runs[i],head:heads[i],attempt:1});C("batch."+i+".indices",batch[i].results.map(x=>x.index),indices[i]);C("batch."+i+".statuses",batch[i].results.map(x=>x.status),statuses[i]);}
const noentry=[null,[4,5,6,7],[3],[5,7],[1,2],[1]];
for(let i=1;i<6;i++){C("batch."+i+".uninvoked",batch[i].uninvoked.map(x=>x.index),noentry[i]);for(const x of batch[i].uninvoked)K("batch."+i+".uninvoked."+x.index,x,{status:"EXPLICIT_UNINVOKED",compiler_invocations:0});}
for(const[i,expected]of [[1,{source_compiler_invocations:4,dependency_cache_compiler_invocations:2,new_guard_source_compiler_invocations:2,prior_fresh_objects_copied:7,restored_provider_compiler_invocations:0,imported_type_audit_compiler_invocations:1}],[2,{source_compiler_invocations:5,new_guard_source_compiler_invocations:5,dependency_cache_compiler_invocations:0,restored_provider_compiler_invocations:0,prior_fresh_objects_copied:9,imported_type_audit_compiler_invocations:3}],[3,{source_compiler_invocations:6,new_guard_source_compiler_invocations:6,dependency_cache_compiler_invocations:0,restored_provider_compiler_invocations:0,prior_fresh_objects_copied:12,imported_type_audit_compiler_invocations:5}]])K("batch_counts."+i,batch[i],expected);
C("guard2.prior_audit",batch[1].imported_type_audit_results,[r[1].prior_core_type_audit.receipt]);K("guard2.type_receipt",r[1].prior_core_type_audit.receipt,{status:"PASS",public_type_count:19});
for(const i of [2,3])C("prior_public_type_receipts."+i,batch[i].imported_type_audit_results,r[i].prior_public_type_audits.map(x=>x.receipt));
K("guard6.qualification",batch[5].quarantined_object_qualification,{status:"PASS",ready:true});
C("guard6.quarantine_descriptor",r[5].historical_guard5_quarantine,m.guard5_quarantine);
const entered=new Set(batch.flatMap(x=>x.results.map(r=>r.source.git_blob))),ids=m.build_order.map(x=>x.source.git_blob);
C("selected.count",m.build_order.length,8);C("selected.unique_ids",new Set(ids).size,8);C("selected.unique_modules",new Set(m.build_order.map(x=>x.module)).size,8);
C("authority.ids",a.source_ids,ids);C("authority.new_ids",a.new_guard_source_ids,ids);C("authority.provider_ids",a.dependency_cache_source_ids,[]);
B("selected.absent_consumed",ids.every(x=>!entered.has(x)&&!ledger.consumed_source_ids.includes(x)));
B("selected.absent_accepted_guard6",ids.every(x=>!r[5].rows.some(y=>y.source.git_blob===x)));
const expectedCounts={restored_fresh_objects:19,restored_object_bytes:25480592,restored_original_ordered_axioms:254,prior_core_public_types:19,prior_guard3_public_types:39,prior_guard4_public_types:65,prior_guard6_public_types:33,prior_imported_public_types:156,quarantined_original_objects:0,quarantined_imported_type_audits_max:0,quarantined_proof_source_recompilations:0,dependency_cache_sources:0,new_guard_sources:8,source_processes_max:8,dependency_ordered_axioms:0,new_guard_ordered_axioms:58,total_source_ordered_axioms:58,source_bytes:59711,imported_type_audits_max:8,core_public_types:0,new_public_types:82};
C("counts.full",m.counts,expectedCounts);
C("counts.source_bytes",m.build_order.reduce((n,x)=>n+x.source.bytes,0),59711);C("counts.audits",m.build_order.reduce((n,x)=>n+x.audits.length,0),58);
C("bundle.schema",bundle.schema,"P196_ORIGINAL_GUARD7_EXACT_SOURCE_BUNDLE_V1");C("bundle.count",bundle.rows.length,8);C("bundle.bytes",bundle.source_byte_total,59711);
const providers=[...r[0].rows,...r[1].rows,...r[2].rows,...r[3].rows,...r[5].rows],seen=new Set(providers.map(x=>x.module));
C("provider.count",providers.length,19);C("provider.unique_modules",seen.size,19);
C("provider.total_bytes",providers.reduce((n,x)=>n+x.object.bytes,0),25480592);
const wantedProviderLists=[prior[0].build_order.slice(0,7),prior[1].build_order.slice(0,2),[0,1,4].map(i=>prior[2].build_order[i]),[0,1,2,4,6].map(i=>prior[3].build_order[i])];
for(let i=0;i<4;i++)C("provider.historical_order."+i,r[i].rows.map(x=>x.module),wantedProviderLists[i].map(x=>x.module));
C("current_dependencies.provider_count",deps.providers.length,19);for(let i=0;i<19;i++)K("provider.overlay."+i,deps.providers[i],{module:providers[i].module,source:providers[i].source,object:providers[i].object,status:"PASS_COPIED_NO_REENTRY"});
C("current_dependencies.selected",deps.selected,m.build_order.map(x=>({module:x.module,source:x.source,imports:x.imports,author_api:x.author_api,independent_peer:x.independent_peer})));
C("current_dependencies.edges",deps.selected_import_edges,m.build_order.flatMap(x=>x.imports.map(y=>({module:x.module,import:y}))));
for(const[i,t]of m.build_order.entries()){
const l="target."+i,raw=W(t.source).raw;
K(l,t,{index:i,new_subject_index:i,role:"new_guard_source",relative_source:t.module.replaceAll(".","/")+".lean"});
const imports=raw.split(/\r?\n/).filter(x=>x.startsWith("import ")).flatMap(x=>x.slice(7).trim().split(/\s+/));
C(l+".literal_imports",imports,t.imports);B(l+".topology",imports.every(x=>seen.has(x)||["Std","Lean"].includes(x)));
C(l+".options",raw.split(/\r?\n/).filter(x=>x.startsWith("set_option ")),t.options);
C(l+".literal_audits",raw.split(/\r?\n/).filter(x=>x.startsWith("#print axioms ")),t.literal_ordered_audits);
K(l+".bundle",bundle.rows[i],{module:t.module,source:t.source,role:t.role,full_source:raw});
B(l+".proof_bypass_absent",!/\b(?:sorry|admit|native_decide|unsafe)\b|^\s*axiom\b/m.test(raw));
const api=J(t.author_api),peer=J(t.independent_peer),binding=t.source_authority_binding;
const at=(o,path)=>path.reduce((x,k)=>x[k],o);
C(l+".api_source",at(api,binding.api_source_path),t.source);C(l+".peer_source",at(peer,binding.peer_source_path),t.source);C(l+".peer_status",peer.status,binding.peer_status);
C(l+".review_map",m.source_reviews.subjects[i],{module:t.module,source:t.source,author_api:t.author_api,independent_peer:t.independent_peer,source_authority_binding:binding});
if(i<3){const oi=[0,1,3][i],previous=prior[5].build_order[oi];
K(l+".historical",t,{original_guard6_index:oi,historical_guard6_descriptor:previous,original_guard6_source:previous.source,imports:previous.imports,options:previous.options,audits:previous.audits,literal_ordered_audits:previous.literal_ordered_audits,public_type_audit:previous.public_type_audit});
if(i===1){const no=batch[5].uninvoked.find(x=>x.index===oi);K(l+".noentry",t,{source:previous.source,original_guard6_disposition:"EXPLICIT_UNINVOKED",status:"UNCHANGED_EXPLICIT_UNINVOKED",partition:"guard6_explicit_uninvoked"});K(l+".original_noentry",no,{source:t.source,module:t.module,compiler_invocations:0});}
else{
const result=batch[5].results.find(x=>x.index===oi),inverse=J(t.measured_repair.inverse),original=W(previous.source).raw;
K(l+".failure",result,{source:previous.source,status:"REJECTED"});
K(l+".fresh_repair",t,{original_guard6_disposition:"REJECTED",status:"FRESH_MEASURED_REPAIR_UNCOMPILED",partition:"measured_guard6_repair"});
C(l+".original_receipt",J(t.measured_repair.original_receipt),result.original);
if(i===0){K(l+".inverse",inverse,{before:previous.source,after:t.source,complete_before:original,complete_after:raw,original_stdout:t.measured_repair.original_stdout});}
else K(l+".inverse",inverse,{prior:previous.source,current:t.source});
C(l+".inverse_operation_count",inverse.operations.length,4);C(l+".declared_operation_count",t.measured_repair.operations,4);
let revised=original;
for(const[j,op]of inverse.operations.entries()){const before=i===0?op.before:op.remove,after=i===0?op.after:op.insert,offset=op.offset_utf16;C(l+".operation."+j+".before",revised.slice(offset,offset+before.length),before);revised=revised.slice(0,offset)+after+revised.slice(offset+before.length);}
C(l+".whole_repair",revised,raw);
}}
else K(l+".new_scope",t,{status:"FRESH_NEW_SOURCE_UNCOMPILED",partition:"new_odd_collar_source"});
seen.add(t.module);
}
C("types.schema",types.schema,"P196_ORIGINAL_GUARD7_PUBLIC_TYPE_CONTRACTS_V1");
C("types.core",types.core.rows.length,19);C("types.old_guard3",types.prior_guard3_passed_modules.map(x=>x.rows.length),[15,18,6]);C("types.old_guard4",types.prior_guard4_passed_modules.map(x=>x.rows.length),[18,9,10,16,12]);C("types.old_guard6",types.prior_guard6_passed_modules.map(x=>x.rows.length),[27,6]);C("types.new_counts",types.new_modules.map(x=>x.rows.length),[24,2,28,3,6,11,6,2]);
C("types.drivers",types.drivers,m.new_source_public_type_audits);
C("types.prior_core_receipt",m.prior_core_public_type_audit,r[1].prior_core_type_audit);
C("types.prior_guard3_receipts",m.prior_guard3_public_type_audits,r[2].prior_public_type_audits);C("types.prior_guard4_receipts",m.prior_guard4_public_type_audits,r[3].prior_public_type_audits);
C("types.prior_guard6_receipts",m.prior_guard6_public_type_audits.map(x=>x.receipt),batch[5].imported_type_audit_results);
C("types.module_dictionary",m.public_type_audits_by_module,Object.fromEntries(m.build_order.map((x,i)=>[x.module,m.new_source_public_type_audits[i]])));
const oldTypes=J(prior[5].public_types);
for(const key of ["core","prior_guard3_passed_modules","prior_guard4_passed_modules"])C("types.old_literal."+key,types[key],oldTypes[key]);
C("types.old_nfa",types.prior_guard6_passed_modules[0],oldTypes.quarantined_module);
C("types.old_collar",types.prior_guard6_passed_modules[1],oldTypes.new_modules[2]);
for(const[i,d]of m.new_source_public_type_audits.entries()){
const target=m.build_order[i],rows=types.new_modules[i].rows,raw=W(d.source).raw,source=W(target.source).raw,l="driver."+i;
K(l+".module",types.new_modules[i],{module:target.module,source:target.source});
C(l+".target_descriptor",d,target.public_type_audit);C(l+".axiom_names",d.audits,target.audits);C(l+".type_count",d.public_type_count,rows.length);
C(l+".literal_import",[...raw.matchAll(/^import (.+)$/gm)].map(x=>x[1]),[target.module]);
C(l+".literal_audits",raw.split(/\r?\n/).filter(x=>x.startsWith("#print axioms ")),d.audits.map(x=>"#print axioms "+x));
C(l+".example_count",(raw.match(/^example\b/gm)||[]).length,rows.length);C(l+".unique_types",new Set(rows.map(x=>x.name)).size,rows.length);
B(l+".no_bypass",!/\b(?:sorry|admit|native_decide|unsafe)\b|^\s*(?:axiom|#eval)\b/m.test(raw));
for(const[j,row]of rows.entries()){B(l+".type."+j+".header_literal",source.includes(row.full_type));B(l+".type."+j+".example_literal",raw.includes(row.example.trimEnd()));B(l+".type."+j+".qualified_reference",row.example.includes("@"+row.name));}
if(i<3){const oi=[0,1,3][i],old=oldTypes.new_modules[oi];
C(l+".old_types_names",rows.map(x=>x.name),old.rows.map(x=>x.name));
C(l+".old_types_headers",rows.map(x=>x.full_type),old.rows.map(x=>x.full_type));
C(l+".old_types_examples",rows.map(x=>x.example),old.rows.map(x=>x.example));}
else{
const fresh=dp.drivers[i-3];C(l+".author_module",fresh.module,target.module);C(l+".author_source",fresh.source,target.source);C(l+".author_pin",fresh.driver_pin,d.source);C(l+".author_text",fresh.driver_text,raw);
C(l+".author_count",fresh.public_type_count,rows.length);C(l+".author_audits",fresh.ordered_audit_names,target.audits);
C(l+".author_headers",fresh.source_headers.map(x=>({name:x.name,full_type:x.source_header,expected_type:x.explicit_type,example:x.example})),rows);
B(l+".noncomputable_scope",raw.includes("noncomputable section\n"));
const sourceNames=Array.from(source.matchAll(/^(?:(?:noncomputable|protected)\s+)?(?:def|abbrev|theorem|lemma|structure)\s+([^\s(:]+)/gm)).map(x=>x[1]);
C(l+".complete_named_public_declarations",sourceNames,fresh.source_headers.map(x=>x.name.split(".").at(-1)));
}}
C("five_driver.count",dp.drivers.length,5);C("five_driver.types",dp.drivers.reduce((n,x)=>n+x.public_type_count,0),28);
C("five_driver.audits",dp.drivers.reduce((n,x)=>n+x.ordered_audit_names.length,0),21);
C("five_driver.bytes",dp.drivers.reduce((n,x)=>n+x.driver_pin.bytes,0),15039);
C("prior.total_types",types.core.rows.length+types.prior_guard3_passed_modules.reduce((n,x)=>n+x.rows.length,0)+types.prior_guard4_passed_modules.reduce((n,x)=>n+x.rows.length,0)+types.prior_guard6_passed_modules.reduce((n,x)=>n+x.rows.length,0),156);
C("current.total_types",types.new_modules.reduce((n,x)=>n+x.rows.length,0),82);
return {schema:"P196_FRONTIER_GUARD7_INTAKE_STATIC_CHECKS_V1",counts:{comparisons:out.length,findings:out.filter(x=>!x.pass).length},checks:out,findings:out.filter(x=>!x.pass),used_text_pins:[...used],source_execution:false,controller_execution:false};
}
function reviewGuard7PacketMap(p,H,fn){
const E=H.equal,P=H.textPin,out=[],used=new Set(),C=(label,a,b)=>{const pass=E(a,b);out.push({label,pass,...(pass?{}:{actual:a,expected:b})});},B=(label,x)=>C(label,!!x,true),K=(label,a,b)=>{for(const[k,v]of Object.entries(b))C(label+"."+k,a?.[k],v);};
const W=pin=>{const w=p.bag[pin.git_blob];if(!w)throw Error("Missing text "+pin.git_blob);if(!used.has(pin.git_blob)){C("pin."+pin.git_blob,P(w.raw),pin);used.add(pin.git_blob);}return w;},J=pin=>JSON.parse(W(pin).raw);
const api=J(p.author_api.pin),index=J(p.author_index.pin),map=J(p.author_map.pin),append=J(p.author_append.pin),handoff=J(p.author_handoff.pin),m=J(p.manifest.pin),it=J(p.interface.pin),iv=J(p.controller_inverse.pin),desc=J(p.descriptor.pin);
K("index",index,{api:p.author_api.pin,controller:p.controller.pin,root_frozen_controller:p.frozen_controller.pin,manifest:p.manifest.pin,selection:p.selection.pin,root_frozen_authority:p.frozen_authority.pin,root_frozen_workflow:p.frozen_workflow.pin,interface:p.interface.pin,disabled_activation_template:p.template.pin,controller_inverse:p.controller_inverse.pin,root_freeze_inverse:p.freeze_inverse.pin,counts:m.counts,source_execution:false,control_execution:false,activation_owner:"Root"});
K("api_scope",api,{subject_scope:m.counts,limits:m.limits,source_review_authority:m.source_reviews,source_execution:false,controller_execution:false,provider_execution:false,ref_action:false});
K("api_controller",api.controller,{author:p.controller.pin,root_frozen:p.frozen_controller.pin,whole_controller_inverse:p.controller_inverse.pin,root_freeze_inverse:p.freeze_inverse.pin,parent:iv.prior,retained_function_count:24,added_function_count:1,current_function_count:28,whole_tail:iv.retained_entry_tail});
C("api_functions.count",api.controller.function_contracts.length,28);
for(const f of api.controller.function_contracts){
 C("api_function."+f.name+".current",P(fn(p.controller.raw,f.name,0).trimEnd()+"\n"),f.current_body);
 if(f.prior_body)C("api_function."+f.name+".parent",P(fn(iv.complete_before,f.name,0).trimEnd()+"\n"),f.prior_body);
 if(iv.retained_function_names.includes(f.name)){C("api_function."+f.name+".status",f.status,"LITERAL_PARENT_BODY");C("api_function."+f.name+".literal",f.prior_body,f.current_body);}
}
K("api_data",api.data,{manifest:p.manifest.pin,selection:p.selection.pin,author_authority:p.authority.pin,root_frozen_authority:p.frozen_authority.pin,source_bundle:p.source_bundle.pin,public_types:p.type_packet.pin,current_dependency_bindings:p.dependency_bindings.pin});
K("api_transport",api.transport,{author_workflow:p.workflow.pin,root_frozen_workflow:p.frozen_workflow.pin,whole_workflow_inverse:p.workflow_inverse.pin,interface:p.interface.pin,disabled_activation_template:p.template.pin,checkout:false,prior17_restore_helpers:"LITERAL_PARENT_BYTES",new_two_restore_helper:p.helper.pin,new_two_descriptor:p.descriptor.pin});
C("api.subject_count",api.subjects.length,8);
for(const[i,x]of api.subjects.entries()){const copy={...x};delete copy.full_source;C("api.subject."+i+".descriptor",copy,m.build_order[i]);C("api.subject."+i+".whole_source",x.full_source,W(x.source).raw);}
const freeze=J(api.controller.root_freeze_binding);
K("freeze_binding",freeze,{root_whole_inverse:p.freeze_inverse.pin,interface:p.interface.pin,manifest:p.manifest.pin,selection:p.selection.pin,assignments:5,source_or_runtime_body_changes:0,activation_by_this_agent:false});
for(const k of ["controller","authority","workflow"]){C("freeze_binding.author."+k,freeze.author[k],p[k].pin);C("freeze_binding.frozen."+k,freeze.root_frozen[k],p["frozen_"+k].pin);}
K("api_original_evidence",api.original_guard6_evidence,{run:52950585732,job:163938975301,head:"23cd20bbd3dcdf12aac0819b7d9ea3b81c5451b5",batch:desc.batch,cache:desc.cache,inventory:desc.inventory,review:desc.root_custody_review,accepted_two:desc.root_acceptance});
K("handoff",handoff,{index:p.author_index.pin,api:p.author_api.pin,map:p.author_map.pin,interface:p.interface.pin,root_frozen_controller:p.frozen_controller.pin,root_frozen_authority:p.frozen_authority.pin,root_frozen_workflow:p.frozen_workflow.pin,manifest:p.manifest.pin,selection:p.selection.pin,source_execution:false,original_endpoint_requests:0,ref_action:false});
const authorChecks=J(api.author_static_validation.checks),authorReview=J(api.author_static_validation.review);
K("author_statistics",api.author_static_validation,{comparisons:722,findings:0,root_freeze_whole_artifacts_exact:3});
C("author_checks.reported_count",authorChecks.comparisons,722);C("author_checks.findings",authorChecks.findings,[]);C("author_checks.count",authorChecks.checks.length,722);
C("author_review.current_counts",authorReview.counts,m.counts);
K("map",map,{interface:p.interface.pin,api:p.author_api.pin,index:p.author_index.pin,counts:m.counts,entry_count:104,activation_file_included:false,root_stage_required:true,source_execution:false,ref_action:false});
C("append.base",append.base_map,p.author_map.pin);C("map.entries",map.entries.length,104);C("append.entries",append.entries.length,2);
const entries=[...map.entries,...append.entries],byPath=Object.fromEntries(entries.map(x=>[x.path,x]));
C("map.unique_paths",Object.keys(byPath).length,106);B("map.no_live_activation",!entries.some(x=>x.path===it.paths.activation));C("map.two_binary_carriers",entries.filter(x=>x.path.endsWith(".olean")).length,2);
const objectPins=new Map(desc.rows.map(x=>[x.object.git_blob,x.object]));
for(const e of entries){
 const pin={git_blob:e.sha,bytes:e.bytes,sha256:e.sha256};K("entry."+e.path,e,{mode:"100644",type:"blob"});
 if(e.path.endsWith(".olean"))C("entry.binary_original_custody."+e.path,pin,objectPins.get(e.sha));
 else C("entry.text_identity."+e.path,P(W(pin).raw),pin);
}
for(const key of ["controller","authority","manifest","selection","workflow"]){const row=byPath[it.paths[key]];C("stage_primary."+key,{git_blob:row.sha,bytes:row.bytes,sha256:row.sha256},p[["controller","authority","workflow"].includes(key)?"frozen_"+key:key].pin);}
for(const key of ["controller","authority","workflow"])B("disabled_author_copy."+key,entries.some(e=>e.sha===p[key].pin.git_blob&&e.path!==it.paths[key]));
for(const[i,t]of m.build_order.entries()){
 B("stage_source."+i,entries.some(e=>e.sha===t.source.git_blob&&e.path===map.root+"/sources/"+t.relative_source+".txt"));
 B("stage_type_driver."+i,entries.some(e=>e.sha===t.public_type_audit.source.git_blob));
}
return {schema:"P196_FRONTIER_GUARD7_PACKET_MAP_STATIC_CHECKS_V1",counts:{comparisons:out.length,findings:out.filter(x=>!x.pass).length},checks:out,findings:out.filter(x=>!x.pass),used_text_pins:[...used],binary_scope:"Original Root custody pins matched; no binary download or independent rehash",source_execution:false,controller_execution:false,original_endpoint_requests:0};
}
const extractIndependentFunction = (raw,name,indent)=>{const ls=raw.split("\n"),prefix=" ".repeat(indent),s=ls.findIndex(l=>l.startsWith(prefix+"def "+name+"("));if(s<0)return null;let e=s+1;while(e<ls.length&&(!ls[e]||ls[e].startsWith(prefix+" ")||ls[e].startsWith(prefix+"#")))e++;return ls.slice(s,e).join("\n");};
function reviewGuard7PinnedText(input, restorationInput){ const H={textPin,equal}; return {restoration:guard7RestorationReview(restorationInput,H),controller_and_freeze:reviewGuard7ControlCore(input,H,extractIndependentFunction),intake_and_types:reviewGuard7Intake(input,H),api_and_map:reviewGuard7PacketMap(input,H,extractIndependentFunction)}; }
