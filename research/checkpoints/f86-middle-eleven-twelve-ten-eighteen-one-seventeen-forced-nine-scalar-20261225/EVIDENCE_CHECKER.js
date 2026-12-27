function verifyForcedNineEvidence(files,H) {
 const checks=[];
 function need(id,pass){checks.push({id,pass:!!pass});if(!pass)throw Error(id);}
 function j(p){if(typeof files[p]!=="string")throw Error("missing:"+p);return JSON.parse(files[p]);}
 function same(a,b){return H.canon(a)===H.canon(b);}
 function pin(p,w){const g=H.fingerprint(files[p]);for(const k of ["bytes","sha256","git_blob_sha1"])need(p+":"+k,g[k]===w[k]);}
 const plan=j("CHECK_PLAN.json"),r=j("CURRENT_RESULT.json"),v=j("results/LEAN_VERIFICATION.json"),d=j("SOURCE_REPAIR.json");
 pin(plan.source,plan.source_pin);pin(plan.audit,plan.audit_pin);
 need("current-source",same(r.source,{path:plan.source,...plan.source_pin}));
 need("current-audit",same(r.audit,{path:plan.audit,...plan.audit_pin}));
 need("one-proof-delta",d.operations.length===1&&d.exact_inverse===true);
 const op=d.operations[0],src=files[plan.source];
 need("after-unique",src.split(op.after).length===2);
 const prior=src.replace(op.after,op.before),priorPin=H.fingerprint(prior);
 for(const k of ["bytes","sha256","git_blob_sha1"])need("exact-prior:"+k,priorPin[k]===d.baseline[k]);
 need("unchanged-public-type",src.includes(r.complete_literal_type)&&files[plan.audit].includes(r.complete_literal_type));
 need("no-placeholder",!/\b(sorry|admit|axiom)\b/.test(src));
 need("three-stages",v.stages.length===3);
 need("stage-order",same(v.stages.map(s=>s.stage),["compile","official_replay","literal_imported_audit"]));
 for(const s of v.stages){
   need(s.stage+":pass",s.returncode===0&&s.timeout===false);
   need(s.stage+":wall-bound",s.seconds<60);
   pin("results/"+s.log.path,s.log);
   pin("results/"+s.limit_receipt.path,s.limit_receipt);
   const m=j("results/"+s.limit_receipt.path);
   need(s.stage+":measured-exact",same(m,s.measured_limits));
   need(s.stage+":cpu",same(m.cpu_seconds,[60,60]));
   need(s.stage+":memory",same(m.address_space,[8589934592,8589934592]));
   need(s.stage+":stack",same(m.stack_bytes,[67108864,67108864]));
   need(s.stage+":one-cpu",m.cpus.length===1);
   need(s.stage+":wall-limit",m.parent_wall_seconds===60);
 }
 need("replay-empty",files["results/official_replay.log"]==="");
 need("input-after-exact",files["results/INPUTS_BEFORE.json"]===files["results/INPUTS_AFTER.json"]&&v.before_after_exact===true);
 need("exact-new-execution-counts",same(v.execution_counts,{compile:1,official_replay:1,literal_imported_audit:1,old_scalar_reruns:0,project_native:0,provider_originals:0}));
 need("accepted-message-format",v.payload_checks.every(x=>x.exact_axiom_message===true||x.empty_output===true));
 const expected="'"+plan.endpoint+"' depends on axioms: [propext, Classical.choice, Quot.sound]";
 for(const stage of ["compile","literal_imported_audit"])need(stage+":full-axiom-message",files["results/"+stage+".log"].replace(/\s+/g," ").trim()===expected);
 need("same-source-audit-pins",same(v.source,{bytes:plan.source_pin.bytes,sha256:plan.source_pin.sha256,git_blob_sha1:plan.source_pin.git_blob_sha1})&&same(v.audit,{bytes:plan.audit_pin.bytes,sha256:plan.audit_pin.sha256,git_blob_sha1:plan.audit_pin.git_blob_sha1}));
 need("object-binding",same(v.object,{bytes:r.object.bytes,sha256:r.object.sha256,git_blob_sha1:r.object.git_blob_sha1}));
 const failed=j("attempts/initial/LEAN_VERIFICATION.json");
 need("initial-failure-retained",failed.stages.length===1&&failed.stages[0].returncode===1&&failed.stages[0].timeout===false&&failed.object===null);
 need("initial-no-replay-audit",failed.execution_counts.official_replay===0&&failed.execution_counts.literal_imported_audit===0);
 pin("attempts/initial/compile.log",failed.stages[0].log);
 need("scope-only-scalar",r.original_boundary.full_original_endpoint_compiled===false&&r.no_current_project_admission===true);
 const ports=j("HISTORY_PORT_BINDING.json");
 for(const x of ports.parent_private_source_spans)pin(x.complete_body_path,x.pin);
 need("parent-remains-exact",r.original_boundary.full_parent_source_edited===false&&r.original_boundary.full_parent_audit_edited===false);
 return {schema:1,status:"PASS_CURRENT_SCALAR_EVIDENCE_BINDINGS",checked:checks.length,failed:checks.filter(x=>!x.pass).length,checks};
}
