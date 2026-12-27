function verifyOriginal18SixConsumerIndependent(input, U) {
"use strict";
const checks=[];
function ok(name,pass){checks.push({name,pass:pass===true});}
function eq(name,a,b){ok(name,U.equalLosslessValues(a,b));}
function pin(r){return {bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob??r.computed_git_blob??r.git_blob_sha1};}
function pins(o){return Object.fromEntries(Object.entries(o).map(([k,v])=>[k,pin(v)]));}
function body(ref){if(!input.pool[ref])throw Error("Missing complete body "+ref);return input.pool[ref].body;}
function ident(raw,encoding="utf-8"){return U.rawIdentity(encoding==="base64"?U.decodeCanonicalBase64(raw,U.LIMITS.logical_record_bytes):U.utf8Encode(raw,U.LIMITS.logical_record_bytes));}
function parse(raw){return U.parseLosslessJSON(raw).value;}
const files=new Map(input.files.map(f=>[f.path,f]));
function raw(path){const f=files.get(path);if(!f)throw Error("Missing selected file "+path);return body(f.body_ref);}
function json(path){return parse(raw(path));}
function has(name,text,parts){ok(name,parts.every(p=>text.includes(p)));}
function method(source,name,cls){
 const ls=source.split("\n"),indent=cls?"    ":"";let from=0;
 if(cls){from=ls.findIndex(l=>l.startsWith("class "+cls+"(")||l.startsWith("class "+cls+":"))+1;if(from===0)return null;}
 let i=from;for(;i<ls.length;i++){if(i>from&&cls&&/^class |^def /.test(ls[i]))return null;if(ls[i].startsWith(indent+"def "+name+"("))break;}
 if(i===ls.length)return null;let j=i+1;for(;j<ls.length;j++){const l=ls[j];if(l.trim()===""||l.trimStart().startsWith("#"))continue;if(l.length-l.trimStart().length<=indent.length)break;}
 return ls.slice(i,j).join("\n").trimEnd();
}
ok("complete44.unique-paths",input.files.length===44&&files.size===44);
for(const f of input.files)eq("file."+f.path,pin(ident(body(f.body_ref),f.encoding)),pin(f.record));
const inv=input.inverse;eq("inverse.counts",inv.counts,{files:44,stages:79,positions:79,full_blob_pool_records:119});
let stages=0,positions=0;
for(const p of inv.pairs){
 let current=body(p.before_ref),good=true;const history=[];
 for(const s of p.stages){const prior=current;let delta=0;const spans=[];
  for(const t of s.positions){const old=body(t.old_ref),next=body(t.new_ref),at=t.at+delta;good&&=current.slice(at,at+old.length)===old;current=current.slice(0,at)+next+current.slice(at+old.length);spans.push({at,old,next});delta+=next.length-old.length;positions++;}
  history.push({prior,spans});stages++;
 }
 good&&=current===body(p.after_ref);
 for(let h=history.length-1;h>=0;h--){for(const t of [...history[h].spans].reverse()){good&&=current.slice(t.at,t.at+t.next.length)===t.next;current=current.slice(0,t.at)+t.old+current.slice(t.at+t.next.length);}good&&=current===history[h].prior;}
 good&&=current===body(p.before_ref)&&files.get(p.path)?.body_ref===p.after_ref;
 ok("inverse.both-directions."+p.path,good);
}
eq("inverse.executed-counts",[inv.pairs.length,stages,positions],[44,79,79]);
const c=raw("original18_six.py"),s=json("scope.json"),m=json("accepted-suppliers.json"),b=json("run-binding.inactive.json"),h=raw("helpers/accepted_suppliers.py"),g=raw("helpers/standalone_gate.py");
eq("selected.runtime-five",["original18_six.py","scope.json","run-binding.inactive.json","helpers/accepted_suppliers.py","accepted-suppliers.json"].map(p=>files.get(p).record.git_blob),["95e39b33cff2fd07476650c91f3816828db2c967","51ea71f438e04c776ac401df305a6c7c34c70b05","436babd564fa45ee3b59642dc3d22a1c402bee2e","407d221861526c044ae7d059f8260a55a9e252fb","246e23132c769c7be2b167f93e0d6a1d95a8d810"]);
const baseline=input.baseline.files,old=body(baseline.find(f=>f.path==="fresh2.py").body_ref);
for(const name of ["require","pin","valid_pin","sha_record","exact_paths"])ok("inherited.global."+name,method(c,name)===method(old,name));
for(const name of ["__init__","remaining","stream_file","archive_members","small_member","copy_member","read_json","authenticate","materialize_runtime"])ok("inherited.compact."+name,method(c,name,"CompactInput")===method(old,name,"CompactInput"));
for(const name of ["export","validate_parent_receipt","observed_compiler"])ok("inherited.parent."+name,method(c,name,"OriginalSix")===method(old,name,"FreshTwo"));
for(const p of ["helpers/standalone_gate.py","helpers/export_stage_bytes.py","helpers/exact_r95.py"])ok("inherited.helper."+p,raw(p)===body(baseline.find(f=>f.path===p).body_ref));

eq("scope.full-arities",s.targets.map(r=>r.full_statements.map(x=>x.explicit_arguments)),[[18],[18],[18],[0,6,18],[18],[18]]);
eq("scope.native-counts",s.counts,{fresh_modules:6,new_full_endpoints:8,explicit_arguments:114,source_compiles:6,same_object_replays:6,full_audit_files:6,native_stages:18,retained_base_parent_objects:25,retained_base_parent_context_files:60,additional_existing_objects:3,additional_existing_context_files:11,retained_parent_objects:28,retained_parent_context_files:71,new_fixed_source_audit_files:12,initial_context_files:83,final_context_objects:34,final_context_files:89,accepted_dependency_compiles:0,accepted_dependency_replays:0,accepted_dependency_audits:0,infrastructure_compiles:0,canonical_ledger_entries_added:0});
ok("scope.future-null",s.future_compact_authority===null&&s.future_current_execution===null&&m.future_current_execution===null);
ok("binding.inactive",b.state==="INACTIVE_SOURCE_ONLY_SIX_SOURCES_CURRENT_EXECUTION_UNBOUND");
ok("binding.execution-null",["source_commit","base_commit","run_id","job_id","attempt","workflow_name","job_name","root_input_review","input_root","runtime_root","whole_current_carrier_custody"].every(k=>b[k]===null));
eq("binding.controller",pin(b.controller_record),pin(files.get("original18_six.py").record));
eq("binding.scope",pin(b.scope_record),pin(files.get("scope.json").record));
eq("scope.manifest",pin(s.accepted_suppliers_manifest),pin(files.get("accepted-suppliers.json").record));
eq("scope.merged-context",s.merged_parent_context,m.merged_parent_context);
eq("scope.merged-objects",s.merged_parent_objects,m.merged_parent_objects);
eq("scope.base-parent",s.admitted_parent,m.base_parent);
eq("scope.base-context",s.parent_context,m.base_parent_context);
const available=new Set(Object.keys(m.base_parent_objects));
for(const row of m.additional_suppliers){ok("supplier.import-order."+row.module,row.imports.every(i=>available.has(i)));available.add(row.module);}
for(const row of s.targets){
 ok("target.import-order."+row.module,row.imports.every(i=>available.has(i)));available.add(row.module);
 const source=raw(row.source.path),audit=raw(row.audit.path);
 eq("target.source-pin."+row.module,pin(files.get(row.source.path).record),pin(row.source));
 eq("target.audit-pin."+row.module,pin(files.get(row.audit.path).record),pin(row.audit));
 eq("target.literal-imports."+row.module,[...source.matchAll(/^import (\S+)$/gm)].map(v=>v[1]),row.imports);
 for(const st of row.full_statements){ok("target.full-header."+st.endpoint,source.split(st.public_header+" := by").length-1===1&&audit.split(st.full_header+st.header_delimiter).length-1===1&&audit.split(st.full_call).length-1===1);}
 if(row.original_audit_file)ok("target.append-only-audit."+row.module,audit===raw(row.original_audit_file.path)+row.execution_audit_append_only_suffix);
 else eq("target.unchanged-audit."+row.module,pin(row.audit),pin(row.original_audit));
}
const closure=s.dependency_closure,nodes=new Set(closure.map(r=>r.module));
ok("closure.exact34",nodes.size===34&&closure.length===34&&available.size===34&&[...nodes].every(n=>available.has(n)));
ok("closure.exact49",closure.reduce((n,r)=>n+r.imports.filter(i=>i!=="Std").length,0)===49);
ok("context.final89",new Set([...Object.keys(m.merged_parent_context),...s.targets.flatMap(r=>[r.context_source,r.context_audit,r.context_object])]).size===89);
const prep=method(c,"prepare","OriginalSix"),run=method(c,"run","OriginalSix"),stage=method(c,"stage","OriginalSix");
ok("prepare.base-before-suppliers",prep.indexOf("self.base_parent_snapshot = dict(self.parent_snapshot)")<prep.indexOf("a.restore(g, self, HERE, supplier_manifest, supplier_raw)"));
ok("prepare.suppliers-before-targets",prep.indexOf("a.restore(g, self, HERE, supplier_manifest, supplier_raw)")<prep.indexOf('for row in s["targets"]:'));
has("prepare.full-identity-gates",prep,['source_text.count(statement["public_header"] + " := by") == 1','audit_text.count(statement["full_header"] + statement["header_delimiter"]) == 1','audit_text.count(statement["full_call"]) == 1','audit == original_raw + row["execution_audit_append_only_suffix"].encode("utf-8")','require(len(self.context_snapshot()) == 83']);
has("run.only-six-target-triples",run,['for row in self.scope["targets"]:','for kind in ("compile", "replay", "audit"):','self.stage(number, kind, row, "NEW_SOURCE")','len(self.accepted) == 6 and len(self.objects) == 34 and len(final) == 89','len(self.stage_records) == 18']);
ok("run.no-accepted-stage-loop",!run.includes('for row in self.scope["infrastructure"]')&&!h.includes(".stage(")&&!h.includes(".process("));
has("run.lossless-retained-epochs",run,['all(self.objects[m] == old for m, old in self.parent_objects.items())','all(final[p] == old for p, old in self.parent_snapshot.items())','all(final[p] == old for p, old in self.base_parent_snapshot.items())']);
has("run.no-synthetic-ledger",run,['"canonical_ledger_written": False','"canonical_ledger_entries_added": 0','"trace_synthesized": False','"provider_requests_by_component": 0']);
const d=s.duplicate_audit_observation,third=s.targets[2];
eq("fifteen.selected-module",d.module,third.module);
eq("fifteen.selected-audit",d.audit,third.audit);
eq("fifteen.two-observation-row",third.audit_print_occurrences,[{endpoint:d.endpoint,count:2}]);
eq("fifteen.exact-audit-pin",d.audit.git_blob,"90d65c0bd47f92809fb9728685ebb9eb2635a013");
ok("fifteen.one-full-endpoint",third.full_statements.length===1&&d.full_endpoint_count===1&&d.occurrences===2&&d.identical_complete_lists_required===true&&d.other_stages_use_original_duplicate_rejection===true);
has("fifteen.only-selected-audit",stage,['if kind != "audit" or row["module"] != duplicate["module"]:','return super().stage(number, kind, row, classification)','require(row["audit"] == duplicate["audit"]','expected == [duplicate["endpoint"]] and allowed == self.scope["allowed_axioms"]']);
has("fifteen.two-complete-identical-lists",stage,['len(found) == 2 and all(v[1] == duplicate["endpoint"] for v in found)','found[0][2] == found[1][2]','len(set(found[0][2])) == len(found[0][2])','set(found[0][2]) <= set(allowed)']);
has("fifteen.original-parser-restored",stage,['original_parser = g.observed_axioms','g.observed_axioms = exact_twice','finally:\n            g.observed_axioms = original_parser']);
has("fifteen.raw-observations-retained",stage,['"printed_lists": [found[0][2], found[1][2]]','"parser_input_identity": g.byte_identity(raw)','"original_audit_bytes_changed": False','self.export("required", "fifteen-audit-print-observations.json")']);
has("engine.original-audit-call",g,['expected_prints = [s["endpoint"] for s in row["full_statements"]]','axioms = observed_axioms(stdout + b"\\n" + stderr, expected_prints,','require(after == before, "Imported audit changed objects or source bytes")']);

const p=m.actual320,A=json(p.files.root.path),I=json(p.files.peer.path),R=json(p.files.acceptance.path);
eq("actual320.schema-status",[A.schema,A.status,I.schema,I.status,R.schema,R.status],[p.root_schema,p.root_status,p.peer_schema,p.peer_status,p.acceptance_schema,p.acceptance_status]);
for(const [k,v] of Object.entries(p.execution))eq("actual320.execution."+k,[A[k],I.original_execution[k],R[k]],[v,v,v]);
eq("actual320.base-authority",R.parent_authority,m.base_parent);
eq("actual320.base-object-map",[pins(R.retained25_objects),A.parent25_objects],[m.base_parent_objects,m.base_parent_objects]);
eq("actual320.final27-map",[pins(R.final27_objects),A.final27_objects],[p.final27_objects,p.final27_objects]);
eq("actual320.final68-map",[pins(R.final68_context_records),A.final68_context],[p.final68_context,p.final68_context]);
eq("actual320.stage-record-projection",R.stage_records.map(r=>({name:r.name,module:r.module,kind:r.kind,status:r.status,record:pin(r.record)})),p.successful_stage_records);
eq("actual320.actual-scope",[R.source_compiles,R.parent_replays,R.object_replays,R.full_audit_files,R.full_endpoints,R.explicit_arguments,R.new_mathematical_credit],[0,0,2,2,8,68,0]);
ok("actual320.ledger-boundary",R.canonical_keys===null&&R.canonical_ledger_written===false&&R.whole_genuine_ledger_changed===false&&R.trace_synthesized===false);
eq("actual320.runtime",[R.runtime_manifest_sha256,A.runtime_manifest_sha256,A.compiler_sha256],[s.runtime.manifest_sha256,s.runtime.manifest_sha256,s.runtime.lean_sha256]);
for(const row of m.additional_suppliers.filter(r=>r.authority==="actual320")){
 const o=R.candidate_modules[row.module],a=A.modules[row.module];
 eq(row.module+".fullstatements",[o.full_statements,a.full_statements],[row.full_statements,row.full_statements]);
 eq(row.module+".axioms",[o.observed_axioms,a.observed_axioms],[row.observed_axioms,row.observed_axioms]);
 for(const kind of ["source","audit","object","ilean","original_capsule"]){const expected=kind==="original_capsule"?row.capsule:row[kind];eq(row.module+"."+kind,[pin(o[kind]),pin(a[kind])],[pin(expected),pin(expected)]);}
 const cap=json(row.capsule.path);
 eq(row.module+".capsule-provenance",[cap.schema,cap.run_id,cap.stage_id],[row.capsule_schema,row.capsule_run_id,row.capsule_stage_id]);
 eq(row.module+".capsule-members",cap.files.map(r=>r.path),row.capsule_exact_members);
 for(const [path,expected] of [[row.capsule_object,row.object],[row.capsule_ilean,row.ilean]]){
  const selected=cap.files.filter(r=>r.path===path);
  ok(row.module+".unique-payload."+path,selected.length===1);
  if(selected.length===1){const e=selected[0];ok(row.module+".payload-encoding."+path,e.encoding==="base64"&&typeof e.content==="string"&&e.content.length===4*Math.ceil(expected.bytes/3));eq(row.module+".payload-identity."+path,pin(ident(e.content,"base64")),pin(expected));}
 }
}
const q=m.accepted65,G=json(q.files.root.path),N=json(q.files.native.path),T=json(q.files.intake.path),V=json(q.files.verification.path),supplier=m.additional_suppliers.find(r=>r.authority==="accepted65"),gg=G.targets.find(r=>r.module===q.module),nn=N.targets.find(r=>r.module===q.module);
eq("accepted65.schema-status",[G.schema,G.status,N.schema,N.status,T.schema,T.status,V.status],[q.root_schema,q.root_status,q.native_schema,"passed",q.intake_schema,"passed",q.verification_status]);
ok("accepted65.prior-verification",V.failed===0&&V.root_actual_reproduction_complete_byte_identical===true);
eq("accepted65.original-run",G.original_run,q.original_run);
eq("accepted65.native-intake-pin",N.intake_sha256,q.files.intake.sha256);
eq("accepted65.endpoint-axioms",[gg.endpoint_axioms,nn.endpoint_axioms],[supplier.observed_axioms,supplier.observed_axioms]);
for(const kind of ["source","audit","object"])eq("accepted65.published."+kind,gg[kind],supplier["published_"+kind]);
eq("accepted65.original-stages",[N.stages.filter(r=>r.module===q.module),gg.stages],[q.historical_native_stages,q.historical_native_stages]);
eq("accepted65.stage-kinds",gg.stages.map(r=>r.stage),["compile","official_replay","imported_audit"]);
ok("accepted65.original-stage-postchecks",gg.stages.every(r=>r.status==="passed"&&r.returncode===0&&r.postcheck.status==="passed"&&r.postcheck.failures.length===0&&r.postcheck.mode_failures.length===0&&r.postcheck.new_object_hashes[supplier.context_object]===supplier.object.sha256&&r.postcheck.runtime.manifest_sha256===s.runtime.manifest_sha256));
eq("accepted65.exact-runtime",[G.runtime,N.runtime],[q.runtime,q.runtime]);
eq("accepted65.current-runtime", [G.runtime.inventory.sha256,G.runtime.compiler_version,G.runtime.compiler_sha256,G.runtime.checker_source_commit,G.runtime.checker_binary_sha256,G.runtime.inventory_regular_file_count],[s.runtime.manifest_sha256,s.runtime.expected_version,s.runtime.lean_sha256,s.runtime.checker_commit,s.runtime.checker_sha256,s.runtime.regular_file_count]);
const ff=T.modules.filter(r=>r.module===q.foundation.module);
ok("accepted65.one-original-foundation",ff.length===1);
if(ff.length===1)eq("accepted65.original-foundation",[ff[0].imports,ff[0].source_bytes,ff[0].source_sha256,ff[0].object_bytes,ff[0].object_sha256],[["Std"],q.foundation.source.bytes,q.foundation.source.sha256,q.foundation.object.bytes,q.foundation.object.sha256]);
eq("accepted65.current-foundation",[m.base_parent_objects[q.foundation.module],m.base_parent_context[q.foundation.module.replaceAll(".","/")+".lean"]],[q.foundation.object,q.foundation.source]);
ok("accepted65.no-invented-key-trace-ilean",nn.trace_sha256===null&&nn.canonical_replay_key===null&&q.foundation.ilean_present===false&&supplier.ilean_claimed===false);
has("suppliers.original-authority-gates",h,['validate_actual320(g, gate, manifest, raw)','validate_accepted65(g, gate, manifest, raw)','pin(gate.base_parent_objects[foundation["module"]]) == foundation["object"]','pin(gate.base_parent_snapshot[source_path]) == foundation["source"]']);
has("suppliers.canonical-payload-checks",h,['base64.b64decode(encoded, validate=True)','base64.b64encode(decoded).decode("ascii") == encoded','g.require_identity(g.byte_identity(decoded), expected, path)']);
const helperFunctions=["read_inputs","read_json","validate_actual320","validate_accepted65","capsule_payloads","restore"];ok("suppliers.complete-function-boundary",helperFunctions.every(n=>method(h,n)!==null));
ok("suppliers.no-external-or-native-action",!/^\s*(?:import|from)\s+(?:subprocess|requests|urllib)\b/m.test(h)&&!/(?:\bsubprocess\.|\burlopen\s*\(|\bPopen\s*\()/.test(h)&&!h.includes("os.system(")&&!h.includes(".stage(")&&!h.includes(".process("));
const failed=checks.filter(r=>!r.pass);
return {schema:"p196-original18-six-consumer-independent-checks-v1",status:failed.length?"FAIL":"PASS",checks:checks.length,passed:checks.length-failed.length,failed:failed.length,scope:{new_modules:6,full_endpoints:8,explicit_arguments:114,native_stages:18,base_objects:25,base_files:60,merged_objects:28,merged_files:71,final_objects:34,final_files:89},source_only:true,native_execution:false,provider_requests:0,ref_mutations:0,results:checks};
}

