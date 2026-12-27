function verifyRetained311RemainingFourSource(input) {
"use strict";
const U=Function(input.utility_factory)(), results=[];
const ok=(name,value)=>{if(value!==true)throw Error("FAIL "+name);results.push({name,status:"PASS"});};
const same=(a,b)=>U.equalLosslessValues(a,b), id=s=>U.rawIdentity(U.utf8Encode(s));
const pin=r=>r.computed_git_blob||r.git_blob, byte=r=>({bytes:r.bytes,sha256:r.sha256,computed_git_blob:pin(r)});
const authorInput=JSON.parse(input.author_input_raw);
const inverseRaw=JSON.stringify(authorInput.inverse,null,2)+"\n";
const inv=authorInput.inverse;
ok("complete inverse source identity",pin(id(inverseRaw))==="a3e1319311a4ffd385a7b0ba178de4cfcde0d403");
const files=Object.fromEntries(inv.files.map(f=>[f.name,f]));
const text=n=>files[n].after, has=(n,t)=>text(n).includes(t);
const order=(n,parts)=>{let p=-1;for(const s of parts){p=text(n).indexOf(s,p+1);if(p<0)return false;}return true;};
let stages=0,positions=0;
for(const f of inv.files){
 ok("whole before/after identities "+f.name,same(id(f.before),f.before_identity)&&same(id(f.after),f.after_identity));
 let value=f.before;
 for(const s of f.stages){
  ok("forward input "+f.name+"/"+s.label,same(id(value),s.before));
  const ps=s.positions;
  ok("ordered exact positions "+f.name+"/"+s.label,ps.every((p,j)=>Number.isSafeInteger(p)&&p>=0&&(j===0||p>ps[j-1])));
  for(let j=ps.length-1;j>=0;j--){const p=ps[j];if(value.slice(p,p+s.old.length)!==s.old)throw Error("Wrong old span");value=value.slice(0,p)+s.new+value.slice(p+s.old.length);}
  ok("forward output "+f.name+"/"+s.label,same(id(value),s.after));
  stages++;positions+=ps.length;
 }
 ok("whole forward "+f.name,value===f.after);
 for(let i=f.stages.length-1;i>=0;i--){const s=f.stages[i];if(!same(id(value),s.after))throw Error("Inverse input");const ps=s.positions.map((p,j)=>p+j*(s.new.length-s.old.length));for(let j=ps.length-1;j>=0;j--){const p=ps[j];if(value.slice(p,p+s.new.length)!==s.new)throw Error("Wrong new span");value=value.slice(0,p)+s.old+value.slice(p+s.new.length);}if(!same(id(value),s.before))throw Error("Inverse output");}
 ok("whole inverse "+f.name,value===f.before);
}
ok("all9 pairs93 stages104 positions",inv.files.length===9&&stages===93&&positions===104);
const host="remaining4_host.py",control="continuation_control.py",wf="workflow.inactive.yml";
const sp=JSON.parse(text("continuation-spec.json")),hs=JSON.parse(text("host-spec.json")),scope=JSON.parse(text("selected/effective-scope.json")),activation=JSON.parse(text("run-activation.json"));
const oldScope=JSON.parse(files["selected/effective-scope.json"].before),oldHost=JSON.parse(files["host-spec.json"].before);
const replacement={bytes:7607,git_blob:"829795348d9a806c05d88c48f8745f137b978ae3",sha256:"80a466a7233c4115a6ab9bd6930338b3f8a921581374e8c883bd4b12c8dedc77"};
const expected=JSON.parse(files["selected/effective-scope.json"].before);
Object.assign(expected.targets[2],replacement);
const ns=expected.source_nodes.filter(n=>n.module===expected.targets[2].module);
ok("one repaired source node",ns.length===1);Object.assign(ns[0],replacement);
ok("exact829 two-record source overlay",same(expected,scope));
ok("old302 authority literal",same(hs.original302,oldHost.original302)&&same(hs.original302,sp.original302));
ok("inner/outer actual311 authority exact",same(hs.parent,hs.original311)&&same(hs.parent,sp.original311));
const p=sp.original311;
ok("genuine311 execution",same([p.source_commit,p.base_commit,p.run_id,p.job_id,p.attempt],["e3388534621259b7e89f39d0e74390047eed9b0b","1720b041dda2b086ade44aea9ed0b996fe901d27",52037010622,160896713262,1]));
ok("genuine311 carrier",same(p.artifact,{id:17947136707,bytes:3980454274,sha256:"b81d4edda10d6c8afed732d75318a6bdfb7ac5aa0f724c75650a8c661cca2375"}));
ok("scoped peer andRoot admission",p.independent_native_peer==="7d2790a5cc986ad20705531344f54bdf1f528904"&&p.root_partial_admission==="71548e7da701beb3bd17bc43ed9b44ceedb27fab");
ok("artifact-only407 member binding",p.regular_files===407&&p.payload_files===406&&same(byte(p.binding),{bytes:106689,computed_git_blob:"d4031a356216d3a3c07db47a92c4460370aee239",sha256:"4b76e047770491a416a9aa60a001d5d46677cde4d98ac99416a04f2da275bcaf"}));
ok("no invented nativebinding raw pin",p.native_binding_record===null&&p.native_binding_identity_mode==="PINNED_PARENT_BINDING");
ok("no new295 payload read",p.historical_295_payload_read_again===false);
ok("31 exact original raw pins",Object.keys(p.raw_export_members).length===31);
for(const [n,r] of Object.entries(p.raw_export_members)){const short=n.slice(p.child_evidence_prefix.length);ok("311 raw rebind "+short,n.startsWith(p.child_evidence_prefix)&&typeof input.raw31[short]==="string"&&same(id(input.raw31[short]),byte(r)));}

const donor=p.accepted_donor_module;
ok("retained d4 source",donor==="P196Research82.Source35RetainedDonorFifth"&&pin(p.accepted_donor_source)==="d4b6f559cc710bdebdbb065bafc4f58d2f9e10cd");
ok("retained d4 object",same(byte(p.accepted_donor_object),{bytes:1749944,computed_git_blob:"592f910725fb8a3f4dd9b04fab29bbbbfa41f756",sha256:"5ebb8a22847b62ecd5b09e5f67c99953b9a7fbd9620a3e53a2c68feb8d52c438"}));
ok("completed triple only",same(p.successful_stages.map(r=>[r.name,r.module,r.status]),[["12-compile",donor,"PASS"],["13-replay",donor,"PASS"],["14-audit",donor,"PASS"]]));
for(const s of p.successful_stages){const raw=input.raw31["stage-results/"+s.name+".json"],r=U.parseLosslessJSON(raw).value;ok("retained successful receipt "+s.name,same(id(raw),byte(s.record))&&r.status==="PASS"&&r.module===donor&&r.canonical_replay_key===null&&r.ledger_written===false&&r.trace_synthesized===false);}
const failed=U.parseLosslessJSON(input.raw31["stage-results/15-compile.json"]).value;
ok("failed15 not admitted",failed.status==="FAILED"&&failed.process===null&&failed.context_after===null&&p.failed_stage.name==="15-compile");
const rem=scope.targets.slice(2);
ok("exact four remaining targets",same(rem.map(r=>r.module),sp.continuation.remaining_modules.map(r=>r.module)));
ok("five full endpoints69 arguments",rem.reduce((n,r)=>n+r.full_statements.length,0)===5&&rem.reduce((n,r)=>n+r.full_statements.reduce((a,f)=>a+f.explicit_arguments,0),0)===69);
for(const [i,r] of rem.entries()){
 const m=input.math[r.module];
 ok("full source identity "+r.module,same(id(m.source),byte(r)));
 ok("full audit identity "+r.module,same(id(m.audit),byte(r.audit)));
 ok("unchanged statements and audits "+r.module,same(r.full_statements,oldScope.targets[i+2].full_statements)&&same(r.audit,oldScope.targets[i+2].audit));
 for(const f of r.full_statements){ok("literal public header "+f.endpoint,m.source.includes(f.full_header));ok("literal audit type "+f.endpoint,m.audit.includes(f.full_header.replace(/^theorem\s+\S+/,"example"))||m.audit.includes(f.audit_header));}
}
ok("immutable763c validator delegated",pin(hs.frozen.prefix_continuation)==="763c26271ed1c3f74076f64bde44edc037fd2bd5"&&has(control,"prefix_module.validate_materialized_original(g, spec, self.scope, self.binding,"));
ok("immutable c7b3 native methods",pin(hs.frozen.standalone)==="c7b3fb7c2c39b77bf8826d68fd4e8aa46ac2e29a");
ok("immutable exporter",pin(hs.frozen.exporter)==="690777b2d99c3ea6284581dbe5f4f1c423d58e91"&&files["export_stage_bytes.py"].before===text("export_stage_bytes.py"));
ok("immutable runtime helper",pin(hs.frozen.runtime_helper)==="9508f5a49a780be7e3a6f3bc698c6cf46ebae62c");
ok("bound new control andspec",pin(hs.frozen.continuation)===pin(id(text(control)))&&pin(hs.frozen.continuation_spec)===pin(id(text("continuation-spec.json"))));
ok("live20 before donor admission",order(control,["require(len(self.objects) == 20","parent311 = validate_retained311(","for module, rec in self.objects.items():","body = g.read_pinned(parent311[\"root\"], member, pin, pin[\"bytes\"]","require(len(self.objects) == 21"]));

const controlGuards=[
["whole prior binding member map",'set(parent_files) == set(host["files"]) | {p["binding"]["member"]}'],
["exact completed process",'native["process"] == process'],
["NULL replaykey",'native["canonical_replay_key"] is None'],
["same object between stages","before == previous_after"],
["replay and audit unchanged","after == before"],
["final21 context56","len(retained_modules) == 21 and len(expected_names) == 56"],
["full context names","set(previous_after) == expected_names"],
["actual context byte remeasure","g.require_identity(rec, original_record"],
["d4 exact object",'byte_view(previous_after[row["context_object"]]) == byte_view(p["accepted_donor_object"])'],
["raw process streams","g.require_identity(rec, process[stream],"],
["source audit axioms",'observed[(module, "compile")] == observed[(module, "audit")]'],
["failed batch remainsfailed",'attempt["status"] == "FAILED_NO_NEW_FULL_ACCEPTANCE"'],
["no priorfull acceptance",'host["observed_continuation_acceptance_record"] is None'],
["donor exact source",'byte_view(self.context_fixed[donor["context_source"]]) =='],
["donor exact audit",'byte_view(self.context_fixed[donor["context_audit"]]) =='],
["remaining slice",'rows = self.scope["targets"][2:]'],
["first fresh15","number = 14"],
["last fresh26","require(number == 26 and len(self.stage_records) == 12"],
["fresh-only gate",'classification == "NEW_SOURCE" and row["module"] in {'],
["final4fresh","len(self.fresh_accepted) == 4 and len(self.accepted) == 6"],
["final25objects","len(self.infra_ready) == 4 and len(self.objects) == 25"],
["protected inputs","self.protected_unchanged(full=True)"],
["retained object preservation","all(self.objects[m] == rec for m, rec in self.retained_objects.items())"],
["no ledger addition",'"canonical_ledger_entries_added": 0'],
["historical295 qualification",'"historical_nested295_record_is_not_a_new_payload_read": True']
];for(const [n,t] of controlGuards)ok("control "+n,has(control,t));
ok("compile replay audit ordered",order(control,["number = 14",'self.stage(number, "compile", row, "NEW_SOURCE")','self.stage(number, "replay", row, "NEW_SOURCE")','self.stage(number, "audit", row, "NEW_SOURCE")']));
ok("source AST and clean2paths before requests",order(host,["def source_preflight","ast.parse(self_raw.decode",'changed == {w["active_path"]: "A", w["activation_path"]: "M"}',"class RemainingFourHost"]));
ok("NULL template compared withbase",has(host,'template.update(state="INACTIVE_SOURCE_ONLY", base_commit=None,')&&has(host,"root_host_review=None, fresh_carrier_clearance=None"));
ok("run order metadata intake auth runtime inputs native",order(host,["self.current_job(token)","archive = self.acquire(token)","self.authenticate_parent_and_original(archive)","self.materialize_runtime()","self.materialize_inputs()","self.execute_remaining()"]));
ok("one attempt-specific currentjobs request",hs.current_job_metadata.requests===1&&hs.current_job_metadata.endpoint_template.endsWith("/attempts/1/jobs?per_page=100"));
ok("one carrier endpoint request",has(host,'self.counts["parent_archive_endpoint_requests"] == 0')&&has(host,'self.counts["parent_archive_endpoint_requests"] = 1'));
ok("one storage transfer withoutbearer",has(host,'self.counts["parent_storage_transfers"] = 1')&&has(host,'headers={"User-Agent": "p196-original18-remaining5"}'));
ok("whole311 size SHA beforeuse",order(host,['require(total == art["bytes"] and digest.hexdigest() == art["sha256"]',"partial.rename(final)","self.archive_record = file_record(final)".slice(0,-1)]));
ok("407 complete memberbinding",has(host,'len(members) == p["regular_files"]')&&has(host,'set(members) == set(binding["files"]) | {p["binding"]["member"]}'));
for(const guard of ["info.orig_filename == info.filename","name not in names","not info.flag_bits & 1","ZIP contains a link or special file","ZIP file is also a directory","ZIP expansion exceeds"]){ok("ZIP guard "+guard,has(host,guard));}

ok("whole306 stream has no extra loose copy",has(host,'if name == p["retained_original306_member"]:')&&has(host,"destination = None")&&has(host,"self.stream_member(archive, info, expected, destination)"));
ok("live R95 byte check",has(host,'expected_record(runtime_record, projected(inherited[original["retained_runtime_zip"]])'));
ok("202 physical302 members",has(host,"and len(mapped_originals) == 202")&&has(host,'(set(old_binding["files"]) | {original["host_binding"]["member"]}) - virtual'));
ok("historical295 explicit inherited authority",has(host,'"historical295_payload_read_again": False')&&has(host,'"ROOT_REVIEWED_ACTUAL311_LIVE302_VALIDATION_RETAINED_WITH_WHOLE306"'));
ok("whole311 stays same file",has(host,"fingerprint(path.lstat()) == whole_before"));
ok("nativebinding derives from actualmember",has(host,'native_pin = self.parent_files[p["native_binding_member"]]')&&has(host,"expected_record(native_record, projected(native_pin)"));
ok("58 inputs plus current311 donor source",has(host,'elif node["module"] == self.spec["original311"]["accepted_donor_module"]')&&has(host,"require(len(records) == 58"));
ok("current binding preserves nested provenance",has(host,'"historical295_record_is_not_a_new_payload_read": True')&&has(host,'"original302_inside_current_carrier": None'));
ok("partial and complete archives kept",has(host,'partial = self.out / self.spec["paths"]["partial"]')&&has(host,'"whole_current_carrier_record": self.archive_record'));
ok("collector measures counters beforelarge hashing",order(host,["# Measure the small original counter","events = sorted(","for directory, dirs, names in os.walk(out"]));
ok("atomic child relocation withfallback",has(host,"os.rename(child, target)")&&has(host,"fallback = True")&&has(host,'"fallback_child_upload_required": fallback'));
ok("collector makes no nativeacceptanceclaim",has(host,'"native_acceptance_claimed_by_collector": False'));
ok("bounded disk andnative resources",hs.limits.parent_max_archive_bytes===8589934592&&hs.limits.parent_uncompressed_bytes===12884901888&&hs.limits.nonarchive_bytes===1073741824&&scope.limits.virtual_memory_bytes===8589934592&&scope.limits.threads===1&&scope.limits.default_stack_unchanged===true);
ok("base review andclearance remainNULL",activation.state==="INACTIVE_SOURCE_ONLY"&&activation.base_commit===null&&activation.root_host_review===null&&activation.fresh_carrier_clearance===null);
ok("activation pins exactlyselected",activation.controller_git_blob===pin(id(text(host)))&&activation.spec_git_blob===pin(id(text("host-spec.json")))&&activation.workflow_git_blob===pin(id(text(wf)))&&activation.parent_artifact_id===p.artifact.id);

ok("exact ownbranch andworkflow filter",has(wf,"- "+hs.branch)&&has(wf,"paths:\n      - "+hs.workflow.active_path+"\npermissions:"));
ok("read-only permissions andno cancellation",has(wf,"contents: read")&&has(wf,"actions: read")&&has(wf,"cancel-in-progress: false"));
ok("depth2 andno persistedcredentials",has(wf,"fetch-depth: 2")&&has(wf,"persist-credentials: false"));
ok("60min and8GiB hostbound",has(wf,"timeout-minutes: 60")&&has(wf,"ulimit -v 8388608"));
ok("preflight precedes exclusive intake",order(wf,["Verify selected host bytes and local syntax","remaining4_host.py preflight","Admit one retained311 carrier","remaining4_host.py run"]));
ok("always collect andupload",order(wf,["Preserve complete or partial current custody","if: always()","remaining4_host.py collect","Upload complete current custody","if: always()","actions/upload-artifact@v4"]));
const tmpPrefix="$"+"{{ runner.temp }}/";
ok("full output plus fallbackchild upload",has(wf,tmpPrefix+hs.paths.output_directory)&&has(wf,tmpPrefix+hs.paths.child_work_directory)&&has(wf,"compression-level: 0")&&has(wf,"if-no-files-found: error"));
const sparse=[...text(wf).matchAll(/^            (\/[^ \n]+\/)$/gm)].map(m=>m[1]);
const paths=[hs.workflow.active_path,hs.workflow.inactive_path,hs.workflow.controller_path,hs.workflow.spec_path,hs.workflow.activation_path,...Object.values(hs.frozen).map(r=>r.path),hs.effective_scope.path,hs.source_decision.path];
for(const path of paths)ok("sparse path "+path,sparse.some(p=>("/"+path).startsWith(p)));
ok("no optional companion selected",!has(wf,"compact")&&!has(wf,"continue-on-error"));
ok("accepted objects copied to nonhidden context",input.standalone_prepare.includes('self.objects[row["module"]] = self.install(row["context_object"], body)')&&!input.standalone_prepare.includes('write_new(self.evidence / "original-inputs" / safe_relative(row["object_input"])'));
ok("full standalone immutable source",pin(id(input.standalone_raw))==="c7b3fb7c2c39b77bf8826d68fd4e8aa46ac2e29a");
ok("complete author input identity",pin(id(input.author_input_raw))==="caf2d499b7257b41cd0a0d7af213f0996dd20d2d");
ok("exact author verifier",pin(id(input.author_verifier_raw))==="33fc3ec886ffa16b4adead63566cf13de952d605");
ok("exact author result",pin(id(input.author_checks_raw))==="47a70430c2c92c61d7a8462be93a8bd4be11cb38");
const author=Function(input.author_verifier_raw+";return verifyRemainingFourRetained311Source;")()(authorInput);
ok("author495 exact once",author.checks_passed===495&&JSON.stringify(author,null,2)+"\n"===input.author_checks_raw);
const ai=JSON.parse(input.author_index_raw),contract=JSON.parse(input.contract_raw);
ok("exact final authorindex",pin(id(input.author_index_raw))==="5a43378cbb1edcdcd2d03c608b8857fcff50bff8");
ok("exact final contract",pin(id(input.contract_raw))==="ecd280e7b7fdf67ea7a2fa954e724d77152ac0d2");
ok("15 publicationpaths includeindex",ai.publication_count_including_index===15&&ai.publication_records.length===14&&new Set(ai.publication_records.map(r=>r.path)).size===14);
const bodies={...Object.fromEntries(inv.files.map(f=>[f.name,f.after])),"WholeInverse.json":inverseRaw,"AuthorVerifier.js":input.author_verifier_raw,"AuthorInput.json":input.author_input_raw,"AuthorChecks.json":input.author_checks_raw,"Contract.json":input.contract_raw};
for(const r of ai.publication_records)ok("publication identity "+r.role,typeof bodies[r.role]==="string"&&same(id(bodies[r.role]),byte(r)));
ok("author exact activation2paths",same(ai.activation.paths,[hs.workflow.active_path,hs.workflow.activation_path])&&ai.activation.base_commit===null&&ai.activation.run_id===null&&ai.activation.job_id===null);
return {schema:"p196-retained311-remaining4-independent-source-review-v1",status:"PASS_SOURCE_ONLY_NATIVE_PENDING",checks_passed:results.length,checks:results,source_scope:{modules:4,full_endpoints:5,arguments:69,retained_objects:21,final_objects:25,stages:[15,26]},whole_inverse:{files:9,stages,positions},author_checks_reproduced:495,python_ast_execution:false,native_execution:false,provider_requests:0,ref_mutations:0,qualification:"Source and saved-data review only. Whole311, actual object bytes and raw binding remain future-intake obligations; historical295 identity is inherited, not a new payload read."};
}
