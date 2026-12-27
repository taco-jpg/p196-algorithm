function verifyOriginal302DiagnosticSource(input) {
 const U=new Function(input.byte_utility+";return P196RawDataBytes;")(), checks=[];
 const id=b=>U.rawIdentity(U.utf8Encode(b,U.LIMITS.logical_record_bytes));
 const stable=x=>Array.isArray(x)?x.map(stable):(x!==null&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,stable(x[k])])):x);
 const same=(a,b)=>JSON.stringify(stable(a))===JSON.stringify(stable(b));
 const pin=r=>({bytes:r.bytes,sha256:r.sha256,computed_git_blob:r.computed_git_blob||r.git_blob});
 function ok(c,n){if(!c)throw new Error("FAIL: "+n);checks.push(n);}
 function order(s,a){let p=-1;for(const t of a){const q=s.indexOf(t,p+1);if(q<0)return false;p=q;}return true;}
 function fn(s,n){const a=s.indexOf("def "+n+"(");if(a<0)throw new Error("Missing "+n);let b=s.indexOf("\n\ndef ",a+1),c=s.indexOf("\n\nclass ",a+1);if(b<0||c>=0&&c<b)b=c;return s.slice(a,b<0?s.length:b).trimEnd()+"\n";}
 function logRecord(label){const line=input.historical.original_log.body.split("\n").find(x=>x.includes(label));ok(!!line,"actual saved stdout "+label);return JSON.parse(line.slice(line.indexOf(label)+label.length));}
 const inv=input.inverse, files=inv.files, map=Object.fromEntries(files.map(f=>[f.key,f]));
 ok(input.schema==="p196-original302-diagnostic-source-review-input-v1","input schema");
 ok(files.length===4&&new Set(files.map(f=>f.path)).size===4,"four final full creations");
 for(const f of files)ok(f.before===null&&same(id(f.after),f.after_identity),"final whole source identity "+f.key);
 for(const f of inv.initial_files){ok(f.before===null&&same(id(f.after),f.after_identity),"historical whole creation "+f.key);const s=inv.stages.find(x=>x.path===f.path);ok(s&&s.before===null&&s.offset===0&&s.after_git===f.after_identity.computed_git_blob&&s.inserted_bytes===f.after_identity.bytes,"creation inverse "+f.key);}
 let body=inv.initial_files.find(x=>x.key==="controller").after;
 for(const s of inv.visibility_correction){ok(same(id(body),s.before_identity)&&body.slice(s.position_utf16,s.position_utf16+s.old.length)===s.old,"visibility forward before "+s.label);body=body.slice(0,s.position_utf16)+s.new+body.slice(s.position_utf16+s.old.length);ok(same(id(body),s.after_identity),"visibility forward after "+s.label);}
 ok(body===map.controller.after,"corrected controller reconstructed");
 for(const s of [...inv.visibility_correction].reverse()){ok(body.slice(s.position_utf16,s.position_utf16+s.new.length)===s.new,"visibility reverse location "+s.label);body=body.slice(0,s.position_utf16)+s.old+body.slice(s.position_utf16+s.new.length);ok(same(id(body),s.before_identity),"visibility exact reverse "+s.label);}
 ok(body===inv.initial_files.find(x=>x.key==="controller").after,"historical dcc5 completely recovered");
 for(const p of inv.pin_propagations)ok(p.before===inv.initial_files.find(x=>x.key===p.key).after&&p.after===map[p.key].after,"complete pin propagation inverse "+p.key);
 for(const [k,r] of Object.entries(input.historical))ok(same(id(r.body),pin(r.identity)),"exact preserved historical bytes "+k);
 const s=JSON.parse(map.spec.after),a=JSON.parse(map.activation.after),py=map.controller.after,w=map.workflow.after;
 const old=JSON.parse(input.historical.host_spec.body),scope=JSON.parse(input.historical.scope.body),attempt=JSON.parse(input.historical.attempt.body),failed=JSON.parse(input.historical.prior_failed_acquisition.body);
 ok(s.original.source_commit==="8f5ab1e70d42ee7df434865ea1324dbe2e20fe89"&&s.original.run_id===52024747660&&s.original.job_id===160857036726&&s.original.attempt.schema==="p196-original18-standalone-attempt-result-v1"&&py.includes('str(binding["attempt"]) == "1"'),"exact actual302 source run job and literal original attempt1 guard");
 ok(s.original.artifact.id===17942371062&&s.original.artifact.bytes===3241965745&&s.original.artifact.sha256==="f88b2b05c5344afe09a91481973bd17a61a8d977e48d940dbde83dff51599839","exact sole direct original302 artifact");
 ok(same(pin(s.original.attempt),id(input.historical.attempt.body)),"whole original attempt raw identity");
 ok(same(s.lineage.prior_failure,id(input.historical.prior_failed_acquisition.body))&&same(s.lineage.prior_failure_body,failed)&&failed.request.request_count===1&&failed.provider_result.error_code==="UNKNOWN"&&!failed.complete_original_acquired&&!failed.local_archive_created&&!failed.retry_performed,"prior failed request preserved without guessed cause");
 ok(s.lineage.prior_connector_requests===1&&s.lineage.current_direct_archive_request_limit===1&&s.lineage.maximum_combined_requests===2,"honest prior1/new-at-most1 lineage");
 const col=logRecord("ORIGINAL18_HOST_COLLECTION ");
 ok(same(pin(s.original.binding),col.binding_record)&&col.files===203&&col.unverified_files===0&&col.custody_errors.length===0&&col.status==="COMPLETE_CUSTODY_INVENTORY"&&col.native_acceptance_claimed===false,"actual complete203 payloads and root binding");
 ok(s.original.binding.regular_files===204&&s.original.binding.payload_files===203,"all204 original regular files");
 const wrapper=logRecord("ORIGINAL18_CHILD_SHELL_EXIT ");
 ok(wrapper.exit_code===1&&wrapper.job_id===s.original.job_id,"actual original failed wrapper exit");
 for(const [n,r] of Object.entries(s.original.wrapper_streams))ok(same(r,wrapper.raw_wrapper_streams[n.split("/").pop()]),"raw wrapper stream identity "+n);
 ok(s.original.stage_rows.length===12&&attempt.completed_stage_records.length===12,"all12 actual attempted native stages");
 for(let i=0;i<12;i++){const n=s.original.stage_rows[i],o=attempt.completed_stage_records[i];ok(["name","module","kind","classification","status"].every(k=>n[k]===o[k])&&same(n.record,pin(o.record)),"exact native stage descriptor and raw pin "+n.name);ok(n.member==="child/evidence/stage-results/"+n.name+".json"&&n.process_directory==="child/evidence/stages/"+n.name,"two-level native/process route "+n.name);}
 ok(s.original.stage_rows[11].record.computed_git_blob==="7c1405bd2b37fa8a28c7feedcb76333ee7642206"&&s.original.stage_rows[11].status==="FAILED"&&s.original.stage_rows.slice(0,11).every(r=>r.status==="PASS"),"actual failed12 retained after successful01-11");
 ok(attempt.status==="FAILED_NO_FULL_ACCEPTANCE"&&attempt.canonical_ledger_written===false&&s.original.native_acceptance===false,"no fabricated acceptance or ledger");
 const text={};
 for(const n of scope.source_nodes)text["child/context/"+n.context_path]=pin(n);
 for(const n of [...scope.infrastructure,...scope.targets])text["child/context/"+n.context_audit]=pin(n.audit_execution||n.audit);
 for(const n of ["standalone/standalone_gate.py","standalone/scope.json","run_child295.py","collect_child295.py","child295_intake.py","original295-spec.json"])text["child/evidence/current-host/"+n]=pin(old.child.files.find(r=>r.path.endsWith("/"+n)));
 for(const [p,k] of [[old.workflow.controller_path,"host_controller"],[old.workflow.spec_path,"host_spec"],[old.workflow.inactive_path,"host_workflow"],[old.workflow.active_path,"host_workflow"]])text["host-source/"+p.replaceAll("/","__")]=id(input.historical[k].body);
 ok(Object.keys(text).length===45&&same(Object.keys(text).sort(),Object.keys(s.original.context_texts).sort()),"complete45 source audit control routes");
 for(const [n,r] of Object.entries(text))ok(same(s.original.context_texts[n],r),"exact source audit control identity "+n);
 ok(scope.source_nodes.length===25&&scope.infrastructure.length+scope.targets.length===10,"all25 source nodes and10 full audit executions");
 ok(s.original.context_texts["child/context/P196Research82/Source35RetainedDonorFifth.lean"].computed_git_blob==="85e756170d855889076d8d7137ebfc0e48f68d35","failed85e source stays literal");
 ok(s.original.context_texts["child/context/P196Research82/Source35OriginalRowIdentification.lean"].computed_git_blob==="820f9161294eb2400dc804a1ec668f3666795492","successful820f source stays literal");
 ok(s.original.context_texts["child/context/ImportedAudits/NewFull06.lean"].computed_git_blob==="22f5e303aea7b727cf77e4961e3bf4501f4e81da","actual derived audit-print body selected");
 ok(s.original.nested_archives["original/runtime17786433755.zip"].sha256===old.runtime.zip_sha256&&s.original.nested_archives["child/evidence/original/original295.zip"].sha256===old.child.original295_sha256&&s.original.nested_archives["child/evidence/original/original295.zip"].bytes===old.child.original295_bytes,"closed original runtime and295 retained only inside302");
 for(const n of ["require","identity","fingerprint","safe_relative","root_directory","safe_parents","file_record","new_bytes","json_bytes","new_json","read_json","expected_record","failure_record","git","current_environment"])ok(fn(py,n)===fn(input.historical.host_controller.body,n),"exact reused ordinary helper "+n);
 ok(py.includes('SPEC_GIT = "'+map.spec.after_identity.computed_git_blob+'"'),"exact spec pin");
 ok(a.state==="INACTIVE_SOURCE_ONLY"&&a.base_commit===null&&a.root_source_review===null&&a.fresh_room_clearance===null&&Object.values(s.future).every(x=>x===null),"future activation remains unbound");
 ok(a.controller_git_blob===map.controller.after_identity.computed_git_blob&&a.spec_git_blob===map.spec.after_identity.computed_git_blob&&a.workflow_git_blob===map.workflow.after_identity.computed_git_blob,"all three activation pins exact");
 ok(a.prior_failed_request_git===s.lineage.prior_failure.computed_git_blob&&a.prior_connector_requests===1&&a.current_direct_request_limit===1,"activation prior failure and request counts");
 const anchors=[
 ["complete activation keys","set(activation) == required"],["fresh room clearance",'"root_source_review", "fresh_room_clearance"'],
 ["exact two-path activation",'changed == {w["active_path"]: "A", w["activation_path"]: "M"}'],
 ["clean checkout",'"--porcelain=v1", "--untracked-files=all"'],["pre-intake AST",'ast.parse(self_raw.decode("utf-8")'],
 ["all original member closure",'set(members) == set(binding["files"]) | {p["binding"]["member"]}'],
 ["ZIP symlink rejection","stat.S_IFMT(info.external_attr >> 16)"],["ZIP encryption rejection","not info.flag_bits & 1"],
 ["ZIP unique paths","name not in all_names"],["exact member size",'info.file_size == expected["bytes"]'],
 ["full member byte hashes","expected_record(actual, expected, name)"],["stable original ZIP","fingerprint(path.lstat()) == stamp"],
 ["stage12 null outer process",'stage["process"] is None'],["separate process-result body",'self.original_json(directory + "/process-result.json")'],
 ["raw process stream joins","self.byte_pin(process[stream])"],["fixed source-derived raw paths","def fixed_raw_members(self):"],
 ["missing path record",'"missing_required_original_paths": missing'],["raw-only export label","AUTHENTICATED_RAW_BYTE_TRANSPORT_ONLY"],
 ["raw base64",'base64.b64encode(block).decode("ascii")'],["per-chunk exact identity",'"chunk_record": identity(block)'],
 ["whole-byte identity",'"whole_record": record'],["complete mandatory budget","Complete mandatory diagnostics exceed the console bound"],
 ["exact raw stdout write","sys.stdout.buffer.write(raw)"],["unknown count remains unknown","counts = None"],
 ["partial bytes retained","UNVERIFIED_DIAGNOSTIC_BYTES"],["current job binding",'"workflow_name": self.spec["workflow"]["name"]']];
 for(const [n,t] of anchors)ok(py.includes(t),n);
 ok(order(py.slice(py.indexOf("    def run(self):")),["self.authenticate_archive(archive)","self.export(self.fixed_raw_members())","self.diagnostic_members()","self.remaining()", 'self.status = "ORIGINAL302_COMPLETE_DIAGNOSTIC_TRANSPORT"']),"raw emission before semantics; success only after all joins");
 ok(order(py.slice(py.indexOf("    def acquire(")),["os.open(partial","self.response302(token)",'total == art["bytes"] and digest.hexdigest() == art["sha256"]',"partial.rename(final)"]),"direct partial retention before request; exact hash before promotion");
 ok(order(py.slice(py.indexOf("    def response302(")),['self.counts["original302_archive_endpoint_requests"] = 1','self.event("ORIGINAL302_DIRECT_REQUEST_STARTED")',"urllib.request.build_opener(NoRedirect()).open"]),"durable request count before endpoint");
 ok((py.match(/\/actions\/artifacts\//g)||[]).length===1&&(py.match(/urllib\.request\.build_opener\(NoRedirect\(\)\)\.open/g)||[]).length===3,"only current-job/archive/storage network sites");
 ok(!/\b(?:exec|eval)\s*\(/.test(py)&&!py.includes("subprocess.Popen")&&fn(py,"git").includes('subprocess.run(["git", *args]'),"no native or producer execution; only read-only Git");
 ok(Object.values(s.actions).every(x=>x===0)&&!w.includes("elan")&&!w.includes("lean --"),"no old-original, native, proof repair, or ref operations");
 ok(s.limits.raw_ndjson_bytes===15728640&&s.limits.controlled_console_bytes===16777216&&s.limits.raw_chunk_bytes===49152,"15MiB exact encoded export within16MiB controlled console");
 ok(order(py.slice(py.indexOf("    def export(")),["for name in order:",'new_bytes(self.out / self.spec["paths"]["export_file"]',"sys.stdout.buffer.write(raw)"]),"complete encoded output preserved before console emission");
 ok(order(py.slice(py.indexOf("def collect(")),["counts = None","request-event-*.json","for directory, dirs, names in os.walk"]),"count observation before archive hashing");
 ok(w.includes("branches: ["+s.branch+"]")&&w.includes("      - "+s.workflow.active_path)&&!w.includes(old.workflow.active_path),"separate branch-and-own-path-only workflow");
 ok(order(w,["ast.parse(", 'diagnostic_transport.py" preflight','diagnostic_transport.py" run','diagnostic_transport.py" collect',"actions/upload-artifact@v4"]),"source/AST/preflight then request then collection/upload");
 ok((w.match(/if: always\(\)/g)||[]).length===2&&(w.match(/actions\/upload-artifact@v4/g)||[]).length===1&&w.includes("compression-level: 0")&&w.includes("include-hidden-files: true"),"always upload exact whole or partial custody once");
 ok(w.includes(map.controller.after_identity.computed_git_blob)&&w.includes(map.spec.after_identity.computed_git_blob),"workflow exact source pins");
 const aliases={spec:s,"self.spec":s,p:s.original,w:s.workflow,lim:s.limits,c:s.current_job_metadata},chains=new Map();
 for(const m of py.matchAll(/\b(self\.spec|spec|p|w|lim|c)((?:\["[^"]+"\])+)/g))chains.set(m[0],[m[1],Array.from(m[2].matchAll(/\["([^"]+)"\]/g),x=>x[1])]);
 for(const [label,[alias,keys]] of chains){let value=aliases[alias];for(const k of keys){ok(value!==null&&typeof value==="object"&&Object.hasOwn(value,k),"actual specification path "+label+" / "+k);value=value[k];}}
 ok(input.qualifications.python_ast_execution===false&&input.qualifications.controller_execution===false&&input.qualifications.provider_requests===0&&input.qualifications.native_execution===false&&input.qualifications.archive_or_raw_stage_read===false,"honest source-only/unread-original qualification");
 return {schema:"p196-original302-diagnostic-source-checks-v1",status:"PASS_SOURCE_ONLY",total:checks.length,checks,selected:files.map(f=>({path:f.path,...f.after_identity})),scope:{current_direct_request_limit:1,prior_failed_connector_requests:1,native_processes:0,original_regular_files:204,original_native_stages:12,activation_paths:2,console_limit_bytes:16777216},python_or_ast_executed:false,original_payload_acquired:false,native_executed:false};
}
