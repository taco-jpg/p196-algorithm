function verifyOriginal302DiagnosticPeer(I) {
"use strict";
const A=JSON.parse(I.author_input_text), X=JSON.parse(I.author_index_text);
const U=Function(A.byte_utility+";return P196RawDataBytes;")();
const id=s=>U.rawIdentity(U.utf8Encode(s));
const canonical=x=>Array.isArray(x)?x.map(canonical):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canonical(x[k])])):x;
const eq=(a,b)=>JSON.stringify(canonical(a))===JSON.stringify(canonical(b));
const checks=[];
function ok(name,value){if(!value)throw new Error(name);checks.push({name,status:"PASS"});}
function has(name,body,...parts){ok(name,parts.every(s=>body.includes(s)));}
function ordered(name,body,parts){let p=-1;ok(name,parts.every(s=>{const q=body.indexOf(s,p+1);if(q<0)return false;p=q;return true;}));}
function pin(name,body,expected){const r=id(body);ok(name,r.bytes===expected.bytes&&r.sha256===expected.sha256&&r.computed_git_blob===expected.computed_git_blob);}
function sha(name,body,expected){ok(name,id(body).computed_git_blob===expected);}
function functions(source){const all=[...source.matchAll(/^([ ]*)(?:def|class) ([A-Za-z_][A-Za-z_0-9]*)[^\n]*\n/gm)], out={};for(let n=0;n<all.length;n++){const x=all[n],next=all.slice(n+1).find(y=>y[1].length<=x[1].length);out[x[2]]=source.slice(x.index,next?next.index:source.length);}return out;}
const R=A.inverse,F=Object.fromEntries(R.files.map(f=>[f.key,f.after])),P=functions(F.controller),S=JSON.parse(F.spec),B=JSON.parse(F.activation);
const pinned={controller:"70f5e0b2796d6cabaefbd4f1403ab0d5fe9c8d09",spec:"301ee6f60887bc0e235d3e2f8d2f08fb95970791",workflow:"cc6df9bbaf5e7bdf2e4ae44305dbc2db32e001a7",activation:"3cd9db8d0024f82f4fa0722abbd5e79b5ce5c21a"};
sha("complete immutable author input",I.author_input_text,"3637d2956dad1b730cae88d24f8191f83395e014");
sha("complete final author index",I.author_index_text,"5fe19c07e33b8b88f5b911021dc98f696c8a1ee0");
sha("complete author verifier",I.author_verifier_text,"c8677a61c598a61415a74f6d16a1c5e18bb62440");
sha("complete author result",I.author_checks_text,"00dd4c6b92728492d01813e7ed55eba3338af8aa");
sha("full inverse raw identity",JSON.stringify(R,null,2)+"\n","74a139348b99e6a47aaf520a3225317c0c765d47");
ok("four selected complete runtime files",R.files.length===4&&new Set(R.files.map(f=>f.key)).size===4);
for(const f of R.files){sha("selected "+f.key,f.after,pinned[f.key]);pin("selected full identity "+f.key,f.after,f.after_identity);ok("whole creation base "+f.key,f.before===null);}
for(const [k,h] of Object.entries(A.historical))pin("preserved complete historical body "+k,h.body,h.identity);
const old=Object.fromEntries(R.initial_files.map(f=>[f.key,f.after]));
ok("four complete original creations",R.initial_files.length===4&&R.stages.length===4);
for(const st of R.stages){const f=R.initial_files.find(f=>f.path===st.path);ok("literal creation "+f.key,st.kind==="CREATE_COMPLETE_FILE"&&st.before===null&&st.offset===0&&st.inserted_bytes===id(f.after).bytes&&st.after_git===id(f.after).computed_git_blob);pin("initial identity "+f.key,f.after,f.after_identity);}
ok("five bounded visibility replacements",R.visibility_correction.length===5);
let text=old.controller;
for(const [n,s] of R.visibility_correction.entries()){
 pin("visibility preimage "+n,text,s.before_identity);
 ok("visibility exact old span "+n,text.slice(s.position_utf16,s.position_utf16+s.old.length)===s.old);
 const next=text.slice(0,s.position_utf16)+s.new+text.slice(s.position_utf16+s.old.length);
 pin("visibility postimage "+n,next,s.after_identity);
 const back=next.slice(0,s.position_utf16)+s.old+next.slice(s.position_utf16+s.new.length);
 ok("visibility inverse "+n,back===text);text=next;
}
ok("visibility final selected controller",text===F.controller);
ok("unchanged original spec",old.spec===F.spec);
ok("two downstream pin files only",eq(R.pin_propagations.map(x=>x.key).sort(),["activation","workflow"]));
for(const q of R.pin_propagations)ok("exact downstream propagation "+q.key,q.before===old[q.key]&&q.after===F[q.key]);
ok("workflow propagation only controller pin",old.workflow.replaceAll("dcc5b680ad51056f7b63d5e5bb15fe343e46d951",pinned.controller)===F.workflow);
ok("activation propagation only selected controller/workflow",old.activation.replaceAll("dcc5b680ad51056f7b63d5e5bb15fe343e46d951",pinned.controller).replaceAll("0276b47e45d47874e0898bc792135883fb2be903",pinned.workflow)===F.activation);
const oldP=functions(old.controller);
for(const k of Object.keys(oldP).filter(k=>!["DiagnosticTransport","export","run"].includes(k)))ok("unchanged inherited source function "+k,P[k]===oldP[k]);
ok("eight publication bodies plus one index",X.publication_records.length===8&&X.publication_paths_including_index===9);
const pubBodies={...F,inverse:JSON.stringify(R,null,2)+"\n",author_input:I.author_input_text,verifier:I.author_verifier_text,checks:I.author_checks_text};
for(const p of X.publication_records){pin("published exact body "+p.key,pubBodies[p.key],p);ok("publication in owned packet "+p.key,p.path.startsWith(S.workflow.packet_directory+"/")&&!p.path.includes(".."));}
ok("all selected runtime index records exact",eq(X.selected_runtime,X.publication_records.filter(p=>pinned[p.key])));
ok("base and actual future authority null",Object.values(S.future).every(x=>x===null)&&B.base_commit===null&&B.root_source_review===null&&B.fresh_room_clearance===null);
ok("inactive binding state and fixed pins",B.state==="INACTIVE_SOURCE_ONLY"&&B.controller_git_blob===pinned.controller&&B.spec_git_blob===pinned.spec&&B.workflow_git_blob===pinned.workflow);
ok("exact two activation paths",eq(X.activation.exact_paths.map(x=>[x.path,x.status]),[[S.workflow.active_path,"A"],[S.workflow.activation_path,"M"]]));
ok("author result all325 pass",JSON.parse(I.author_checks_text).total===325&&JSON.parse(I.author_checks_text).status==="PASS_SOURCE_ONLY"&&JSON.parse(I.author_checks_text).checks.length===325);
ok("one observed byte-exact author reproduction",I.author_reproduction.executions===1&&I.author_reproduction.exact===true&&I.author_reproduction.result_text===I.author_checks_text);
const H=A.historical,prior=JSON.parse(H.prior_failed_acquisition.body),attempt=JSON.parse(H.attempt.body);
ok("actual prior failed connector exactly one",prior.request.request_count===1&&prior.request.artifact_id===17942371062&&prior.provider_result.error_code==="UNKNOWN"&&prior.local_archive_created===false&&prior.complete_original_acquired===false&&prior.retry_performed===false);
ok("prior failure body retained literally",eq(S.lineage.prior_failure_body,prior)&&S.lineage.prior_failure.computed_git_blob===id(H.prior_failed_acquisition.body).computed_git_blob);
ok("one historical plus one new request lineage",S.lineage.prior_connector_requests===1&&S.lineage.current_direct_archive_request_limit===1&&S.lineage.maximum_combined_requests===2&&B.prior_connector_requests===1&&B.current_direct_request_limit===1);
ok("fresh Root room clearance remains required",S.lineage.fresh_root_room_clearance_required===true&&B.fresh_room_clearance===null);
ok("exact original source and numeric run/job",S.original.source_commit==="8f5ab1e70d42ee7df434865ea1324dbe2e20fe89"&&S.original.run_id===52024747660&&S.original.job_id===160857036726);
ok("exact sole original302 artifact",eq(S.original.artifact,{id:17942371062,bytes:3241965745,sha256:"f88b2b05c5344afe09a91481973bd17a61a8d977e48d940dbde83dff51599839"}));
ok("203 original payloads plus binding204",S.original.binding.payload_files===203&&S.original.binding.regular_files===204&&S.original.binding.computed_git_blob==="6c0e010da83e43829bddb3c77ab84ceabf062cb2"&&S.original.binding.bytes===53332);
ok("attempt is full pinned receipt descriptor",typeof S.original.attempt==="object"&&S.original.attempt.computed_git_blob===H.attempt.identity.computed_git_blob&&S.original.attempt.bytes===10026);
ok("original actual attempt failed before full acceptance",attempt.status==="FAILED_NO_FULL_ACCEPTANCE"&&attempt.last_started_stage==="12-compile"&&attempt.canonical_ledger_written===false&&attempt.partial_objects_are_not_acceptance===true&&attempt.completed_stage_records.length===12);
ok("twelve exact stage descriptors",S.original.stage_rows.length===12);
for(const [n,r] of S.original.stage_rows.entries()){const d=attempt.completed_stage_records[n];ok("observed original stage "+r.name,["name","module","classification","kind","status"].every(k=>d[k]===r[k])&&r.member==="child/evidence/stage-results/"+r.name+".json"&&r.process_directory==="child/evidence/stages/"+r.name);ok("observed stage raw identity "+r.name,r.record.bytes===d.record.bytes&&r.record.sha256===d.record.sha256&&r.record.computed_git_blob===d.record.git_blob);}
ok("stage12 exact failure receipt identity",S.original.stage_rows[11].status==="FAILED"&&S.original.stage_rows[11].record.computed_git_blob==="7c1405bd2b37fa8a28c7feedcb76333ee7642206");
ok("forty-five original context texts and two wrapper streams",Object.keys(S.original.context_texts).length===45&&Object.keys(S.original.wrapper_streams).length===2);
let paths=new Set(S.export.required_fixed);
for(const n of [...Object.keys(S.original.context_texts),...Object.keys(S.original.wrapper_streams)])paths.add(n);
for(const r of S.original.stage_rows)for(const n of [r.member,"child/evidence/stage-inputs/"+r.name+".json",...["started.json","process-result.json","stdout.bin","stderr.bin"].map(t=>r.process_directory+"/"+t)])paths.add(n);
for(const n of ["started.json","process-result.json","stdout.bin","stderr.bin"])paths.add("child/evidence/stages/compiler-before-native/"+n);
ok("135 unique complete selected raw paths",paths.size===135&&eq([...paths].sort(),I.required_member_paths));
ok("all fixed raw paths safe and nested ZIPs excluded",[...paths].every(p=>!p.startsWith("/")&&!p.includes("\\")&&!p.split("/").includes(".."))&&Object.keys(S.original.nested_archives).every(p=>!paths.has(p)));
ok("two nested ZIPs retained inside whole302 only",eq(Object.keys(S.original.nested_archives).sort(),["child/evidence/original/original295.zip","original/runtime17786433755.zip"]));
ok("unchanged limits and encoded-console margin",S.limits.transport_wall_seconds===1200&&S.limits.download_wall_seconds===900&&S.limits.collection_wall_seconds===300&&S.limits.raw_chunk_bytes===49152&&S.limits.raw_file_bytes===12*1024*1024&&S.limits.raw_ndjson_bytes===15*1024*1024&&S.limits.controlled_console_bytes===16*1024*1024);
ok("no mathematical or old-original operations",Object.values(S.actions).every(x=>x===0));

has("current source gate binds repo push branch attempt",P.current_environment,'env.get("GITHUB_REPOSITORY") == spec["repository"]','env.get("GITHUB_EVENT_NAME") == "push"','env.get("GITHUB_REF") == "refs/heads/" + spec["branch"]','env.get("GITHUB_RUN_ATTEMPT") == "1"');
has("current workflow path and SHA bound",P.current_environment,'env.get("GITHUB_WORKFLOW_REF") ==','env.get("GITHUB_WORKFLOW_SHA") == source','env.get("GITHUB_JOB") == w["job_key"]');
has("activation exact field set and active-only state",P.source_preflight,'set(activation) == required','"ROOT_BOUND_FOR_ONE_DIRECT302_DIAGNOSTIC_REQUEST"');
has("Root base review and fresh room required before requests",P.source_preflight,'for k in ("base_commit", "root_source_review", "fresh_room_clearance")','re.fullmatch("[0-9a-f]{40}", activation[k])');
has("future hosted source AST gate",P.source_preflight,'ast.parse(self_raw.decode("utf-8"), filename="diagnostic_transport.py")');
has("active workflow equals complete inactive literal",P.source_preflight,'inactive == active and irec == crec','activation["workflow_git_blob"] == crec["computed_git_blob"]');
has("single clean parent and exact two changed paths",P.source_preflight,'== [env["source_commit"], activation["base_commit"]]','len(changes) == 5','changed == {w["active_path"]: "A", w["activation_path"]: "M"}');
has("clean tree and exact parent binding template",P.source_preflight,'["status", "--porcelain=v1", "--untracked-files=all"]','template.update(state="INACTIVE_SOURCE_ONLY", base_commit=None','root_source_review=None, fresh_room_clearance=None','Reviewed source changed after clean base');
ordered("preflight runs before transport construction",P.main,['spec, raw = load_spec()','workspace, tmp, source = source_preflight(spec, raw)','transport = DiagnosticTransport(','transport.run()']);
has("failure closes measured transport before nonzero exit",P.main,'except BaseException as error:','finally:\n        transport.close(failure)','raise SystemExit(1)');
ok("controller has only one subprocess call and it is read-only Git",(F.controller.match(/subprocess\.run\(/g)||[]).length===1&&P.git.includes('subprocess.run(["git", *args]')&&!/subprocess\.(?:Popen|call|check_call|check_output)\(/.test(F.controller));
has("relative file paths reject escape and alias",P.safe_relative,'not p.is_absolute() and str(p) == name','all(x not in ("", ".", "..") for x in p.parts)');
has("file hashing requires no-follow and stable complete fingerprint",P.file_record,'os.O_RDONLY | os.O_NOFOLLOW','fingerprint(os.fstat(stream.fileno())) == fingerprint(before)','fingerprint(before) == fingerprint(end_fd)','== fingerprint(after)');
has("writes are owned exclusive and no-follow",P.new_bytes,'os.O_EXCL','os.O_NOFOLLOW','os.fsync');
ok("no ZIP extraction bypass or delete of retained original",!/\.(?:extractall|extract)\(/.test(F.controller)&&!/\.(?:unlink|rmtree)\(/.test(F.controller));
ordered("current jobs request count saved before HTTP",P.current_job,['self.counts["current_job_metadata_requests"] == 0','self.counts["current_job_metadata_requests"] = 1','self.event("CURRENT_JOB_REQUEST_STARTED")','urllib.request.build_opener']);
has("current jobs receipt bounds and exact source join",P.current_job,'data["total_count"] == 1','len(data["jobs"]) == 1','job["run_id"] == self.source["run_id"]','"head_sha": self.source["source_commit"]','"status": "in_progress"','response.geturl() == url');
ordered("sole original request recorded before endpoint call",P.response302,['self.job_id is not None','self.counts["original302_archive_endpoint_requests"] == 0','self.counts["original302_archive_endpoint_requests"] = 1','self.event("ORIGINAL302_DIRECT_REQUEST_STARTED")','urllib.request.build_opener']);
has("exact API redirect and no retry",P.response302,'require(error.code == 302','raise RuntimeError("Original302 endpoint unexpectedly returned a direct body")');
has("redirect HTTPS and no credentials",P.response302,'parts.scheme == "https"','parts.username is None and parts.password is None and parts.port in (None, 443)');
has("storage receives no bearer",P.response302,'headers={"User-Agent": "p196-original302-diagnostic"}');
ordered("owned partial is opened before new archive request",P.acquire,['fd = os.open(partial, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW','response = self.response302(token)']);
has("stream exact original size SHA and deadline",P.acquire,'response.read(self.spec["limits"]["chunk_bytes"])','total <= art["bytes"]','total == art["bytes"] and digest.hexdigest() == art["sha256"]','download_wall_seconds');
ordered("whole exact ZIP before readonly promotion",P.acquire,['require(total == art["bytes"]','partial.chmod(0o444)','partial.rename(final)','self.archive_record = file_record']);
has("safe ZIP member inventory",P.authenticate_archive,'not info.flag_bits & 1','safe_relative(name)','name not in all_names','mode in ((0, stat.S_IFDIR) if info.is_dir() else (0, stat.S_IFREG))');
has("exact complete binding identity before parse",P.authenticate_archive,'info.file_size == p["binding"]["bytes"]','expected_record(identity(raw), p["binding"], "original host binding")','binding = json.loads');
has("binding closes every original payload",P.authenticate_archive,'binding["copied_files"] == len(binding["files"]) == p["binding"]["payload_files"]','set(members) == set(binding["files"]) | {p["binding"]["member"]}','binding["unverified_diagnostic_files"] == {}');
has("original failed-attempt status not fresh proof acceptance",P.authenticate_archive,'binding["observed_child_acceptance_present"] is False','binding["native_acceptance_claimed_by_collector"] is False','binding["original291_provider_requests"] == 0');
has("nested originals stream-authenticated without materialization",P.authenticate_archive,'nested = name in p["nested_archives"]','expected["sha256"] == fixed["sha256"]','if not nested:','if output is not None:','expected_record(actual, expected, name)');
has("member expansion and raw copy both bounded",P.authenticate_archive,'total <= lim["original_uncompressed_bytes"]','small_total <= lim["nonarchive_materialized_bytes"]','count <= info.file_size','fingerprint(path.lstat()) == stamp');
ordered("whole ZIP and all members before raw export before semantics",P.run,['self.current_job(token)','archive = self.acquire(token)','self.authenticate_archive(archive)','self.export(self.fixed_raw_members())','self.diagnostic_members()','self.remaining()','self.status = "ORIGINAL302_COMPLETE_DIAGNOSTIC_TRANSPORT"']);
ok("raw path selection is independent of semantic JSON",!P.fixed_raw_members.includes("original_json")&&!P.fixed_raw_members.includes("diagnostic_members")&&!P.fixed_raw_members.includes("json.loads"));
has("fixed raw selection includes every stage process and original input",P.fixed_raw_members,'p["context_texts"]','p["wrapper_streams"]','directory + "/process-result.json"','directory + "/stdout.bin"','directory + "/stderr.bin"','"child/evidence/stage-inputs/" + name + ".json"');
has("raw export explicitly records missing selected members",P.export,'missing = sorted(mandatory - set(self.original_files))','mandatory & set(self.original_files)','"all_mandatory_complete": not missing','"missing_required_original_paths": missing');
has("raw-only visibility never claims joined completion",P.export,'"semantic_joins_performed": False','"scope": "AUTHENTICATED_RAW_BYTE_TRANSPORT_ONLY"','"AUTHENTICATED_RAW_BYTES_EXPORTED_SEMANTIC_JOINS_PENDING"','"native_acceptance": False');
has("complete required exports precede optional files",P.export,'for name in order:','Complete mandatory diagnostics exceed the console bound','if n not in mandatory','if "12-compile" in n else 1');
ordered("complete raw export saved before console output",P.export,['self.export_record = new_bytes','new_json(self.out / self.spec["paths"]["export_index"]','self.event("COMPLETE_RAW_EXPORT_PRESERVED_BEFORE_CONSOLE")','sys.stdout.buffer.write(raw)','sys.stdout.buffer.flush()']);
has("exact encoded output cap enforced",P.export,'len(raw) == total <= budget < self.spec["limits"]["controlled_console_bytes"] - 65536');
has("raw byte chunks preserve original and part identities",P.encode_member,'expected_record(rec, record, name)','parts = max(1, (len(raw) + width - 1) // width)','block = raw[offset:offset + width]','"whole_record": record, "chunk_record": identity(block)','base64.b64encode(block).decode("ascii")');
ok("raw encoder does not parse or reserialize source bytes",!P.encode_member.includes("json.loads")&&!P.encode_member.includes("raw.decode"));
has("semantic joins remain mandatory after raw emission",P.diagnostic_members,'stage["process"] == process or','name == "12-compile" and stage["status"] == "FAILED" and stage["process"] is None','process["command"] == stage["command"]','mandatory <= set(self.original_files)');
has("stream identities checked against actual process receipts",P.diagnostic_members,'process[stream] is not None','expected_record(self.original_files[member], self.byte_pin(process[stream]), member)');
has("original process starts match actual saved commands",P.diagnostic_members,'all(process[k] == v for k, v in started.items() if k not in ("schema", "status"))','process["source_commit"] == p["source_commit"]');
has("source and attempt pins checked without transcript inference",P.diagnostic_members,'expected_record(self.original_files[name], expected, name)','attempt["canonical_ledger_written"] is False','"stage12_failure_text_inferred": False');
ordered("historical producer saves process result before failing",H.standalone.body,['write_json(stage / "process-result.json", rec)','require(passed, "Native process failed; exact raw/partial streams are retained: " + name)']);
ordered("historical outer null process explained by assignment timing",H.standalone.body,['process_receipt = None','stdout, stderr, process_receipt = self.process(name, command, cap)','"command": command, "process": process_receipt']);
has("literal original host inventory matches selected reader fields",H.host_controller.body,'"runtime_original_identity_verified"','"child295_original_identity_verified"','"child_directory_relocated_once"','"fallback_child_upload_required"','"native_acceptance_claimed_by_collector"');
ordered("collection reads actual small count before any large hashing",P.collect,['counts = None','events = sorted','counts = {k: observed[k] for k in keys}','for directory, dirs, names in os.walk','record = file_record']);
has("unknown requests are null not fabricated zero",P.collect,'"current_request_counts_known": counts is not None','"combined302_requests": None if counts is None else 1 + counts["original302_archive_endpoint_requests"]');
has("collector complete and partial output custody",P.collect,'"UNVERIFIED_DIAGNOSTIC_BYTES"','"retained_in_output": True','"unverified_partial_member"','"whole_original302_verified": complete_zip','"native_acceptance": False');
ok("collector makes no network or native request",!/(urllib|subprocess|response302|\.acquire\()/.test(P.collect));
has("failure close retains original and export records",P.close,'"FAILED_OR_PARTIAL_DIAGNOSTIC_TRANSPORT"','"whole_original_record": self.archive_record','"raw_export_record": self.export_record','"all_originals_remain_in_output": True');
ok("small failure receipt does not reuse expired work deadline",!P.close.includes("self.remaining("));
has("workflow own branch and one path trigger",F.workflow,'branches: [research/serotine90-zero-gap-predecessor-20261224]','paths:\n      - .github/workflows/serotine90-original302-diagnostic-transport.yml\npermissions:');
has("readonly permissions and no cancellation",F.workflow,'contents: read\n  actions: read','cancel-in-progress: false','fetch-depth: 2');
has("workflow sparse includes packet and instructions",F.workflow,'**/AGENTS.md','/research/checkpoints/serotine90-zero-gap-predecessor/original302-diagnostic-transport/');
ordered("workflow static and activation gates before request step",F.workflow,['Authenticate exact source and the two-path diagnostic activation before requests','ast.parse(raw.decode("utf-8"), filename=name)','diagnostic_transport.py" preflight','Acquire original302 once','diagnostic_transport.py" run']);
has("exact wall CPU and memory limits",F.workflow,'timeout-minutes: 60','ulimit -v 8388608','ulimit -t 1200','--kill-after=5s 1260s','ulimit -t 300','--kill-after=5s 330s');
ok("collection and upload both always",(F.workflow.match(/if: always\(\)/g)||[]).length===2);
has("upload preserves full original output with no recompression",F.workflow,'include-hidden-files: true','if-no-files-found: error','retention-days: 30','compression-level: 0','p196-original302-diagnostic-transport-evidence');
ok("all modeled operations remain source-only",A.qualifications.python_ast_execution===false&&A.qualifications.controller_execution===false&&A.qualifications.provider_requests===0&&A.qualifications.native_execution===false&&A.qualifications.archive_or_raw_stage_read===false);
return {schema:"p196-original302-diagnostic-independent-source-peer-v1",status:"PASS_SOURCE_ONLY_NO_REMAINING_CORRECTION",total:checks.length,checks,selected:pinned,author_reproduction:{checks:325,byte_exact:true,executions_observed:1},inverse:{whole_initial_creations:4,visibility_spans:5,pin_propagations:2},scope:{required_raw_paths:paths.size,original_files:204,prior_connector_requests:1,new_direct_request_limit:1,raw_encoded_limit:15728640,total_controlled_console_limit:16777216},python_ast_or_controller_executed:false,original_archive_or_stage_bytes_acquired:false,native_or_provider_or_ref_actions:0};
}
