
function verifyOldestAuditRetained356HostSource(input, U) {
  "use strict";
  const checks = [];
  function check(name, ok) { if (!ok) throw new Error(name); checks.push(name); }
  function same(a,b) { return U.equalLosslessValues(a,b); }
  function eq(name,a,b) { check(name,same(a,b)); }
  function id(raw) { return U.rawIdentity(U.utf8Encode(raw,U.LIMITS.logical_record_bytes)); }
  function pin(r) {
    if (!r || typeof r !== "object") throw new Error("Missing byte identity");
    const sizes = ["bytes","size"].filter(k=>k in r).map(k=>r[k]);
    const hashes = ["computed_git_blob","git_blob"].filter(k=>k in r).map(k=>r[k]);
    if (!sizes.length || !sizes.every(n=>Number.isSafeInteger(n)&&n>=0&&n===sizes[0]) ||
        !hashes.length || !hashes.every(h=>h===hashes[0]&&/^[0-9a-f]{40}$/.test(h)) ||
        !/^[0-9a-f]{64}$/.test(r.sha256)) throw new Error("Conflicting or incomplete byte identity");
    return {bytes:sizes[0],computed_git_blob:hashes[0],sha256:r.sha256};
  }
  function auth(name,x) { check(name+" full text",typeof x.raw==="string"); eq(name+" whole byte identity",id(x.raw),pin(x.record)); return x.raw; }
  check("Input schema",input.schema==="p196-original18-oldest-audit-retained356-complete-source-input-v1");
  auth("Complete inverse",input.inverse);
  auth("Byte utility",input.utility);
  auth("Static function boundary reader",input.function_parser);
  const parse = Function("return ("+input.function_parser.raw+");")();
  const inverse=JSON.parse(input.inverse.raw), files={}, pairs=inverse.pairs;
  eq("Complete fifteen pair inverse count",pairs.length,15);
  eq("Four whole mutations and eleven literal copies",inverse.counts,{complete_pairs:15,whole_mutations:4,literal_copies:11});
  function applyStage(raw,stage,reverse) {
    const old=reverse?stage.new:stage.old, replacement=reverse?stage.old:stage.new;
    const positions=stage.positions.map((p,j)=>reverse?p+j*(stage.new.length-stage.old.length):p);
    let next=raw;
    for(let j=positions.length-1;j>=0;j--) {
      const p=positions[j];
      if(next.slice(p,p+old.length)!==old) throw new Error("Positioned span mismatch "+stage.label);
      next=next.slice(0,p)+replacement+next.slice(p+old.length);
    }
    return next;
  }
  for(const pair of pairs) {
    const a=auth("Before "+pair.path,pair.before),b=auth("After "+pair.path,pair.after);
    let f=a;
    for(const stage of pair.stages) f=applyStage(f,stage,false);
    check("Forward whole pair "+pair.path,f===b);
    let r=b;
    for(const stage of [...pair.stages].reverse()) r=applyStage(r,stage,true);
    check("Reverse whole pair "+pair.path,r===a);
    if(!pair.stages.length)check("Literal copy "+pair.path,a===b);
    check("Unique safe runtime path "+pair.path,!files[pair.path]&&!pair.path.startsWith("/")&&!pair.path.split("/").some(x=>!x||x==="."||x===".."));
    files[pair.path]=pair.after;
  }
  const d=input.directory,n=input.native_directory;
  const H=files[d+"/oldest_audit_host.py"],S=files[d+"/host-spec.json"],W=files[d+"/workflow.inactive.yml"],B=files[d+"/run-activation.json"];
  eq("Selected host Git",H.record.computed_git_blob,"0308853b93a74551021aabdc33bf173dd85cb0d0");
  eq("Selected spec Git",S.record.computed_git_blob,"a9e8247264858468b771513e954f2660f15f9950");
  eq("Selected workflow Git",W.record.computed_git_blob,"ab957a79f2c8fa41c0e1120b3038a88ebb4c1386");
  eq("Selected inactive Git",B.record.computed_git_blob,"cfdd0bfe47216052af17dad63d756ce65654ef7c");
  const s=JSON.parse(S.raw), b=JSON.parse(B.raw), c=JSON.parse(files[n+"/scope.json"].raw);
  const component=files[n+"/original18_oldest_audit_resume.py"].raw;
  const nativeInactive=JSON.parse(files[n+"/run-binding.inactive.json"].raw);
  const fn=(raw,name,indent=0)=>{const found=parse(raw).filter(f=>f.name===name&&f.indent===indent);if(found.length!==1)throw new Error("Static function boundary "+name);return found[0].body;};
  const has=(name,raw,text)=>check(name,raw.includes(text));
  const ordered=(name,raw,terms)=>{let p=-1;for(const t of terms){const q=raw.indexOf(t,p+1);if(q<0)throw new Error(name+" missing "+t);p=q;}check(name,true);};
  check("Complete immutable host spec pin",H.raw.includes('SPEC_GIT = "'+S.record.computed_git_blob+'"'));
  eq("All eleven dependencies selected",s.source_files.length,11);
  for(const row of s.source_files){check("Present dependency "+row.path,!!files[row.path]);eq("Literal dependency "+row.path,pin(row),pin(files[row.path].record));}
  eq("Only four outer files outside selected dependencies",Object.keys(files).filter(p=>!s.source_files.some(r=>r.path===p)).sort(),[d+"/host-spec.json",d+"/oldest_audit_host.py",d+"/run-activation.json",d+"/workflow.inactive.yml"].sort());
  eq("Native controller unchanged",s.component.controller.computed_git_blob,"6d494e5b926c8b71a9022448b24c38aebcb952fa");
  eq("Native scope unchanged",s.component.scope.computed_git_blob,"164b834247ad4e7163eb16ce0d80c6c763670dd0");
  eq("Native inactive unchanged",s.component.inactive_binding.computed_git_blob,"0bcdccbe7d0fe8f9b7ea979effc433fe29259e70");
  eq("Exact one audit native counts",s.component.native_counts,c.counts);
  eq("Native resource limits literal",s.native_limits,c.limits);
  eq("Native runtime literal",s.runtime,c.runtime);
  eq("Group cap1200",s.native_group_caps,{wall_seconds:1200,cpu_seconds:1200});
  eq("Prior cumulative debit1000/894",s.native_prior_debits,{wall_seconds:1000,cpu_seconds:894});
  check("No native deadline expansion",s.native_limits.virtual_memory_bytes===8589934592&&s.native_limits.per_audit_wall_seconds===60&&s.native_limits.cleanup_wall_seconds===3&&s.native_limits.threads===1);
  eq("Direct input count",c.input_contract.total_files,156);
  eq("No runtime ZIP duplicated in native input",c.input_contract.runtime_zip_files,0);
  eq("One unchanged source",s.component.native_counts.source_compiles,0);
  eq("No same-object replay",s.component.native_counts.same_object_replays,0);
  eq("One full18 audit",s.component.native_counts.explicit_arguments,18);
  eq("One stage",s.component.native_counts.native_stages,1);


  const parent=s.parent;
  eq("Exact original356 tuple",c.original356.execution,Object.fromEntries(["source_commit","base_commit","run_id","job_id","attempt"].map(k=>[k,parent[k]])));
  eq("Only current356 endpoint",parent.artifact,{id:17969286790,bytes:5356322182,sha256:"d704058478c6534de4b121e0158fc533d6218eedd1dffeee92026ed98ccca7ce"});
  eq("Exact original primary binding",parent.binding_record,{bytes:608115,computed_git_blob:"62c0a08065e348f6f08c83a80b6031b38cd1e036",sha256:"cd2c740e55caa14d69900a32fa60851ab718a44360307b3103c3ad98c47bed20"});
  check("1755 payloads plus binding",parent.payload_files===1755&&parent.regular_files===1756);
  check("Finite whole-current/output bounds",s.limits.parent_max_archive_bytes===10737418240&&s.limits.parent_expanded_bytes===10737418240&&s.limits.collection_total_bytes===12884901888&&parent.artifact.bytes<s.limits.parent_max_archive_bytes);
  check("Finite streaming/time/member bounds",s.limits.chunk_bytes===1048576&&s.limits.parent_zip_entries===8192&&s.limits.prepare_wall_seconds===1800&&s.limits.download_wall_seconds===900&&s.limits.collection_wall_seconds===600);
  const root=JSON.parse(files[parent.root_admission_file].raw),peer=JSON.parse(files[parent.peer_admission_file].raw);
  eq("Exact Root356 authority",parent.root_admission_record,pin(files[parent.root_admission_file].record));
  eq("Exact independent356 authority",parent.independent_review_record,pin(files[parent.peer_admission_file].record));
  eq("Root partial prefix status",root.status,"ACCEPTED_ORIGINAL356_TWO_MODULE_FOUR_ENDPOINT_PREFIX");
  eq("Root pending Oldest qualification",root.authority_status,"ROOT_AND_PEER_VALIDATED_TWO_PREFIX_MODULES_AND_OLDEST_COMPILE_REPLAY_AUDIT_PENDING");
  check("No whole failed-batch admission",root.whole_batch_accepted===false);
  eq("Independent pending Oldest status",peer.status,"PASS_INDEPENDENT_COMPLETED_TWO_MODULE_PREFIX_OLDEST_NOT_ADMITTED");
  eq("Accepted prefix33/86",root.accepted_context_counts,{objects:33,files:86});
  eq("Original provisional34/89",root.original_provisional_context_counts,{objects:34,files:89});
  eq("Original Oldest source/replay object",pin(root.provisional_oldest.record),{bytes:14029144,computed_git_blob:"3840a85245f47c491d7218bfc60d121015e8277a",sha256:"e37d7de92af25f4703a2261b21eab0428302fb06152f4930b630b048c680a16f"});
  check("Oldest full endpoint remains pending",root.provisional_oldest.full_endpoint_admitted===false&&root.provisional_oldest.source_replay_reruns_required===0);
  check("Future host activation remains NULL",b.state==="INACTIVE_SOURCE_ONLY"&&b.base_commit===null&&b.root_host_review===null&&b.fresh_carrier_clearance===null);
  check("Future execution and output remain NULL",Object.values(s.future).every(v=>v===null));
  check("Native inactive execution/authority slots remain NULL",["source_commit","base_commit","run_id","job_id","attempt","parent_root_admission_record","parent_independent_review_record","host_parent_validation_record","input_root","runtime_root","whole_current_carrier_custody"].every(k=>nativeInactive[k]===null));
  check("Native inactive state preserved",nativeInactive.state==="INACTIVE_ORIGINAL356_AUDIT_ONLY_CURRENT_EXECUTION_UNBOUND");
  eq("Outer exact activation source/workflow pins",[b.spec_git_blob,b.controller_git_blob,b.workflow_git_blob],[S.record.computed_git_blob,H.record.computed_git_blob,W.record.computed_git_blob]);
  eq("One parent artifact in activation",b.parent_artifact_id,17969286790);
  const originals=input.genuine_native_originals, nativeTexts={};
  eq("Complete genuine64 set",Object.keys(originals).sort(),Object.keys(parent.native_original_records).sort());
  for(const [member,r] of Object.entries(originals)) {
    const bytes=U.decodeCanonicalBase64(r.base64,r.record.bytes);
    eq("Complete genuine original bytes "+member,U.rawIdentity(bytes),pin(r.record));
    eq("Native selected original "+member,pin(r.record),pin(parent.native_original_records[member]));
    nativeTexts[member]=U.utf8Decode(bytes);
  }
  eq("Native component original list",Object.fromEntries(c.original_files.map(r=>[r.member,pin(r.record)])),parent.native_original_records);
  const compile=JSON.parse(nativeTexts["stage-results/07-compile.json"]);
  const replay=JSON.parse(nativeTexts["stage-results/08-replay.json"]);
  const failed=JSON.parse(nativeTexts["stage-results/09-audit.json"]);
  check("Original source compilation and replay passed",compile.status==="PASS"&&replay.status==="PASS");
  check("Original failed09 NULL fields retained",failed.status==="FAILED"&&failed.process===null&&failed.context_after===null);
  eq("All89 original physical byte identities",Object.fromEntries(Object.entries(replay.context_after).map(([k,v])=>[k,pin(v)])),parent.context_records);
  eq("All89 native restoration byte identities",Object.fromEntries(Object.entries(c.original_context_projection).map(([k,v])=>[k,pin(v)])),parent.context_records);
  check("34 original object paths",Object.keys(parent.context_records).filter(p=>p.endsWith(".olean")).length===34);
  const oldAudit=c.targets[0].context_audit, oldSource=c.targets[0].context_source;
  eq("Original source exact9a4af",pin(c.original_context_projection[oldSource]).computed_git_blob,"9a4afcdee918bf435a4b7f03c88b5c27d1ff2167");
  eq("Original audit exactf8550",pin(c.original_context_projection[oldAudit]).computed_git_blob,"f8550ed8b47a98f846aef6e4bf49f6e6763fd44a");
  eq("Only corrected audit selected",pin(c.revised_context_projection[oldAudit]).computed_git_blob,"6ddfbd6fa6c44aaef4e22f26887d9a8a6e1237ea");
  eq("All other88 restoration identities literal",Object.fromEntries(Object.entries(c.revised_context_projection).filter(([k])=>k!==oldAudit)),Object.fromEntries(Object.entries(c.original_context_projection).filter(([k])=>k!==oldAudit)));
  auth("Exact Root genuine host boundary result",input.original_host_check);
  const hc=JSON.parse(input.original_host_check.raw);
  eq("Root genuine356 binding originals",Object.fromEntries(hc.current_original_bindings.map(r=>[r.member,r.record])),s.producer.original_component_binding_records);
  const oldSpec=JSON.parse(pairs.find(p=>p.path===d+"/host-spec.json").before.raw);
  eq("Exact old producer count/scope",s.producer.native_scope,oldSpec.component.unchanged_scope);
  eq("Historical prior662/605 preserved only as producer history",s.producer.native_prior_debits,oldSpec.component.native_prior_debits);
  const oldRecords=Object.fromEntries(oldSpec.source_files.map(r=>[r.path,pin(r)]));
  for(const [k,path] of [["oldest_audit_host.py",oldSpec.workflow.controller_path],["host-spec.json",oldSpec.workflow.spec_path],["workflow.inactive.yml",oldSpec.workflow.inactive_path]])oldRecords[path]=pin(pairs.find(p=>p.path===d+"/"+k).before.record);
  eq("Full110 original producer source closure",s.producer.source_records,oldRecords);
  check("Original source metadata count110",Object.keys(oldRecords).length===110);


  const pre=fn(H.raw,"source_preflight"),bound=fn(H.raw,"require_bound"),run=fn(H.raw,"run",4);
  ordered("Preflight authority, activation, exact source, import gates",pre,["require_bound(spec)","activation,_,arec=read_json","changed ==","records={","for row in spec[\"source_files\"]","ast.parse","component=verified_module","scope,scope_raw=component.load_spec()","runtime_helper=verified_module"]);
  has("Exact two-path activation",pre,'changed == {w["active_path"]:"A",w["activation_path"]:"M"}');
  has("Single clean-base parent",pre,'== [source["source_commit"],activation["base_commit"]]');
  has("Dirty source checkout rejected",pre,'["status","--porcelain=v1","--untracked-files=all"]');
  has("Full clean-base source readback",pre,'activation["base_commit"]+":"+path');
  has("Inactive base body authenticated",pre,'state="INACTIVE_SOURCE_ONLY",base_commit=None,root_host_review=None,fresh_carrier_clearance=None');
  has("Hosted AST gate encoded",pre,'ast.parse(body.decode("utf-8"),filename=str(path))');
  has("Native scope imported before intake",pre,'scope,scope_raw=component.load_spec()');
  has("Native and host direct156 byte sets compared",pre,'scope["input_contract"]["total_files"] == 156');
  check("No provider operation in preflight",!/\.acquire\(|\.current_job\(|\.response_parent\(|\.open\(/.test(pre));
  ordered("Sole intake after current job and before native",run,["require_bound(self.spec)","self.current_job(token)","path=self.acquire(token)","self.authenticate_current356(path)","self.execute_component()"]);
  const main=fn(H.raw,"main");
  ordered("Source preflight before host construction and intake",main,["source_preflight(spec,raw)","host=OldestAuditHost","host.run()"]);
  has("Binding authority fail closed",bound,'spec["component"]["authority_bound"] is True');
  const tr=files[s.transport.path].raw;
  eq("Transport unchanged cfac",files[s.transport.path].record.computed_git_blob,"cfacdfe98ddd58095f33d78d23ab0fdf83ac8ed5");
  const response=fn(tr,"response_parent",4),acquire=fn(tr,"acquire",4),job=fn(tr,"current_job",4),stream=fn(tr,"stream_member",4),zip=fn(tr,"zip_members",4);
  has("One current metadata request",job,'self.counts["current_job_metadata_requests"] == 0');
  has("One current artifact endpoint request",response,'self.counts["parent_archive_endpoint_requests"] == 0');
  has("Endpoint from exact selected current artifact",response,'str(self.spec["parent"]["artifact"]["id"])');
  has("Metadata saved before binding",job,'partial.rename(final)');
  has("Single storage transfer counted",response,'self.counts["parent_storage_transfers"] = 1');
  has("Storage receives no bearer header",response,'headers={"User-Agent": "p196-original18-remaining5"}');
  has("No signed URL recorded",response,'Neither the signed URL nor the bearer token is recorded');
  has("Whole archive exact bytes and SHA before rename",acquire,'total == art["bytes"] and digest.hexdigest() == art["sha256"]');
  has("Partial body retained",acquire,'self.spec["paths"]["partial"]');
  has("Encrypted duplicate and ambiguous ZIP rejected",zip,'name not in names and not info.flag_bits & 1');
  has("Special ZIP leaf rejected",zip,'kind in ((0, stat.S_IFDIR) if info.is_dir() else (0, stat.S_IFREG))');
  has("ZIP file/directory collisions rejected",zip,'not (set(members) & directories)');
  has("Bounded streaming all member bytes",stream,'count <= info.file_size');
  has("Full streamed member identity including Git",stream,'expected_record(rec, projected(expected), info.filename)');
  const auth356=fn(H.raw,"authenticate_current356",4);
  ordered("Whole identity before member authentication",auth356,["self.archive_record[\"sha256\"] == p[\"artifact\"][\"sha256\"]","zipfile.ZipFile(path","self.read_member","set(members) ==","self.stream_member"]);
  has("Exact inventory member bijection",auth356,'set(members) == {prefix+name for name in files}|{bname}');
  has("Expanded equality and finite bound",auth356,'expanded == sum(x.file_size for x in members.values()) and expanded <= lim["parent_expanded_bytes"]');
  has("Every whole356 payload streamed in physical order",auth356,'for name in sorted(files,key=lambda x:members[prefix+x].header_offset)');
  has("Exact context89 projection",auth356,'context_names == p["context_records"] and len(context_names) == 89');
  has("Only current89+64 selected",auth356,'len(selected) == 153');
  has("Exact direct R95 member",auth356,'binding["exact_runtime_zip_retained"] == files[runtime_name]');
  has("Original source110 closure compared",auth356,'source["source_records"] == self.spec["producer"]["source_records"]');
  has("Failed batch acceptance absent",auth356,'binding["observed_remaining3_acceptance"] is None');
  has("Failed09 original process/context NULL checked",auth356,'failed["status"] == "FAILED" and failed["context_after"] is None and failed["process"] is None');
  has("Whole old outcome preserved",auth356,'"oldest_full18_audit_admitted":False,"remaining3_full_batch_admitted":False');
  has("Exact input156 after authority copies",auth356,'actual == set(self.input_records) and len(actual) == 156');
  has("Atomic selected input relocation",auth356,'os.rename(stage_root,final)');
  check("No nested history extraction method in new controller",!/\.(?:authenticate314|authenticate311|authenticate_original|materialize_compact|extract_compact)\(/.test(H.raw));
  check("Only one outer current archive ZipFile in new controller",(H.raw.match(/zipfile\.ZipFile\(/g)||[]).length===1);
  const producerHost=pairs.find(p=>p.path===d+"/oldest_audit_host.py").before.raw;
  const producerCollect=fn(producerHost,"collect"), producerClose=fn(producerHost,"close",4);
  const bindingReads=[...new Set([...auth356.matchAll(/\bbinding\["([^"]+)"\]/g)].map(m=>m[1]))];
  for(const key of bindingReads)check("Literal producer binding field "+key,producerCollect.includes('"'+key+'":'));
  const resultReads=[...new Set([...auth356.matchAll(/\bresult\["([^"]+)"\]/g)].map(m=>m[1]))];
  for(const key of resultReads)check("Literal producer result field "+key,producerClose.includes('"'+key+'":'));
  const mat=fn(H.raw,"materialize_runtime",4);
  ordered("Direct local R95 restoration",mat,["self.parent_authenticated","file_record(target","self.runtime_helper.RuntimeBootstrap","helper.extract_runtime(target)"]);
  has("No runtime endpoint",mat,'helper.counts={"runtime_archive_endpoint_request_attempts":0}');
  has("Exact runtime helper literal",H.raw,'runtime_helper=verified_module');
  eq("Exact R95 helper identity",files[s.runtime_helper.path].record.computed_git_blob,"9508f5a49a780be7e3a6f3bc698c6cf46ebae62c");
  eq("R95 manifest and count",[s.runtime.manifest_sha256,s.runtime.regular_file_count],["7154b71e041de76d279a6c899c8d9114d44f21c5232816535e91bec44c7750c9",4672]);


  const bind=fn(H.raw,"component_binding",4),execute=fn(H.raw,"execute_component",4);
  has("Four-argument direct native constructor",execute,'self.component.Original18OldestAuditResume(self.scope,self.scope_raw,binding,raw)');
  has("Correct native binding validator argument order",bind,'self.component.check_binding(binding,self.scope)');
  has("Workflow job key supplied to GITHUB_JOB comparison",bind,'job_name=self.spec["workflow"]["job_key"]');
  has("Exact current Root source review",bind,'root_input_review=self.source["root_host_review"]');
  has("Only current whole356 custody supplied",bind,'whole_current_carrier_custody=str(self.out/self.spec["paths"]["archive"])');
  has("Past root/peer complete original records supplied",bind,'parent_root_admission_record=native_record(self.spec["parent"]["root_admission_record"])');
  has("Same original bindings no path reconstruction",bind,'new_bytes(self.out/"receipts/materialized-component-binding.json",raw,self.out,readonly=True)');
  ordered("Native execution closes genuine receipts on failure",execute,["gate.run()","except BaseException","gate.close_receipt(failure)","require(failure is None and not gate.export_errors"]);
  check("Outer host has no direct native compile/replay stage",!/\b(?:stage|lean_command|replay_command|run_stage)\(/.test(H.raw));
  const nativeRun=fn(component,"run",4),engine=files[n+"/helpers/standalone_gate.py"].raw;
  has("Native only current one audit call",nativeRun,'self.stage(1, "audit", row, "CURRENT356_AUDIT_ONLY_COMPLETION")');
  check("No native compile/replay call",(nativeRun.match(/self\.stage\(/g)||[]).length===1&&!nativeRun.includes('"compile"')&&!nativeRun.includes('"replay"'));
  has("Genuine original compilation axioms compared",nativeRun,'observed == self.original_compile_axioms');
  has("Both compiler observations preserved",nativeRun,'set(self.compiler_records) == {"before-native", "after-native"}');
  has("Complete original carrier rehash branch",fn(engine,"protected_unchanged",4),'file_record(self.carrier_path, old["bytes"]) == old');
  has("Native final full protected check",nativeRun,'self.protected_unchanged(full=True)');
  has("Exact full restored epoch equality",nativeRun,'final == self.initial_context and self.objects == self.initial_objects');
  has("No native object creation",nativeRun,'"new_object_files": 0');
  const prep=fn(component,"prepare",4);
  has("Native whole carrier path and full identity set",prep,'self.carrier_record = g.file_record(self.carrier_path, s["original356"]["archive_record"]["bytes"])');
  check("No duplicate protected_inputs carrier registration",!prep.includes('self.protected_inputs[str(self.carrier_path)]'));
  has("Literal two-open audit correction only",prep,'require(fixed == revised_audit, "Audit repair changed more than the two opens")');
  has("Only audit installed differently",prep,'if name == row["context_audit"]:');
  for(const key of c.host_parent_validation_contract.required_fields)
    check("Host exact validation receipt field "+key,auth356.includes('"'+key+'":'));
  for(const key of ["source_commit","base_commit","run_id","job_id","attempt"])
    check("Native current binding field present "+key,bind.includes(key+"="));
  const exportBody=fn(H.raw,"export_original_component_bindings"),collect=fn(H.raw,"collect");
  eq("Separate exact original binding members",s.host_binding_export.members,["receipts/current-component-binding.json","receipts/materialized-component-binding.json"]);
  eq("Explicit export namespace",s.host_binding_export.prefix,"OLDEST_AUDIT_HOST_BINDING");
  eq("Disjoint fixed transfer start",s.host_binding_export.first_transfer_id,8800000000);
  check("Finite separate export",s.host_binding_export.per_file_bytes===1048576&&s.host_binding_export.total_original_bytes===2097152&&s.host_binding_export.console_bytes===4194304&&s.host_binding_export.chunk_raw_bytes===12288&&s.host_binding_export.chunk_base64_bytes===16384&&s.host_binding_export.wall_seconds===20);
  has("Absent original never synthesized",exportBody,'missing.append(member)');
  has("Complete raw record joined before export",exportBody,'identity(raw) == record');
  has("BEGIN/CHUNK/COMPLETE original frames",exportBody,'emit("COMPLETE", {**header, "status": "COMPLETE_ORIGINAL_BYTES"})');
  has("Zero native frame count addition",exportBody,'"native_raw_members_added": 0');
  ordered("Small counters and binding export precede custody hashing",collect,["events=sorted","export_original_component_bindings(spec,out)","os.rename(path,target)","os.walk(out,followlinks=False)"]);
  has("Only input/child atomic relocation",collect,'("child","child_work_directory","child_directory")');
  has("Complete current356 retained",collect,'whole_current356_member');
  has("Full direct runtime cache retained",collect,'"direct_runtime_cache_record":runtime');
  has("Partial originals classified honestly",collect,'"UNVERIFIED_DIAGNOSTIC_BYTES"');
  has("Collector never claims native admission",collect,'"native_acceptance_claimed_by_collector":False');
  has("No optional snapshot companion",collect,'"optional_companion_selected":False');
  check("No archive deletion",!H.raw.includes(".unlink(")&&!H.raw.includes("shutil.rmtree"));
  eq("Prospective native raw19 plus two bindings",[s.output_raw_contract.native_success_files,s.output_raw_contract.separate_host_binding_files],[19,2]);


  check("Workflow read-only permissions",W.raw.includes("contents: read")&&W.raw.includes("actions: read")&&!W.raw.includes("write"));
  has("No checkout persisted credentials",W.raw,"persist-credentials: false");
  ordered("Workflow source gate before sole intake",W.raw,["oldest_audit_host.py preflight","id: native","oldest_audit_host.py run"]);
  has("Workflow8GiB address-space bound",W.raw,"ulimit -v 8388608");
  has("Whole primary upload always",W.raw,"if: always()");
  has("Hidden original files retained",W.raw,"include-hidden-files: true");
  has("No parallel/native schedule addition",W.raw,"cancel-in-progress: false");
  for(const path of [s.paths.output_directory,s.paths.child_work_directory,s.paths.materialized_input_directory])
    check("Short exact fallback upload root "+path,W.raw.includes("$"+"{{ runner.temp }}/"+path+"\n"));
  check("Exactly three short upload roots",(W.raw.match(/\$\{\{ runner\.temp \}\}\//g)||[]).length===3);
  check("No optional companion/upload selection shell expansion",!W.raw.includes("companion")&&!W.raw.includes("$(find"));
  eq("No current runtime operations during authoring",s.operations_during_authoring,{current_artifact_requests:0,historical_artifact_requests:0,original_log_requests:0,native_compilations:0,native_replays:0,native_audits:0,workflow_activations:0,ref_mutations:0});
  check("Static-only qualification",input.qualification.python_execution===false&&input.qualification.python_ast_execution===false&&input.qualification.js_source_and_data_checks_only===true&&input.qualification.current_native_or_synthetic_invocations===0&&input.qualification.old_native_proof_or_component_suites_repeated===0);
  return {schema:"p196-original18-oldest-audit-retained356-source-checks-v1",status:"PASS_SOURCE_ONLY",checks,check_count:checks.length,
    selected:{host:pin(H.record),spec:pin(S.record),workflow:pin(W.record),inactive:pin(B.record)},
    complete_runtime_files:15,complete_inverse_pairs:15,whole_derivations:4,literal_copies:11,
    source_record_count:14,prospective_input_files:156,prospective_native_success_originals:19,separate_host_binding_originals:2,
    original356_status:root.status,oldest_full18_audit_pending:true,
    native_invocations:0,python_ast_execution:false,python_execution:false,synthetic_current_fixtures:0,
    original_or_provider_requests:0,ref_actions:0,old_suites_repeated:0,
    qualification:"JavaScript authenticates full source bytes, whole inverses, genuine past records, static source interfaces and bounded control order. No Python AST, hosted runtime, Lean, archive intake or current-success fixture was executed."};
}
