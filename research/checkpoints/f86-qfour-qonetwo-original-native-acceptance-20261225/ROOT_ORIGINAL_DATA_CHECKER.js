"use strict";
function verify(ctx,H,B) {
  const checks=[]; const ck=(id,ok,observed)=>checks.push({id,pass:!!ok,...(ok?{}:{observed})});
  const canon=v=>v===null||typeof v!=="object"?JSON.stringify(v):Array.isArray(v)?"["+v.map(canon).join(",")+"]":"{"+Object.keys(v).sort().map(k=>JSON.stringify(k)+":"+canon(v[k])).join(",")+"}";
  const eq=(a,b)=>canon(a)===canon(b), b=ctx.bodies,c=ctx.controlBodies,fp=H.fingerprint;
  const tree=ctx.custodyTree.tree.filter(x=>x.type==="blob"), tm=Object.fromEntries(tree.map(x=>[x.path,x]));
  const inv=JSON.parse(b["ORIGINAL_MEMBER_INVENTORY.json"]).members, im=Object.fromEntries(inv.map(x=>[x.path,x]));
  const staged=JSON.parse(b["STAGED_ORIGINALS.json"]), chunks=JSON.parse(b["ARCHIVE_CHUNKS.json"]);
  const exportName="r64-eight17-qfour-qonetwo-native-export-manifest.json", exportManifest=JSON.parse(b["selected_originals/"+exportName]);
  const prefix="r64-eight17-qfour-qonetwo-bootstrap/", nativePrefix="selected_originals/r64-eight17-qfour-qonetwo-native/";
  const receipt=JSON.parse(b[nativePrefix+"evidence/run.json"]), intake=JSON.parse(b[nativePrefix+"evidence/imports/intake.json"]);
  const accepted=JSON.parse(c["native/accepted_imports.json"]),pins=JSON.parse(c["native/gate_pins.json"]),closure=JSON.parse(c["native/EXACT_SOURCE_CLOSURE.json"]);
  const data=JSON.parse(b["DATA_VERIFICATION.json"]), transfer=JSON.parse(b["TRANSFER_RECEIPT.json"]), provider=JSON.parse(b["PROVIDER_ARTIFACT.json"]), run=JSON.parse(b["PROVIDER_RUN.json"]), job=JSON.parse(b["PROVIDER_JOB.json"]);
  const bootstrapRows=ctx.nativeTree.tree.filter(x=>x.type==="blob"),bootstrapMap=Object.fromEntries(bootstrapRows.map(x=>[x.path,x]));
  ck("custody.raw.parent",eq(ctx.custodyCommit.parents.map(x=>x.sha),["beaf48ce6dd3a6a18bd5ada80135e8153851e3b1"]));
  ck("custody.raw.tree",ctx.custodyCommit.tree.sha==="93faaa780d27bd1d4d0a41b8a54ba9fe74041f19");
  ck("custody.exact.packet",ctx.custodyTree.sha==="eeefd0a5479433549dc10c3e2afb6fd4519ae0b4"&&!ctx.custodyTree.truncated&&tree.length===56,tree.length);
  ck("current.native.bootstrap",ctx.nativeTree.sha==="410031f40a2641d55a3e081165bce356b1b6f53d"&&!ctx.nativeTree.truncated&&bootstrapRows.length===1774,bootstrapRows.length);
  for(const [p,s] of Object.entries(b)){const f=fp(s),row=tm[p];ck("root.full.text:"+p,row&&row.sha===f.git_blob_sha1&&row.size===f.bytes&&row.mode==="100644");}
  for(const o of ctx.objectReadbacks){const row=tm[o.path];ck("root.full.binary:"+o.path,o.full_saved_binary_read&&row&&row.sha===o.git_blob_sha1&&row.size===o.bytes&&o.native_reruns===0);}
  ck("root.full.objects.two",ctx.objectReadbacks.length===2);
  ck("original.run.identity",run.id===51960905267&&run.head_sha==="beaf48ce6dd3a6a18bd5ada80135e8153851e3b1"&&run.run_attempt===1&&run.workflow_id===469247729&&run.status==="completed"&&run.conclusion==="success");
  ck("original.job.identity",job.id===160653707097&&job.run_id===51960905267&&job.status==="completed"&&job.conclusion==="success");
  ck("original.job.steps",job.steps.every(x=>x.status==="completed"&&x.conclusion==="success"));
  ck("original.artifact.identity",provider.id===17916748435&&provider.size_in_bytes===26098133&&provider.digest==="sha256:e44f20ac2ab952157f44d915ff869ef72ed31900c9bfffbb58c7558a8078005c"&&!provider.expired);
  ck("single.original.transfer",transfer.original_artifact_requests===1&&transfer.completed_transfers===1&&transfer.job_log_requests===0);
  ck("original.outer.digest",transfer.outer.sha256==="e44f20ac2ab952157f44d915ff869ef72ed31900c9bfffbb58c7558a8078005c"&&transfer.outer.bytes===26098133&&eq(transfer.outer,chunks.outer.full_original));
  ck("original.inner.digest",chunks.inner.full_original.bytes===26639017&&chunks.inner.full_original.sha256==="f10e47355b9c238f9b34c2df138729c09200505150227f4bcc3857e321bcfe5c");
  for(const kind of ["outer","inner"]){let total=0;for(let k=0;k<chunks[kind].chunks.length;k++){const row=chunks[kind].chunks[k],actual=tm[row.path];ck("raw.chunk.binding:"+kind+":"+k,row.index===k&&row.offset===total&&actual&&actual.sha===row.git_blob_sha1&&actual.size===row.bytes&&actual.mode==="100644");total+=row.bytes;}ck("raw.chunk.total:"+kind,total===chunks[kind].full_original.bytes);}
  const readbacks=JSON.parse(b["BLOB_READBACKS.json"]).completed_original_and_receipt_blob_readbacks;
  ck("collector.readback.count",readbacks.length===55&&new Set(readbacks.map(x=>x.path)).size===55);
  for(const row of readbacks){const actual=tm[row.path];ck("collector.saved.full.read:"+row.path,row.full_readback===true&&actual&&actual.sha===row.git_blob_sha1&&actual.size===row.bytes);}
  ck("collector.code.exact",b["COLLECTOR_SOURCE.py"]===c["collect_original.py"]);
  ck("collector.review.exact",fp(b["COLLECTOR_REVIEW.json"]).sha256==="9bf6f57a92985a5ab194086b7db23afab2bb6eab800ff541c7c2ca8cb4ec5d30");
  ck("collector.data.only",data.native_acceptance===null&&data.new_Lean_checker_controller_helper_model_processes===0&&data.original_joblog_provider_requests_by_collector===0&&data.omitted_objects_reacquired===0);
  ck("missing.original.log.preserved",data.missing_original_log.bytes_received===false&&data.missing_original_log.original_joblog_requests===1&&data.missing_original_log.projection_verified===false);
  ck("physical.root.qualification",data.old_physical_roots_rehashed===false&&exportManifest.old_import_roots_exported===false&&exportManifest.runtime_binary_archive_exported===false);
  ck("presemantic.staging",staged.semantic_checks_started_when_staged===false&&staged.missing_requested_members.length===0&&staged.staged.length===25);
  ck("inventory.unique.count",inv.length===1879&&Object.keys(im).length===1879);
  for(const row of inv){ck("inventory.safe:"+row.path,row.path.length>0&&!row.path.startsWith("/")&&!row.path.includes("\\")&&!row.path.split("/").some(x=>x===".."||x==="."||x===""||x.toUpperCase()==="TRANSFER_PRIVATE.JSON")&&row.zip_type_bits===32768&&row.bytes>=0);}
  ck("export.count",Object.keys(exportManifest.members).length===1878&&im[exportName]!==undefined&&!exportManifest.members[exportName]);
  for(const [p,row] of Object.entries(exportManifest.members)){const original=im[p];ck("manifest.member:"+p,original&&original.sha256===row.sha256&&original.bytes===row.bytes);}
  for(const row of staged.staged){const p="selected_originals/"+row.path,original=im[row.path],f=b[p]!==undefined?{...fp(b[p]),crc32:B.crc32(H.utf8(b[p]))}:ctx.objectReadbacks.find(x=>x.path===p);ck("staged.original:"+row.path,f&&original&&f.bytes===row.bytes&&f.sha256===row.sha256&&f.git_blob_sha1===row.git_blob_sha1&&f.crc32===row.crc32&&original.sha256===row.sha256&&original.crc32===row.crc32&&original.zip_unix_mode===row.original_zip_mode);}
  const omitted=data.retained_omissions;
  ck("one.exact.omission",omitted.length===1&&exportManifest.omitted_regular_files.length===1&&omitted[0].packet_path==="original44/original43/eight17_custody/original/r64-eight17-native/objects/P196/Actual196NongrowthAdjacency/OuterElevenTenEightFourNineSeventeen.olean"&&omitted[0].reason==="not_the_new_object"&&!im[omitted[0].export_path]);
  const omittedPath=omitted[0].packet_path,omittedRow=bootstrapMap[omittedPath],providerRow=omitted[0].original_provider;
  ck("omission.actual.git.provider",omittedRow&&omittedRow.sha===providerRow.git_blob&&omittedRow.size===providerRow.bytes&&omittedRow.mode==="100644"&&providerRow.original_mode===420&&providerRow.sha256===pins.files[omittedPath]);
  let exportedBootstrap=0;
  for(const row of bootstrapRows){if(row.path===omittedPath)continue;const original=im[prefix+row.path];ck("bootstrap.actual.git:"+row.path,original&&original.git_blob_sha1===row.sha&&original.bytes===row.size&&original.zip_unix_mode===420&&row.mode==="100644");exportedBootstrap++;}
  ck("bootstrap.exported.count",exportedBootstrap===1773);
  ck("pins.exact.original",fp(c["native/gate_pins.json"]).sha256===receipt.pins_sha256&&receipt.pins_sha256==="eb36a46fa9860b6230820495b53aa7400ca1ca69871a44e9a6549c3c668cc0b6");
  ck("pins.scope",eq(pins.new_scope,{accepted_inputs:46,new_modules:2,new_endpoints:2,native_stages:6})&&eq(receipt.scope,pins.new_scope));
  ck("pins.resource.bounds",eq(pins.limits,{memory_bytes:8589934592,cpu_seconds:1200,wall_seconds:1200,cpus:1,stack_bytes:67108864}));
  ck("pins.count",Object.keys(pins.files).length===1773);
  for(const [p,sha] of Object.entries(pins.files)){const original=im[prefix+p];ck("pins.original.body:"+p,p===omittedPath?providerRow.sha256===sha:original&&original.sha256===sha);}
  ck("native.passed.six.only",receipt.status==="passed"&&receipt.native_processes_started===6&&receipt.native_launch_attempts===6&&receipt.old_source_compilations===0&&receipt.old_replays===0&&receipt.canonical_key_updates===0&&receipt.canonical_activation===false&&receipt.version_probes===0);
  ck("native.source.original",receipt.source_commit==="beaf48ce6dd3a6a18bd5ada80135e8153851e3b1");
  ck("accepted.intake.manifest",intake.status==="passed"&&intake.native_commands_run===0&&intake.manifest_sha256===fp(c["native/accepted_imports.json"]).sha256&&receipt.intake_sha256===fp(b[nativePrefix+"evidence/imports/intake.json"]).sha256);
  ck("accepted.counts",accepted.imports.length===46&&intake.modules.length===46&&Object.keys(receipt.accepted_import_snapshot).length===46&&Object.keys(receipt.accepted_import_links).length===46&&receipt.accepted_import_count===46);
  for(const record of accepted.imports){const x=intake.modules.find(x=>x.module===record.module),path=record.module.replace(/\./g,"/")+".olean";ck("accepted.original.input:"+record.module,x&&x.source_sha256===record.source.sha256&&x.source_bytes===record.source.bytes&&x.object_sha256===record.object.sha256&&x.object_bytes===record.object.bytes&&eq(x.imports,record.imports)&&eq(x.source_provider,record.source)&&eq(x.object_provider,record.object)&&eq(x.original_acceptance,record.original_acceptance)&&receipt.accepted_import_snapshot[path]===record.object.sha256&&receipt.accepted_import_links[path].object_sha256===record.object.sha256);}
  ck("source.closure.exact",eq(receipt.source_graph,closure.graph)&&closure.total_nodes===48&&closure.project_edges===84&&closure.standard_edges===5);
  ck("runtime.original.manifest.body",b["selected_originals/runtime-evidence/runtime_manifest.json"]===c["native/runtime_manifest.json"]);
  ck("runtime.configuration.exact",eq(receipt.runtime,pins.runtime));
  const checkRuntime=(id,x)=>ck(id,x.status==="passed"&&x.manifest_sha256==="7154b71e041de76d279a6c899c8d9114d44f21c5232816535e91bec44c7750c9"&&x.declared_records===5145&&x.actual_entries===5151&&x.declared_regular_files===4672&&x.expected_records_sha256===x.actual_records_sha256&&x.missing.length===0&&x.extra.length===0&&x.changed.length===0&&Object.keys(x.hydrator_parent_directories).length===6);
  checkRuntime("runtime.before.native",receipt.runtime_inventory_before_native);
  const seen={};ck("native.exact.target.count",receipt.targets.length===2&&pins.targets.length===2&&receipt.stages.length===6);
  for(let index=0;index<pins.targets.length;index++){const t=pins.targets[index],actual=receipt.targets[index],name=t.module.split(".").pop(),source=b[nativePrefix+"lean/"+t.module.replace(/\./g,"/")+".lean"],audit=b[nativePrefix+"lean/Audits/"+name+".lean"],object=ctx.objectReadbacks.find(x=>x.path.endsWith("/"+name+".olean")),endpoint=t.endpoints[0],short=endpoint.split(".").pop();
    ck("target.order:"+index,actual.module===t.module&&actual.status==="passed"&&t.endpoints.length===1);
    ck("target.source.exact:"+index,source===c["native/"+t.source_file]&&fp(source).sha256===t.source_sha256&&fp(source).bytes===t.source_bytes&&actual.source_sha256===t.source_sha256);
    ck("target.audit.exact:"+index,audit===c["native/"+t.audit_file]&&fp(audit).sha256===t.audit_sha256&&fp(audit).bytes===t.audit_bytes&&actual.audit_sha256===t.audit_sha256);
    ck("target.object.exact:"+index,object&&actual.object_sha256===object.sha256);
    const sstart=source.indexOf("theorem "+short),send=source.indexOf(":=",sstart),stype=source.slice(sstart+("theorem "+short).length,send),astart=audit.indexOf("example"),aend=audit.indexOf(":=",astart),atype=audit.slice(astart+7,aend),sargs=stype.slice(0,stype.indexOf("hUthree :"))+stype.slice(stype.indexOf("hUthree :"),stype.indexOf("hUthree :")+80).split(":\n")[0];
    const expectedNames=["t","ht","d","L","hcan","hL","hcU","hcT","hcR","hQ","hg","h0","h1","h2","hpal","hQone","hUthree"];
    ck("target.seventeen.binders:"+index,eq([...stype.matchAll(/\(([A-Za-z0-9_]+)\s*:/g)].map(x=>x[1]),expectedNames)&&eq([...atype.matchAll(/\(([A-Za-z0-9_]+)\s*:/g)].map(x=>x[1]),expectedNames));
    const sw=stype.split(/\)\s*:\s*\n/).slice(1).join("):\n"),aw=atype.split(/\)\s*:\s*\n/).slice(1).join("):\n");const branches=["columnSum d L 4 = 9 →","columnSum d L 5 = 8 →","columnSum d L 7 = 4 →","columnSum d L 8 = 9 →","columnSum d L 9 = 17 →"];
    ck("target.five.branch.implications:"+index,branches.every(x=>sw.includes(x)&&aw.includes(x)));
    ck("target.original.assumptions:"+index,stype.includes("hpal : Palindrome (orbit 196 (t + 7))")&&atype.includes("hpal : Palindrome (orbit 196 (t + 7))")&&stype.includes("hQone : Q (columnSum d L) L 1 = 2")&&atype.includes("hQone : Q (columnSum d L) L 1 = 2"));
    ck("target.full.audit.invocation:"+index,audit.includes(endpoint+"\n    t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree")&&audit.includes("#print axioms "+endpoint));
    ck("target.no.forbidden.proof:"+index,!/\b(sorry|admit|native_decide|sorryAx)\b|^\s*(?:axiom|unsafe)\s/m.test(source+"\n"+audit));
    ck("target.standard.axioms:"+index,eq(actual.endpoint_axioms,{[endpoint]:["propext","Classical.choice","Quot.sound"]})&&actual.trace_sha256===null&&actual.canonical_replay_key===null);
    for(let stageIndex=0;stageIndex<3;stageIndex++){const stage=receipt.stages[index*3+stageIndex],kind=["compile","official_replay","imported_audit"][stageIndex],log=b[nativePrefix+"evidence/"+stage.log];ck("stage.identity:"+index+":"+kind,stage.module===t.module&&stage.stage===kind&&stage.status==="passed"&&stage.returncode===0&&stage.seconds>0&&stage.seconds<=1200&&fp(log).sha256===stage.log_sha256);
      if(kind==="compile"){seen[t.module.replace(/\./g,"/")+".olean"]=object.sha256;ck("stage.compile.command:"+index,eq(stage.command,["/workspace/scratch/ffba608bf883/native_runtime/runtime/toolchain/bin/lean","-j1","-s65536","-DElab.async=false","-DwarningAsError=true","-DautoImplicit=false","-o","/home/runner/work/_temp/r64-eight17-qfour-qonetwo-native/objects/"+t.module.replace(/\./g,"/")+".olean",t.module.replace(/\./g,"/")+".lean"]));}
      else if(kind==="official_replay")ck("stage.official.same.object:"+index,eq(stage.command,["/workspace/scratch/ffba608bf883/native_runtime/runtime/checker/.lake/build/bin/lean4checker",t.module])&&log==="");
      else ck("stage.full.audit.command:"+index,eq(stage.command,["/workspace/scratch/ffba608bf883/native_runtime/runtime/toolchain/bin/lean","-j1","-s65536","-DElab.async=false","-DwarningAsError=true","-DautoImplicit=false","Audits/"+name+".lean"]));
      if(kind!=="official_replay")ck("stage.full.axiom.log:"+index+":"+kind,log==="'"+endpoint+"' depends on axioms: [propext,\n Classical.choice,\n Quot.sound]\n");
      const post=stage.postcheck;ck("stage.unchanged.inputs.objects:"+index+":"+kind,post.status==="passed"&&post.accepted_import_count===46&&post.actual_link_count===46&&post.restored_objects.status==="passed"&&post.restored_objects.count===46&&post.failures.length===0&&post.mode_failures.length===0&&eq(post.new_object_hashes,seen));checkRuntime("stage.runtime:"+index+":"+kind,post.runtime);
    }
  }
  ck("terminal.postcheck.exact",eq(receipt.latest_postcheck,receipt.stages[5].postcheck));
  return {schema:1,status:checks.every(x=>x.pass)?"PASS_ROOT_ORIGINAL_QFOUR_QONETWO_NATIVE_EVIDENCE":"FAIL_ROOT_ORIGINAL_QFOUR_QONETWO_NATIVE_EVIDENCE",checks_count:checks.length,failed_count:checks.filter(x=>!x.pass).length,checks,qualification:{root_whole_text_bodies:Object.keys(b).length,root_whole_original_objects:ctx.objectReadbacks.length,raw_archive_chunk_bytes_rehashed_by_root:false,raw_archive_chunks_authenticated_to_reviewed_collector_full_readbacks:true,old_physical_import_and_runtime_roots_rehashed_by_root:false,original_guard_receipts_authenticated:true,original_joblog_unavailable:true,original_log_retry:0,original_artifact_reacquisition:0,native_reexecution:0,P196_status:"UNDECIDED"}};
}