function verifyPrefixScope(F,outerParts,H,G){
 const checks=[],eq=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b));
 const check=(id,ok,detail={})=>checks.push({id,status:ok?"PASS":"FAIL",detail});
 const V=r=>F[r].value??JSON.parse(F[r].text);
 const P=V("SOURCE_PACKET"),A=V("ACCEPTED_PREFIX_ROOT"),M=V("NATIVE_MASTER"),T=V("NATIVE_TARGET"),N=V("NATIVE_PLAN"),C=V("CROP_MAP"),D=V("DEPENDENCIES"),R=V("COMPLETE_REQUIRED"),O=V("CURRENT_OUTER_PLAN"),RP=V("CURRENT_RESULT_PLAN"),S=V("SCOPE"),API=V("API"),Pub=V("ORIGINAL_PUBLICATION"),W=V("ORIGINAL_WHOLE_MANIFEST");
 const module="P196.NeutralNineCap.EightBulkFourHeadPrefixClockExclusion",endpoint="NeutralNineCap.EightBulkFourHeadPrefixClockExclusion.returning_phase_eight_seven_prefix_classes_impossible";
 const px="reports/research/EightPrefixClockCrop623Native01/52186955465";
 const pinEq=(a,b)=>a.git_blob===b.git_blob&&a.sha256===b.sha256&&a.bytes===b.bytes;
 const wrapper=F.CURRENT_WRAPPER.text,wf=F.CURRENT_WORKFLOW.text,as=F.CURRENT_RESULT_ASSEMBLER.text;
 const globals={}; for(const line of wrapper.split("\n")){const m=line.match(/^([A-Z][A-Z_0-9]*) = (.*)$/);if(m)try{globals[m[1]]=JSON.parse(m[2]);}catch{}}
 for(const [g,v]of Object.entries({REPO:P.repository,BRANCH:P.branch,WORKFLOW:P.workflow,SCHEMA:O.schema,HELPERS:O.helpers,SOURCE_BINDING:O.source,ORIGINAL_INTAKE:O.original_intake,PARENT:O.accepted_parent,APPROVALS:O.approvals,LIMITS:O.limits,EXPECTED_RESULT:O.expected_result,RESULT_ARTIFACT:O.artifacts.original_result,ORIGINAL_RESULT_FILE:O.artifacts.original_result.file,TARGET_ORDER:[module],ACCEPTED_TARGET_ORDER:[module]}))check("literal."+g,eq(globals[g],v),{global:g});
 check("scope.acceptance-exact",A.schema==="p196.e8.prefix-clock.native01.root-acceptance.v1"&&A.status==="ACCEPTED_EXACT_ONE_MODULE_ONE_ENDPOINT"&&A.accepted_module_count===1&&A.accepted_endpoint_count===1&&A.module===module&&A.endpoint===endpoint,{status:A.status,module,endpoint});
 check("scope.native-source-object",pinEq(A.source,F.ACCEPTED_SOURCE.pin)&&A.object.sha256===T.object_sha256&&A.source.sha256===T.source_sha256&&pinEq(A.target_receipt,F.NATIVE_TARGET.pin)&&pinEq(A.master_receipt,F.NATIVE_MASTER.pin),{source:A.source,object:A.object});
 check("scope.same-source-tuple",A.original_source.commit===O.source.commit&&A.original_source.tree===O.source.tree&&pinEq(A.original_source.source_plan,F.NATIVE_PLAN.pin)&&pinEq(A.original_source.context,F.NATIVE_CONTEXT.pin)&&A.original_source.remote_GET_permitted===false,{commit:O.source.commit,tree:O.source.tree});
 check("scope.original-producer",eq(A.producer,{head:"0da2ba0ee4fefeb58f41a12787e152ebfe59115c",run:52186955465,job:161377456558,attempt:1,conclusion:"success"})&&Pub.original_run===A.producer.run&&Pub.original_head===A.producer.head&&Pub.original_job===A.producer.job,{producer:A.producer});
 check("scope.native-master",M.status==="passed"&&M.proof_gate_status==="passed"&&eq(M.completed_targets,[module])&&eq(Object.keys(M.targets),[module])&&eq(M.targets[module],T),{status:M.status,target_count:Object.keys(M.targets).length});
 check("scope.unchanged-object-original-audit",T.object_unchanged_after_replay===true&&T.object_unchanged===true&&T.source_unchanged===true&&T.strict_object_and_replayed_object_identical===true&&A.strict_object_and_replayed_object_identical===true,{});
 for(const [phase,receipt]of Object.entries({strict:T.build,replay:T.replay,imported_axioms:T.endpoint_audit}))check("scope.original-"+phase,receipt.exit_code===0&&receipt.wall_timeout===false&&receipt.status==="passed"&&receipt.cpu_limit_seconds===1200&&receipt.wall_limit_seconds===1210&&receipt.address_space_limit_bytes===8589934592,{name:receipt.name,exit_code:receipt.exit_code,log_sha256:receipt.log_sha256});
 check("scope.original-standard-axioms",eq(A.standard_axioms,{[endpoint]:["propext","Classical.choice","Quot.sound"]})&&eq(T.axioms,A.standard_axioms)&&eq(T.build_axioms,A.standard_axioms),A.standard_axioms);
 check("scope.type-binding",A.exact_public_type===API.exact_public_type&&F.ACCEPTED_SOURCE.text.includes(A.exact_public_type)&&pinEq(G.textPin(A.exact_public_type),A.exact_type_pin),{type_pin:A.exact_type_pin});
 check("scope.imported-audit-qualification",A.type_audit_qualification.includes("axioms only")&&A.type_audit_qualification.includes("no separate type-print"),{qualification:A.type_audit_qualification});
 check("scope.original-runtime-identity",M.compiler_sha256===RP.runtime.compiler_sha256&&M.checker_sha256===RP.runtime.checker_sha256&&M.checker_commit===RP.runtime.checker_commit&&A.compiler_sha256===M.compiler_sha256&&A.checker_sha256===M.checker_sha256,{runtime:RP.runtime});
 check("scope.native-target-plan",eq(N.target_order,[module])&&N.modules[module].sha256===A.source.sha256&&N.modules[module].bytes===A.source.bytes&&eq(N.modules[module].endpoints,[endpoint])&&eq(N.native_input,O.accepted_parent),{module:N.modules[module]});
 check("scope.parent-identities",pinEq(A.accepted_inputs.map,F.CROP_MAP.pin)&&pinEq(A.accepted_inputs.receipt,F.CROP_RECEIPT.pin)&&pinEq(A.accepted_inputs.plan,F.EXACT_CROP623_PLAN.pin)&&pinEq(A.accepted_inputs.root_admission,F.ACCEPTED_CROP_ROOT.pin)&&pinEq(A.accepted_inputs.complete_required,F.COMPLETE_REQUIRED.pin),{pairs:A.accepted_inputs.pairs,required:A.accepted_inputs.required_project_suppliers});
 check("scope.single-admitted-parent",Object.keys(C).length===623&&Object.keys(M.verified_import_bindings).length===623&&!(module in C)&&A.accepted_inputs.kind==="EXACT_ORIGINAL622_PLUS_ACCEPTED_CROP", {pairs:Object.keys(C).length});
 for(const [name,record]of Object.entries(C))check("parent.complete."+name,eq(record,M.verified_import_bindings[name]),{source_sha256:record.source_sha256,object_sha256:record.object_sha256});
 check("scope.no-reproof",M.existing_pairs_compilation===false&&M.existing_pairs_replay===false&&A.existing_proof_rebuilds===0&&A.existing_proof_replays===0&&S.output_specification.new_mathematical_results===0&&S.output_specification.source_object_copy_only===true,{});
 const visited=new Set(),tools=new Set();function visit(name){if(visited.has(name)||tools.has(name))return;if(!C[name]){tools.add(name);return;}visited.add(name);for(const dep of C[name].imports)visit(dep);}
 for(const dep of N.modules[module].imports)visit(dep);
 check("dependencies.transitive-exact",visited.size===101&&eq([...visited].sort(),D.transitive_closure)&&eq([...tools].sort(),D.toolchain_imports),{count:visited.size,toolchain:[...tools].sort()});
 check("dependencies.no-toolchain-shadow",[...tools].every(x=>!(x in C))&&R.pending_provider_records===0&&R.complete_required_records===101&&R.original_required_records===100&&R.accepted_crop_records===1,{});
 check("dependencies.same-authority",R.records.length===101&&eq(D.complete_required_records.map(x=>x.module).sort(),[...visited].sort()),{count:R.records.length});
 const committed=Pub.files.slice(W.committed_file_slice.start_inclusive,W.committed_file_slice.end_exclusive);
 const published=new Map(committed.map(x=>[x.path,x]));
 const authorityRecords=new Map(R.records.map(x=>[x.module,x]));
 for(const name of [...visited].sort()){
  const d=D.complete_required_records.find(x=>x.module===name),a=authorityRecords.get(name);
  check("dependency.record."+name,eq(d,a)&&eq(d.complete_accepted_record,C[name]),{});
  for(const kind of ["source","object"]){
   const row=d[kind+"_original"],actual=published.get(row.path);
   check("dependency."+kind+"."+name,!!actual&&actual.git_blob_sha===row.git_blob_sha&&actual.sha256===row.sha256&&actual.bytes===row.bytes&&row.sha256===C[name][kind+"_sha256"]&&committed[row.ordinal]?.path===row.path,{path:row.path,git_blob:row.git_blob_sha});
  }
 }
 check("scope.future-output-null",S.output_specification.actual_map===null&&S.output_specification.actual_receipt===null&&S.output_specification.actual_packed_transport===null&&S.output_specification.pairs===624&&S.output_specification.new_pair_count===1&&eq(S.output_specification.excluded_target_order,[])&&eq(S.output_specification.unaccepted_objects,{}),{pairs:624});
 check("scope.parent-resource-identity",eq(O.limits,V("BASELINE_OUTER").limits)&&eq(RP.runtime,V("BASELINE_RESULT_PLAN").runtime)&&eq(RP.limits,V("BASELINE_RESULT_PLAN").limits)&&eq(RP.storage,V("BASELINE_RESULT_PLAN").storage),{limits:O.limits});
 const pack=V("NATIVE_PACKER_RECEIPT"),gm=V("NATIVE_GATE_MANIFEST"),np=pack.native_source_packet;
 const targets=Object.fromEntries(M.completed_targets.map(name=>[name,{source_sha256:M.targets[name].source_sha256,object_sha256:M.targets[name].object_sha256,receipt_sha256:F.NATIVE_TARGET.pin.sha256}]));
 const reconstructed={...pack.outer_zip,gate_prefix:"gate",gate_manifest:"gate/artifact_files.json",gate_manifest_sha256:F.NATIVE_GATE_MANIFEST.pin.sha256,gate_manifest_entries:Object.keys(gm).length,execution_sha256:F.NATIVE_MASTER.pin.sha256,source_plan_sha256:M.source_plan_sha256,master_status:M.status,source_commit:M.source_commit,baseline_intake_prefix:null,baseline_intake_receipt_sha256:N.native_input.intake_receipt_sha256,baseline_modules_sha256:N.native_input.modules_sha256,baseline_pair_count:N.native_input.pairs,accepted_target_order:M.completed_targets,accepted_targets:targets,accepted_pair_count:N.native_input.pairs+M.completed_targets.length,execution_mode:"native",native_run_id:M.native_run_id,source_tree:M.source_tree,native_context_sha256:M.native_context_sha256,baseline_source_plan_sha256:N.native_input.source_plan_sha256,native_source_packet:np};
 const reconstructedText=JSON.stringify(reconstructed,null,2)+"\n";
 let crc=0xffffffff;for(const b of H.utf8(reconstructedText)){crc^=b;for(let n=0;n<8;n++)crc=(crc>>>1)^((crc&1)?0xedb88320:0);}crc=(crc^0xffffffff)>>>0;
 const reco=V("RECONSTRUCTION");
 check("reconstruction.full-packer-span",F.NATIVE_PACKER_SOURCE.text.includes(reco.source_span),{span_sha256:H.sha256(reco.source_span)});
 check("reconstruction.full-exact-bytes",reconstructedText===F.TRANSPORT.text&&pinEq(G.textPin(reconstructedText),reco.reconstructed)&&eq(reconstructed,RP.transport_artifact),{computed:G.textPin(reconstructedText)});
 check("reconstruction.original-crc-and-binding",crc===4158530308&&crc===reco.original_zip_crc32&&pack.transport_artifact.sha256===F.TRANSPORT.pin.sha256&&pack.transport_artifact.bytes===2123,{crc32:crc});
 for(const [k,path]of [["manifest","native_source/manifest.json"],["bundle","native_source/native_source.bundle"],["delta","native_source/source_delta.zip"]]){
  const member=V("NATIVE_PACKET_FILES").members_excluding_this_manifest[path];
  check("reconstruction.packet-"+k,member.bytes===np[k+"_bytes"]&&member.sha256===np[k+"_sha256"],{path,...member});
 }
 check("original.partial-exact",Pub.status==="FAILED_PRESERVE_ORIGINAL_ATTEMPT_NO_RETRY"&&Pub.failed_api_request.status===401&&Pub.files.length===1953&&committed.length===1950&&W.entry_count===1950&&reco.prepared_unflushed.length===3,{status:Pub.status,committed:committed.length,prepared:Pub.files.length});
 check("original.three-unflushed-distinct",eq(reco.prepared_unflushed.map(x=>({path:x.path,git_blob_sha:x.git_blob_sha,bytes:x.bytes,sha256:x.sha256,origin:x.origin})),Pub.files.slice(1950)),{});
 check("original.no-uncreated-input-selection",!Object.keys(V("CHECKOUT").bindings).some(p=>p.endsWith("/native_source/manifest.json")||p.endsWith("/native_source/source_delta.zip"))&&V("CHECKOUT").unprocessed_original_transport_not_required_at_runtime===true,{});
 const obs=V("CURRENT_ORIGINAL_DIRECTORY").historical_first_collector_directory_observation,rows=obs.members;
 const names=new Set(),sum=rows.reduce((n,r)=>n+r.bytes,0),max=Math.max(...rows.filter(x=>!x.directory).map(x=>x.bytes));
 check("archive.full-directory",rows.length===1922&&sum===298312428&&max===39635184&&obs.member_count===1922&&obs.expanded_bytes===sum,{members:rows.length,expanded:sum,max});
 for(const [i,r]of rows.entries()){
  const split=r.name.replace(/\/$/,"").split("/"),mode=parseInt(r.original_zip_mode.replace(/^0o/,""),8);
  const safe=!r.name.startsWith("/")&&!r.name.includes("\\")&&!r.name.includes("\0")&&split.every(x=>x!==""&&x!=="."&&x!=="..")&&!names.has(r.name);
  names.add(r.name);
  check("archive.member."+i,safe&&Number.isSafeInteger(r.bytes)&&r.bytes>=0&&(r.directory?(mode&0o170000)===0o040000&&r.bytes===0:(mode&0o170000)===0o100000&&r.bytes<=64*1024**2),{name:r.name,bytes:r.bytes});
 }
 check("archive.outer-authority",outerParts.value.archive_bytes===113072618&&outerParts.value.archive_sha256===obs.archive_sha256&&outerParts.value.artifact_id===18006919212&&outerParts.value.recompression===false&&outerParts.value.parts.length===27&&pinEq(outerParts.pin,V("CURRENT_ORIGINAL_DIRECTORY").archive_manifest),{pin:outerParts.pin});
 for(const [i,part]of outerParts.value.parts.entries()){
  const p=published.get(part.path);
  check("archive.part."+i,part.offset===i*4194304&&part.bytes===Math.min(4194304,113072618-part.offset)&&part.path===px+"/original_archives/18006919212/part-"+String(i).padStart(3,"0")+".bin"&&p&&p.git_blob_sha===part.git_blob_sha&&p.sha256===part.sha256&&p.bytes===part.bytes,{path:part.path,bytes:part.bytes,git_blob:part.git_blob_sha});
 }
 const selected=V("CURRENT_ORIGINAL_DIRECTORY").selected_member,match=rows.filter(x=>x.name==="result_packet/native_result.zip");
 check("archive.unique-result-member",match.length===1&&["bytes","compressed_bytes","crc32","directory","name","original_zip_mode"].every(k=>eq(match[0][k],selected[k]))&&selected.bytes===27480927&&selected.compressed_bytes===27121103&&selected.crc32===1360236432&&selected.sha256===pack.outer_zip.sha256&&selected.bytes===pack.outer_zip.bytes,{member:selected.name,bytes:selected.bytes});
 const asmGuards=["observation['member_count']==1922 and observation['expanded_bytes']==298312428","len(infos)==len(set(names))==1922","sum(info.file_size for info in infos)==298312428<=EXPANDED_CAP","observed==observation['members']","not info.flag_bits&1","resource.RLIMIT_AS,(512*1024**2,512*1024**2)","part_git.hexdigest()==binding['git_blob_sha']","for path in [out,receipt,archive,partial,member_partial]","assert not os.path.lexists(path)"];
 for(const g of asmGuards)check("archive.guard."+g,as.includes(g),{guard:g});
 const wfGuards=["sparse-checkout-cone-mode: false","persist-credentials: false","assert os.environ['GITHUB_RUN_ATTEMPT']=='1'","assert os.environ['GITHUB_EVENT_NAME']=='push'","assert os.environ['GITHUB_JOB']=='original-prefix-intake'","path: e8-prefix-clock-after-crop623-intake01-source","timeout --signal=TERM --kill-after=30s 90s python3","timeout --signal=TERM --kill-after=30s 3660s python3","all(d[k]=='success' for k in ['RECONSTRUCT_OUTCOME','RESTORE_OUTCOME','INTAKE_OUTCOME','PACK_OUTCOME'])","proof_actions=0,runtime_downloads=0","original_prefix_clock_native_retried=False"];
 for(const g of wfGuards)check("workflow.guard."+g,wf.includes(g),{guard:g});
 for(const phase of ["RECONSTRUCT","RESTORE","INTAKE","PACK","ARCHIVE","RECEIPT"])check("workflow.final."+phase,wf.includes('test "$'+phase+'_OUTCOME" = success'),{phase});
 const ids=["reconstruct","restore","intake","pack","archive","terminal","receipt_archive"].map(s=>wf.indexOf("        id: "+s+"\n"));
 check("workflow.phase-order",ids.every(x=>x>=0)&&ids.every((x,i)=>i===0||x>ids[i-1]),{positions:ids});
 check("workflow.fixed-plan",wf.includes(F.CURRENT_OUTER_PLAN.pin.sha256)&&wf.includes("assert hashlib.sha256(source.read_bytes()).hexdigest()==runner['sha256']")&&wf.includes("assert hashlib.sha256(helper.read_bytes()).hexdigest()==parts['sha256']"),{plan:F.CURRENT_OUTER_PLAN.pin});
 const audit=V("ARCHIVE_AUDIT"),bindings=V("ORIGINAL_BINDING");
 check("original.custody-reuse",pinEq(S.original_custody.publication,F.ORIGINAL_PUBLICATION.pin)&&pinEq(S.original_custody.binding,F.ORIGINAL_BINDING.pin)&&pinEq(S.original_custody.whole,F.ORIGINAL_WHOLE_MANIFEST.pin)&&pinEq(S.original_custody.archive_audit,F.ARCHIVE_AUDIT.pin)&&audit.binary_reads===0&&audit.original_requests===0,{whole:W.subtree});
 return{schema:"p196.prefix-clock-crop624.independent-scope.v1",check_count:checks.length,passed:checks.filter(x=>x.status==="PASS").length,failed:checks.filter(x=>x.status==="FAIL").length,checks,reconstructed_transport:{text:reconstructedText,pin:G.textPin(reconstructedText),crc32:crc},derived_closure:[...visited].sort()};
}