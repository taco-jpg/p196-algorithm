
function validateOriginalIncomingText(spec, material, descriptors, expectedRow, approvalPin) {
 const checks=[];const check=(name,ok,detail)=>{checks.push({name,passed:!!ok,...(detail===undefined?{}:{detail})});if(!ok)throw Error(name);};
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const sortedEq=(a,b)=>eq([...a].sort(),[...b].sort());
 const P=raw=>{const b=utf8(raw);return {bytes:b.length,sha256:sha256(b),git_blob:gitBlob(b)};};
 const pick=d=>({bytes:d.bytes,sha256:d.sha256,git_blob:d.git_blob});
 const j=n=>JSON.parse(material[n]);const approval=j("root_acceptance"),control=j("prepared_control"),root=j("root_result"),reuse=j("dependency_reuse");
 const F="P196.Foundations.LychrelDigitSums",R="P196.Direct196Nongrowth.ElevenFiveFourFiveRepeatZero",I="P196.Direct196Nongrowth.ElevenFiveFourFiveRepeatZeroIncoming";
 const B=spec.accepted_incoming,selected=approval.modules[1],candidate="4dae1f189b95a90eada5f9ec0b7fde9a31fca584",run="51917488653";
 const names=["P196.Direct196Nongrowth.ElevenFiveFourFiveRepeatZeroCenterGap",I,"P196.Direct196Nongrowth.ElevenFiveFourZeroPreviousQColumnFilter"],counts=[1,2,1];
 check("All thirty original text bodies and one separately pinned binary descriptor",Object.keys(material).length===30&&Object.keys(descriptors).length===31&&!Object.hasOwn(material,"object"));
 for(const [role,raw]of Object.entries(material)){
  const d=descriptors[role];check(role+" raw byte/SHA256/Git identity",eq(P(raw),pick(d)));
  check(role+" immutable original carrier path",d.commit===B.carrier&&d.path.startsWith("reports/research/Direct196Nongrowth/ZeroFollowingThreeR1/51917488653_1/")&&!d.path.includes(".."));
 }
 check("Exact Root approval pin",eq(P(material.root_acceptance),approvalPin));
 check("Actual Root status and scope",approval.schema==="p196-root-corrected-three-r1-original-acceptance-v1"&&approval.status==="PASS_ROOT_ORIGINAL_NINE_STAGES_FULL4_SOURCE_TYPES_OBJECTS_AND_RUNTIME"&&approval.new_native_processes===9&&approval.old_native_processes===0);
 check("Root176 and decoder924 actual checks",approval.root_check_count===176&&approval.checks.length===176&&approval.checks.every(c=>c.passed===true)&&approval.decoder_checks===924);
 check("Original candidate/run/job/attempt",approval.candidate===candidate&&String(approval.run)===run&&approval.job===160516686019&&approval.attempt===1);
 check("Root accepted delta and original acquisition custody",approval.owned_groups_after-approval.owned_groups_before===3&&approval.original_log_acquisitions===1&&approval.original_archive_acquisitions===0);
 check("Original independent controller",approval.controller==="6d542bfa9d222725fd1b067e7be208839810b94a"&&approval.controller_review==="4bd00fafb0d40c26b6e3671d4883fc457908ee57");
 check("New readiness real original Incoming",spec.status==="READY_WITH_GENUINE_REPEAT_ZERO_AND_INCOMING_FULL2"&&B.status==="ROOT_ACCEPTED_ORIGINAL_INCOMING_FULL2"&&B.module===I&&B.native_reruns===0);
 check("Exact immutable binding descriptors",eq(B.files,descriptors));
 check("Selected original Incoming semantic imports",eq(B.original_imports,[R])&&eq(expectedRow.imports,[R]));
 check("Original batch context 3/full4/9 at index1",B.original_batch_index===1&&eq(B.original_batch_modules,names)&&eq(B.original_endpoint_counts,counts)&&B.original_batch_native_processes===9);
 check("Control schema and three ordered targets",control.schema==="p196-r91-zero-following-three-control-v1"&&eq(control.modules.map(r=>r.module),names)&&eq(control.modules.map(r=>r.endpoints.length),counts));
 check("Selected complete expected row",eq(control.modules[1],expectedRow)&&eq(j("module_control"),expectedRow));
 check("Actual prepare/run control semantic values (raw encodings distinct)",eq(control,j("run_control"))&&P(material.prepared_control).sha256!==P(material.run_control).sha256);
 check("Original complete input rows",eq(j("original_input").modules,control.modules)&&eq(j("original_input").dependencies,control.dependencies));
 check("Exact original old2 context",eq(control.dependencies,B.original_dependencies)&&eq(control.dependencies,{[F]:spec.dependencies[F],[R]:spec.dependencies[R]}));
 check("Exact unchanged accepted RepeatZero descriptor",eq(control.accepted_repeat_zero,spec.accepted_repeat_zero)&&eq(j("original_input").accepted_repeat_zero,spec.accepted_repeat_zero));
 check("Original old native zero",control.dependency_compilations===0&&control.dependency_replays===0);
 check("Original runtime and toolchain",eq(control.runtime,spec.runtime)&&control.toolchain===spec.toolchain&&control.checker_commit===spec.checker_commit);
 check("Original actual accepted driver",control.files.zero_following_three_gate_py===undefined&&control.files["zero_following_three_gate.py"].sha256==="23ab4c0c9e160d29cba16877eaa579ab1afd45f957980b20622ee8d7bad20b49");
 check("Selected Root approval preserved verbatim",eq(B.original_accepted_import,selected));
 check("Object exact Root-approved identity without local raw acquisition",eq(pick(descriptors.object),selected.object)&&B.object_bytes===2093992&&B.identity.object_sha256==="9f522fbafcfa3ea445bba997222497adc872d30c41eeb35401131b29afbcb22c");
 const inventory=Object.fromEntries(approval.text_inventory.map(d=>[d.path,d]));
 check("Unique original text inventory",Object.keys(inventory).length===approval.text_inventory.length);
 for(const [role,d]of Object.entries(descriptors))if(!["object","root_acceptance"].includes(role))check(role+" Root inventory pin",eq(pick(inventory[d.original_path]),pick(d)));
 const audit=r=>r.audit_header+r.type_examples.join("\n")+"\n"+r.endpoints.map(e=>"#print axioms "+e+"\n").join("");
 check("Selected full2 literal audit",material.audit===audit(expectedRow)&&expectedRow.type_examples.length===2);
 check("Original complete full4 root result",root.status==="THREE_MODULES_FOUR_ENDPOINTS_PASS"&&root.native_processes===9&&root.dependency_compilations===0&&root.dependency_replays===0&&root.accepted_modules.length===3&&eq(root.endpoints,control.modules.flatMap(r=>r.endpoints)));
 check("Original root candidate/run",root.source_commit===candidate&&String(root.workflow_run)===run);
 const work=j("compile").cwd,compiler="/workspace/scratch/ffba608bf883/native_runtime/runtime/toolchain/bin/lean",checker="/workspace/scratch/ffba608bf883/native_runtime/runtime/checker/.lake/build/bin/lean4checker";
 const lim={memory_bytes:8589934592,cpu_seconds:1200,wall_seconds:1200};
 check("Exact original work suffix",work.startsWith("/")&&work.endsWith("/r91-zero-following-three-r1-run/work"));
 const parseAxioms=(log,endpoints)=>{
  const pattern=/'([^']+)' depends on axioms:\s*\[([^\]]*)\]/g;
  const matches=[...log.matchAll(pattern)],out={};
  check("Exact original axiom record set "+endpoints[0],matches.length===endpoints.length&&new Set(matches.map(x=>x[1])).size===endpoints.length&&sortedEq(matches.map(x=>x[1]),endpoints));
  check("No extra original axiom output "+endpoints[0],log.replace(pattern,"").trim()==="");
  for(const match of matches){
   out[match[1]]=match[2].split(",").map(x=>x.trim()).filter(Boolean);
   check("Only standard original logical axioms "+match[1],out[match[1]].every(a=>["propext","Classical.choice","Quot.sound"].includes(a)));
  }return out;
 };
 for(let i=0;i<3;i++){
  const e=approval.modules[i],r=control.modules[i],item=root.accepted_modules[i],short=r.module.split(".").pop(),relative="modules/"+String(i).padStart(2,"0")+"-"+short;
  check("Original module"+i+" identity/order",e.module===r.module&&item.module===r.module);
  for(const [label,left,right]of [["full types",e.full_types,r.type_examples],["result full types",item.explicit_type_examples,r.type_examples],["endpoints",e.endpoints,r.endpoints],["result endpoints",item.endpoints,r.endpoints],["axioms",item.axioms,e.axioms]])check("Original module"+i+" "+label,eq(left,right));
  check("Original module"+i+" full source/audit pins",e.source.bytes===r.source_bytes&&e.source.sha256===r.source_sha256&&item.source_sha256===r.source_sha256&&e.audit.bytes===r.audit_bytes&&e.audit.sha256===r.audit_sha256&&item.audit_sha256===r.audit_sha256);
  check("Original module"+i+" exact result/object",item.status==="STRICT_COMPILE_SAME_OBJECT_REPLAY_IMPORTED_TYPE_AXIOM_AUDIT_PASS"&&item.object_sha256===e.object.sha256&&item.object_bytes===e.object.bytes&&item.result_sha256===e.result.sha256);
  check("Original module"+i+" unchanged control/driver",item.control_sha256===P(material.prepared_control).sha256&&item.driver_sha256===control.files["zero_following_three_gate.py"].sha256);
  check("Original module"+i+" scope/candidate/run",item.full_type_examples===counts[i]&&item.native_processes===3&&item.dependency_compilations===0&&item.dependency_replays===0&&item.source_commit===candidate&&String(item.workflow_run)===run);
  check("Original module"+i+" source/review authority",e.original_source_packet===item.original_source_packet_blob&&e.original_source_packet===r.source_origin.packet_blob&&e.independent_source_review===item.independent_source_review_blob&&e.independent_source_review===r.source_origin.review_blob);
  check("Original module"+i+" exact report paths",item.result_path===relative+"/result.json"&&e.result_path==="r91-zero-following-three-r1-run/"+relative+"/result.json"&&e.audit_path==="r91-zero-following-three-r1-run/"+relative+"/ImportedAudit.lean");
  const src=work+"/"+r.module.replaceAll(".","/")+".lean",obj=src.replace(/\.lean$/,".olean"),ap=work.slice(0,-5)+"/"+relative+"/ImportedAudit.lean";
  check("Original module"+i+" exact source/object paths",e.source_path==="r91-zero-following-three-r1-run/work/"+r.module.replaceAll(".","/")+".lean"&&e.object_path===e.source_path.replace(/\.lean$/,".olean"));
  const cmds=[[compiler,"-DwarningAsError=true","-j1","-o",obj,src],[checker,"-v",r.module],[compiler,"-DwarningAsError=true","-j1",ap]];
  check("Original module"+i+" exactly three records",item.records.length===3);
  for(let j=0;j<3;j++){
   const rec=item.records[j],stage=["compile","replay","audit"][j],sum=approval.records[3*i+j],log=inventory["r91-zero-following-three-r1-run/"+relative+"/evidence/"+stage+".log"];
   check("Original "+i+"/"+stage+" PASS",rec.stage===stage&&rec.status==="PASS"&&rec.exit_code===0);
   check("Original "+i+"/"+stage+" command",eq(rec.command,cmds[j]));
   check("Original "+i+"/"+stage+" cwd/thread/caps",rec.cwd===work&&rec.LEAN_PATH===work&&rec.LEAN_NUM_THREADS==="1"&&eq(rec.limits,lim));
   check("Original "+i+"/"+stage+" source/audit/object",rec.source_sha256===r.source_sha256&&rec.audit_source_sha256===r.audit_sha256&&rec.object_sha256===e.object.sha256&&rec.object_bytes===e.object.bytes);
   check("Original "+i+"/"+stage+" log",rec.log_sha256===log.sha256);
   check("Original "+i+"/"+stage+" object stage policy",j===0?!Object.hasOwn(rec,"input_object_sha256"):rec.input_object_sha256===rec.object_sha256);
   check("Original "+i+"/"+stage+" finite duration",Number.isFinite(rec.seconds)&&rec.seconds>=0);
   check("Original "+i+"/"+stage+" Root summary",sum.module===r.module&&sum.stage===stage&&sum.seconds===rec.seconds&&eq(sum.command,rec.command)&&sum.source_sha256===rec.source_sha256&&eq(sum.object,e.object)&&eq(sum.log,pick(log)));
  }
 }
 const prefix=approval.modules.slice(0,1).map(e=>({module:e.module,source_sha256:e.source.sha256,object_sha256:e.object.sha256,result_sha256:e.result.sha256}));
 check("Exact original accepted CenterGap prefix",eq(B.original_accepted_prefix,prefix)&&eq(reuse.accepted_prior_targets,prefix));
 for(const [i,p]of [[0,"prefix_"],[1,""]]){
  const row=control.modules[i],entry=approval.modules[i],result=j(p?"prefix_result":"module_result"),accepted=root.accepted_modules[i];
  for(const [k,v]of Object.entries(result))check("Raw original module"+i+" result "+k,eq(accepted[k],v));
  const rawResult=material[p?"prefix_result":"module_result"];
  check("Raw original module"+i+" result pin",eq(P(rawResult),entry.result)&&accepted.result_sha256===P(rawResult).sha256);
  check("Raw original module"+i+" source/audit",eq(P(material[p+"source"]),entry.source)&&eq(P(material[p+"audit"]),entry.audit)&&material[p+"audit"]===audit(row));
  check("Raw original module"+i+" control",eq(j(p+"module_control"),row));
  const reuse=j(p+"dependency_reuse"),prior=approval.modules.slice(0,i).map(e=>({module:e.module,source_sha256:e.source.sha256,object_sha256:e.object.sha256,result_sha256:e.result.sha256}));
  check("Raw original module"+i+" full reuse context",eq(reuse.original_dependencies,control.dependencies)&&eq(reuse.accepted_prior_targets,prior)&&reuse.dependency_compilations===0&&reuse.dependency_replays===0);
  const records=["compile","replay","audit_record"].map(k=>j(p+k));
  check("Raw original module"+i+" records",eq(records,result.records));
  for(let n=0;n<3;n++)check("Raw original module"+i+" stage"+n+" log/context",records[n].log_sha256===P(material[p+["compile_log","replay_log","audit_log"][n]]).sha256&&records[n].dependency_reuse_sha256===P(material[p+"dependency_reuse"]).sha256);
  check("Raw original module"+i+" full axiom audit",eq(parseAxioms(material[p+"audit_log"],row.endpoints),entry.axioms));
 }
 const rt=j("runtime_receipt");
 check("Exact original runtime",rt.status==="EXACT_ACCEPTED_RUNTIME_HYDRATED_NO_NATIVE_LAUNCH"&&rt.artifact_id===17786433755&&rt.destination==="/workspace/scratch/ffba608bf883/native_runtime"&&rt.manifest_sha256===spec.runtime.manifest_sha256&&rt.export_receipt_sha256===spec.runtime.export_receipt_sha256);
 check("Runtime original native/build counters0",["native_processes_launched","runtime_builds","p196_compilations","p196_replays","proof_acceptance_credit"].every(k=>rt[k]===0));
 const fc=j("foundation_copy"),rc=j("repeat_zero_copy");
 check("Original Foundation copy-only receipt",fc.status==="EXACT_ORIGINAL_FOUNDATION_GIT_BLOBS_COPIED_NO_NATIVE"&&["native_processes","dependency_compilations","dependency_replays","provider_proof_archives_downloaded"].every(k=>fc[k]===0));
 check("Original RepeatZero copy-only receipt",rc.status==="EXACT_ORIGINAL_REPEAT_ZERO_FULL2_BATCH_CONTEXT_VALIDATED_COPY_ONLY"&&rc.module===R&&eq(rc.identity,spec.dependencies[R])&&eq(rc.original_accepted_prefix,spec.accepted_repeat_zero.original_accepted_prefix)&&["native_processes","dependency_compilations","dependency_replays"].every(k=>rc[k]===0));
 check("Original explicit absent traces preserved",eq(approval.absent,names.map(n=>({path:"r91-zero-following-three-r1-run/work/"+n.replaceAll(".","/")+".trace",status:"ABSENT"}))));
 check("Current restoration excludes original CenterGap prefix object",eq(B.restoration_scope.restored_modules,[F,R,I])&&B.restoration_scope.original_prefix_objects_restored===false&&!Object.hasOwn(spec.dependencies,names[0]));
 return {schema:"p196-original-incoming-copy-only-text-binding-checks-v1",status:"PASS_EXACT_ORIGINAL_TEXT_CONTEXT_AND_ROOT_APPROVED_OBJECT_PIN",check_count:checks.length,checks,
  source:P(material.source),audit:P(material.audit),original_object:pick(descriptors.object),root_acceptance:approvalPin,
  object_bytes_reacquired_for_this_check:0,object_hash_recomputed_for_this_check:false,
  original_binary_validation:"The hosted preparer and preflight independently hash the exact copied binary against the Root-approved byte/SHA256/Git triple.",
  native_processes:0,provider_acquisitions:0,acceptance_changes:0};
}
