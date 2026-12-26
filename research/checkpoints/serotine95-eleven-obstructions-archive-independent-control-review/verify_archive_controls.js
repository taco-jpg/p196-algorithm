function verifyElevenArchive(I,U,G,pythonRegions,declarations){
 "use strict";
 const checks=[],canon=v=>JSON.stringify(v&&typeof v==="object"?Array.isArray(v)?v.map(x=>JSON.parse(canon(x))):Object.fromEntries(Object.keys(v).sort().map(k=>[k,JSON.parse(canon(v[k]))])):v);
 const equal=(a,b)=>canon(a)===canon(b),check=(id,ok,evidence)=>checks.push({id,status:ok?"PASS":"FAIL",...(evidence===undefined?{}:{evidence})});
 const pin=t=>{const b=U.utf8encode(t),g=G.gitCreate(b.length);G.update(g,b);return{bytes:b.length,sha256:U.sha256(b),git_blob:G.finish(g)};};
 const F=I.files,J=k=>JSON.parse(F[k].content),has=(t,...s)=>s.every(x=>t.includes(x));
 const pins={};for(const[k,f]of Object.entries(F)){pins[k]=pin(f.content);check("authenticated saved text "+k,pins[k].git_blob===f.sha,{commit:f.commit,path:f.path,...pins[k]});}
 const C=J("current_contract"),D=J("delta"),P=J("current_preparation"),S=J("current_storage"),R=J("request"),O=J("original_bindings"),M=J("member_bound"),A=J("original_acceptance");
 const EXPECT={run_id:51961438920,run_attempt:1,job_id:160655405263,head_sha:"4df62814ad327a5ac9cbd5839b0b340d4d49ed96",conclusion:"failure",artifact_id:17917590669,artifact_bytes:7382699,artifact_sha256:"011cf53da6abd2e6d723992c6e9ce57986155449af5e182685461253809998b5",metadata_checkpoint:"eea1a0467886834dac78506cb7c320afca3bbe0f"};
 const roleFiles={"archive_original.py":"controller","expected_head_hook.py":"hook","research-serotine95-eleven-obstructions-original-archive.yml.txt":"workflow","REQUEST.json":"request","STORAGE_CONTRACT.json":"current_storage","ORIGINAL_BINDINGS.json":"original_bindings","CONTROL_DELTA.json":"delta","PREPARATION.json":"current_preparation"};
 check("current eight-role set",equal(Object.keys(C.input_roles).sort(),Object.keys(roleFiles).sort()));
 check("current core identity",C.reviewed_commit===I.config.core&&C.source_snapshot===I.config.core&&C.required_report_reviewed_commit===I.config.core);
 check("required independent report interface",C.required_report_schema==="p196-independent-original-archive-control-review-v1"&&C.required_report_status==="PASS");
 for(const[name,key]of Object.entries(roleFiles)){
  const b=C.input_roles[name];check("current role "+name,b.commit===I.config.core&&b.path===I.config.prefix+"/"+name&&equal(pins[key],{bytes:b.bytes,sha256:b.sha256,git_blob:b.git_blob})&&b.git_blob_sha1===b.git_blob);
 }
 check("current core metadata",I.metadata.core.sha===I.config.core&&I.metadata.core.parents.length===1&&I.metadata.core.parents[0].sha===I.config.blocked_final);
 check("current final metadata",I.metadata.final.sha===I.config.final&&I.metadata.final.parents.length===1&&I.metadata.final.parents[0].sha===I.config.binding);
 const changed=x=>x.files.map(f=>(f.filename||f.path).slice(I.config.prefix.length+1)).sort();
 check("old core documentary final only",equal(changed(I.metadata.blocked_final_compare),["CONTROL_REVIEW_CONTRACT.json","CORE_READBACK_RECEIPT.json","FINAL_BINDING_DELTA.json","PUBLICATION_READBACK.json"].sort()));
 check("correction actual four paths",equal(changed(I.metadata.correction_compare),["CONTROL_REVIEW_CONTRACT.json","DOCUMENTARY_CORRECTION.json","PREPARATION.json","STORAGE_CONTRACT.json"].sort()));
 check("current final documentary four paths",equal(changed(I.metadata.current_final_compare),["CONTROL_REVIEW_CONTRACT.json","CORE_READBACK_RECEIPT.json","FINAL_BINDING_DELTA.json","PUBLICATION_READBACK.json"].sort()));
 const peer=J("baseline_peer"),root=J("baseline_root"),E=J("executed_bindings"),B=E.baseline,obs=J("baseline_observation"),receipt=J("baseline_receipt"),bundle=J("baseline_bundle");
 for(const[key,b]of [["baseline_peer",B.independent_review],["baseline_root",B.root_review],["baseline_bundle",B.executed_controls],["baseline_receipt",B.transport_receipt],["baseline_observation",B.execution_observation]]){
  check("genuine baseline origin "+key,F[key].commit===b.commit&&F[key].path===b.path&&equal(pins[key],{bytes:b.bytes,sha256:b.sha256,git_blob:b.git_blob}));
 }
 check("genuine baseline controls PASS",peer.status==="PASS"&&root.status==="PASS"&&peer.checks_failed===0&&root.checks_failed===0&&peer.reviewed_commit===B.core&&root.reviewed_commit===B.core);
 check("saved baseline success",obs.checks_failed===0&&obs.run.conclusion==="success"&&obs.job.conclusion==="success"&&obs.carrier===B.carrier&&obs.activation===B.activation&&obs.run.id===51957088858&&obs.job.id===160641754250);
 check("baseline frozen receipt distinguished from later success",receipt.ref_update_status==="NOT_ATTEMPTED"&&receipt.archival_activation_head===B.activation&&receipt.original_zip_verified===true&&receipt.proof_native_commands===0);
 const base={};for(const role of ["controller","hook","workflow"]){
  const b=E.executed_files[role],entry=bundle.files[b.path];const body=U.utf8decode(U.b64decode(entry.content));base[role]=body;
  check("executed baseline text "+role,entry.encoding==="base64"&&equal(pin(body),{bytes:entry.bytes,sha256:entry.sha256,git_blob:entry.git_blob})&&equal(pin(body),{bytes:b.bytes,sha256:b.sha256,git_blob:b.git_blob}));
  check("baseline genuine role "+role,equal(pin(body),{bytes:peer[role].bytes,sha256:peer[role].sha256,git_blob:peer[role].git_blob}));
 }
 check("fixed executable delta counts",equal(D.executable_changes.map(x=>[x.role,x.substitutions.length]),[["controller",16],["hook",1],["workflow",5]]));
 for(const change of D.executable_changes){
  let forward=base[change.role],inverse=F[change.role].content;
  for(const s of change.substitutions){const count=forward.split(s.before).length-1;check("forward occurrence count "+change.role+" "+s.label,count===s.count&&Number.isInteger(s.count)&&s.count>0);forward=forward.split(s.before).join(s.after);}
  for(const s of [...change.substitutions].reverse()){const count=inverse.split(s.after).length-1;check("inverse occurrence count "+change.role+" "+s.label,count===s.count&&Number.isInteger(s.count)&&s.count>0);inverse=inverse.split(s.after).join(s.before);}
  check("whole executable forward and inverse "+change.role,forward===F[change.role].content&&inverse===base[change.role]&&equal(pin(base[change.role]),change.before)&&equal(pin(forward),change.after));
 }
 const oldRegions=pythonRegions(base.controller),newRegions=pythonRegions(F.controller.content),FB=J("functions"),regions=[];
 check("complete region names",equal(oldRegions.map(x=>[x.name,x.kind]),newRegions.map(x=>[x.name,x.kind]))&&newRegions.length===35);
 for(let i=0;i<newRegions.length;i++){const a=oldRegions[i],b=newRegions[i],claim=FB.regions[i],same=a.body===b.body;const row={name:b.name,kind:b.kind,exact:same,before:pin(a.body),after:pin(b.body)};regions.push(row);check("whole region "+b.name,claim.name===b.name&&claim.kind===b.kind&&claim.byte_identical===same&&equal(claim.before,row.before)&&equal(claim.after,row.after));}
 const changedCallables=regions.filter(x=>x.kind==="def"&&!x.exact).map(x=>x.name);
 check("only six documented callable changes",equal(changedCallables,["validate_request","Export.__init__","Export.preserve_archive","Export.preserve_controls","Export.publish_commit","self_test"])&&regions.filter(x=>x.kind==="def").length===32&&regions.filter(x=>x.kind==="def"&&x.exact).length===26);
 const correction=J("correction"),binding=J("current_binding_delta"),historical={"REQUEST.json":"request","STORAGE_CONTRACT.json":"storage","ORIGINAL_BINDINGS.json":"original_bindings","INTAKE_ROUTE.json":"intake_route","MEMBER_BOUND.json":"member_bound"};
 for(const frame of D.metadata_changes){check("baseline metadata full frame "+frame.path,equal(pin(frame.before),frame.before_pin)&&equal(pin(frame.after),frame.after_pin)&&frame.after===F[historical[frame.path]].content&&frame.complete_raw_forward_inverse===true);}
 check("correction retained blocked packet",correction.blocked_prior_core===I.config.blocked_core&&correction.blocked_prior_final===I.config.blocked_final&&correction.original_control_delta_unchanged===true);
 const currentByName={"STORAGE_CONTRACT.json":F.current_storage.content,"PREPARATION.json":F.current_preparation.content,"CONTROL_REVIEW_CONTRACT.json":binding.frames[0].before};
 const oldByName={"STORAGE_CONTRACT.json":F.storage.content,"PREPARATION.json":F.preparation.content,"CONTROL_REVIEW_CONTRACT.json":F.contract.content};
 for(const frame of correction.frames){check("correction exact raw frame "+frame.path,frame.before===oldByName[frame.path]&&frame.after===currentByName[frame.path]&&equal(pin(frame.before),frame.before_pin)&&equal(pin(frame.after),frame.after_pin)&&frame.complete_raw_forward_inverse===true);}
 const oldStorage=J("storage");oldStorage.publication.proposed_actual_maximum=196;
 check("only storage semantic correction185 to196",equal(oldStorage,S)&&J("storage").publication.proposed_actual_maximum===185&&S.publication.proposed_actual_maximum===196);
 const finalFrame=binding.frames[0];
 check("final contract exact raw binding",binding.frames.length===1&&finalFrame.path==="CONTROL_REVIEW_CONTRACT.json"&&finalFrame.after===F.current_contract.content&&equal(pin(finalFrame.before),finalFrame.before_pin)&&equal(pin(finalFrame.after),finalFrame.after_pin)&&binding.core_commit===I.config.core);
 const unbound=JSON.parse(finalFrame.before),bound=JSON.parse(finalFrame.after);
 for(const key of ["reviewed_commit","source_snapshot","required_report_reviewed_commit"]){check("final core reference "+key,unbound[key]===null&&bound[key]===I.config.core);unbound[key]=bound[key];}
 for(const name of Object.keys(unbound.input_roles)){check("final role reference "+name,unbound.input_roles[name].commit===null&&bound.input_roles[name].commit===I.config.core);unbound.input_roles[name].commit=I.config.core;}
 check("final binding changes only eleven commit fields",equal(unbound,bound)&&binding.production_code_change_count===0&&binding.request_unchanged===true);

 for(const[key,value]of [["request",R.original],["storage",S.original],["preparation",P.original],["contract",C.original],["bindings",O.original],["member-bound",M.original]])check("fixed current original identity "+key,equal(value,EXPECT));
 check("original saved acceptance pin",equal(pins.original_acceptance,{bytes:O.acceptance_report.bytes,sha256:O.acceptance_report.sha256,git_blob:O.acceptance_report.git_blob})&&F.original_acceptance.commit===EXPECT.metadata_checkpoint);
 check("original transcript identity and failure",A.transcript_valid===true&&A.checks_failed===0&&A.original_job_conclusion==="failure"&&equal(A.identity,{head:EXPECT.head_sha,run_id:EXPECT.run_id,job_id:EXPECT.job_id,run_attempt:1}));
 check("truthful partial acceptance",A.status==="TRANSCRIPT_VALID_PARTIAL_NATIVE_RESULT"&&A.full_cohort_native_acceptance===false&&A.accepted_module_count===2&&A.accepted_endpoint_count===4&&A.native_stage_count===7&&O.accepted_endpoint_count===4&&O.expected_original_stage_count===7&&O.whole_cohort_native_acceptance===false);
 check("exact original partition",equal(O.partition,A.partition)&&equal(M.original_partition,A.partition)&&A.partition.accepted.length===2&&A.partition.failed.length===1&&A.partition.unattempted.length===1&&A.partition.incomplete_unaccepted.length===0);
 check("all seven saved stage records retained",equal(O.expected_stages,A.stages)&&equal(O.successful_accepted_stage_names,A.stages.filter(x=>x.status==="PASS").map(x=>x.name))&&O.failed_stage_name==="03-compile"&&A.stages[6].status==="FAILED");
 const sourceHashes={},fullTypes={};for(let i=0;i<I.targets.length;i++){
  const t=I.targets[i],s=O.source_pairs[i],sp=pin(t.source.content),ap=pin(t.audit.content),rp=pin(t.peer.content),peerSource=JSON.parse(t.peer.content);
  check("original four-target source and audit "+t.name,s.module==="P196.Actual196NongrowthAdjacency."+t.name&&s.source_origin_commit===t.source.commit&&s.audit_origin_commit===t.audit.commit&&s.source_origin_path===t.source.path&&s.audit_origin_path===t.audit.path&&equal(sp,{bytes:s.source_bytes,sha256:s.source_sha256,git_blob:s.source_git_blob})&&equal(ap,{bytes:s.audit_bytes,sha256:s.audit_sha256,git_blob:s.audit_git_blob}));
  check("original genuine source peer identity "+t.name,t.peer.commit===s.original_source_review.commit&&t.peer.path===s.original_source_review.path&&equal(rp,{bytes:s.original_source_review.bytes,sha256:s.original_source_review.sha256,git_blob:s.original_source_review.git_blob})&&peerSource.status==="SOURCE_API_PASS_NATIVE_PENDING");
  sourceHashes[s.module]=sp.sha256;
  if(i<2){
   const target=O.selected_modules[i],accepted=A.accepted[i],decls=declarations(t.source.content).filter(x=>!x.private&&x.kind==="theorem"),examples=[...t.audit.content.matchAll(/(?:^|\n)example([\s\S]*?):=/g)].map(x=>x[1].trim());
   check("accepted source and object alignment "+t.name,target.module===accepted.module&&target.source.bytes===accepted.source_bytes&&target.source.sha256===accepted.source_sha256&&equal({bytes:target.object.bytes,sha256:target.object.sha256},accepted.object)&&equal(target.endpoints,accepted.endpoints)&&target.target_index===i+1);
   check("accepted source origin "+t.name,target.source.origin_commit===t.source.commit&&target.audit.origin_commit===t.audit.commit&&target.source.origin_path===t.source.path&&target.audit.origin_path===t.audit.path);
   check("full public endpoint order "+t.name,equal(decls.map(x=>s.module+"."+x.name),target.endpoints)&&decls.length===(i===0?3:1)&&examples.length===decls.length);
   for(let j=0;j<decls.length;j++){const fqn=s.module+"."+decls[j].name,type=decls[j].raw_type.trim();fullTypes[fqn]=type;check("full source audit type "+fqn,type===examples[j]&&type===target.full_public_types[fqn]&&type===target.full_expanded_types[fqn]&&type===peerSource.full_public_types[fqn]&&type===peerSource.full_expanded_types[fqn]);}
   check("accepted three original receipt identities "+t.name,equal(target.stage_receipts,accepted.stage_receipts)&&target.stage_receipts.length===3&&target.stage_receipts.every((x,j)=>x.status==="PASS"&&x.name===String(i+1).padStart(2,"0")+"-"+["compile","replay","audit"][j]&&A.stage_record_bindings.find(r=>r.name===x.name)?.receipt_sha256===x.sha256));
   check("accepted original axioms and null trace key "+t.name,equal(target.observed_axioms,accepted.observed_axioms)&&Object.values(accepted.observed_axioms).every(v=>v.every(a=>["Classical.choice","Quot.sound","propext"].includes(a)))&&target.trace===null&&target.canonical_replay_key===null&&accepted.trace===null&&accepted.canonical_replay_key===null&&target.object.git_blob===null&&target.object.crc32===null);
  }
 }
 check("full4 accepted types only",Object.keys(fullTypes).length===4&&O.selected_modules.length===2);
 check("all four original source hashes retained",equal(sourceHashes,O.expected_target_source_hashes)&&A.stages.every(s=>equal(s.source_hashes_before,sourceHashes)&&equal(s.source_hashes_after,sourceHashes)));
 const allNull=Object.fromEntries(Object.keys(sourceHashes).map(k=>[k,null])),one={...allNull,[A.accepted[0].module]:A.accepted[0].object},two={...one,[A.accepted[1].module]:A.accepted[1].object};
 check("partial object progression only two accepted",equal(O.expected_target_objects_before_compile,allNull)&&equal(O.expected_target_objects_after_first_accepted_compile,one)&&equal(O.expected_target_objects_after_second_accepted_compile,two)&&equal(O.expected_target_objects_after_failed_third_compile,two));
 for(let i=0;i<A.stages.length;i++){const s=A.stages[i],expectedBefore=i===0?allNull:i<=3?one:two,expectedAfter=i<3?one:two;
  check("original stage object and source map "+s.name,equal(s.object_hashes_before,expectedBefore)&&equal(s.object_hashes_after,expectedAfter)&&s.dependency_context_sha256===O.expected_native_dependency_context_sha256&&s.address_space_limit_bytes===8*1024**3&&s.cpu_affinity.length===1);
  check("original stage outcome "+s.name,i<6?s.status==="PASS"&&s.returncode===0&&!s.timed_out&&!s.interrupted&&s.failure===null&&!s.warning_seen:s.status==="FAILED"&&s.returncode!==0);
 }
 check("planned request not activated",R.status==="UNFROZEN"&&R.root_control_review===null&&R.root_control_review_evidence===null&&R.expected_activation_parent_sha===null&&P.root_control_review===null&&P.independent_control_review===null&&P.activation_parent===null);
 check("planned sole acquisition separate from actual zero",equal(R.original_artifact_acquisitions,{prior:0,current:1,total:1})&&R.artifact_download_attempts===1&&O.actual_artifact_requests===0&&M.original_zip_status==="UNREAD0"&&equal(M.original_artifact_acquisitions,{prior:0,current:0,total:0}));
 check("actual custody and current intake pending",O.actual_carrier===null&&O.actual_restoration_descriptors===null&&O.actual_intake_report===null&&P.actual_carrier===null&&P.actual_intake_report===null&&P.actual_descriptors===null&&M.current_carrier===null&&M.current_intake===null);
 const route=J("intake_route");
 check("current reader and descriptors not ready",route.actual_report===null&&route.actual_descriptors===null&&route.intake_invocations===0&&route.chunk_body_reads===0&&route.native_calls===0&&route.original_endpoint_requests===0);
 check("request exact code pins",R.controller_sha256===pins.controller.sha256&&R.hook_sha256===pins.hook.sha256&&R.workflow_sha256===pins.workflow.sha256&&R.storage_schema===S.storage_schema);
 const code=F.controller.content,wf=F.workflow.content,hook=F.hook.content;
 check("single-ref destination bindings",R.branch==="research/serotine95-eleven-obstructions-archive-20261224"&&S.publication.single_branch===R.branch&&has(code,'BRANCH = "'+R.branch+'"','REMOTE_REF = "refs/heads/"+BRANCH','CARRIER = "'+R.carrier_prefix+'"')&&hook.includes("refs/heads/"+R.branch)&&wf.includes(R.branch));
 check("current failure branch guard retained",code.includes('run.get("head_branch")=="research/serotine95-affine-nine-consumers-r1-native-20261224"')&&code.includes('job.get("conclusion")=="failure"'));
 check("single original identity dict",code.includes('"run_id": 51961438920')&&code.includes('"job_id": 160655405263')&&code.includes('"artifact_id": 17917590669')&&code.includes(EXPECT.artifact_sha256));
 const currentRegions=Object.fromEntries(newRegions.map(x=>[x.name,x.body]));
 check("unfrozen request fail closed",has(currentRegions.validate_request,'value.get("status")=="FROZEN"','value.get("root_control_review")=="PASS"','value.get("original")==ORIGINAL','{"prior":0,"current":1,"total":1}','"expected-head-nonforce-single-ref"'));
 check("resource caps unchanged",equal(S.caps,{archive_bytes:67108864,member_bytes:67108864,total_expanded_bytes:268435456,zip_members:182,carrier_files:196,api_response_bytes:16777216,chunk_bytes:2097152,copier_wall_seconds:1200,workflow_minutes:30}));
 check("archive only raw chunks",has(currentRegions["Export.preserve_archive"],'len(chunks)==4','chunks[-1]["bytes"]==1091243','"original_zip_git_blob":None','"original_zip_path":None','"COMPUTED_ONLY"','"WHOLE_ZIP_STORAGE_FORBIDDEN"'));
 check("expected-head guard unchanged",has(currentRegions["Export.publish_ref"],'current.get("object",{}).get("sha")==self.activation','"--no-follow-tags"','"EXPECTED_HEAD_HOOK_RECEIPT_MISMATCH"','observed.get("object",{}).get("sha")==self.carrier_sha')&&!currentRegions["Export.publish_ref"].includes('"--force"'));
 check("workflow bounded and no proof engine",has(wf,"timeout-minutes: 30","persist-credentials: false","cancel-in-progress: false","--self-test","--run")&&!/\b(?:lake\s+build|lean\s+-|lean4checker)\b/.test(wf));

 const collector=F.original_collector.content,restorer=F.original_restorer.content,descriptor=J("original_descriptor");
 const list=name=>JSON.parse(new RegExp("^"+name+"=(\\[[\\s\\S]*?\\n\\])","m").exec(collector)[1]);
 const targetModules=list("EXPECTED_MODULES"),controlFiles=list("CONTROL_FILES");
 check("original exact collector four modules",equal(targetModules,O.source_pairs.map(x=>x.module))&&controlFiles.length===25);
 check("original collector authenticated by selected input pins",pin(restorer).sha256===JSON.parse(/^INPUT_PINS=(\{[\s\S]*?\n\})/m.exec(collector)[1])["restore_original_members.py"].sha256&&pins.original_descriptor.sha256===JSON.parse(/^INPUT_PINS=(\{[\s\S]*?\n\})/m.exec(collector)[1])["ADDITIONAL_ORIGINAL_IMPORTS.json"].sha256);
 check("original copy loops and dynamic control receipts",has(collector,'put(EVIDENCE/"controls"/("actual-"+label+"-control-review.json"),raw)','for index in range(1,5):','for suffix in (".lean",".olean",".ilean",".trace"):','record("artifact-bindings.json"','p!=EVIDENCE/"artifact-bindings.json"'));
 const groups={};
 groups.controls=controlFiles.map(x=>"controls/"+x).concat(["controls/actual-root-control-review.json","controls/actual-independent-control-review.json"]);
 groups.preflight=["preflight.json"];
 const priorBound=JSON.parse(D.metadata_changes.find(x=>x.path==="MEMBER_BOUND.json").before),priorFoundation=priorBound.groups.find(x=>x.name==="foundation_evidence").paths;
 groups.foundation_evidence=priorFoundation;
 check("Foundation evidence preservation source unchanged",priorFoundation.length===11&&has(collector,'put(EVIDENCE/"original-import-traces"/(module+".trace"),trace)','put(EVIDENCE/"original-inputs"/archive.name,archive.read_bytes())','put(EVIDENCE/"original-accepted-records"/receipt_path.name,receipt_path.read_bytes())','put(EVIDENCE/"original92"/name,bodies[name])','record("original-foundation-import.json"'));
 const extra=[];for(const spec of descriptor.modules){const module=spec.expected.module;
  const selected=["manifest","accepted_module","source_member","audit_member","dependency_context","run_identity","native_result"].map(k=>spec[k]).concat(spec.stage_receipts,spec.stage_logs,spec.stage_started,spec.cohort_receipt?[spec.cohort_receipt]:[]);
  extra.push("original-inputs/"+module+".provenance.json","original-additional/"+module+"/intake-review.json",...selected.map(x=>"original-additional/"+module+"/"+x.member),"original-additional-restoration/"+module+".json");
 }
 extra.push("original-four-additional-dependencies.json");groups.additional_original_evidence=extra;
 check("additional original evidence copied using exact selected member lists",descriptor.modules.length===4&&has(restorer,'selected=[spec[n] for n in ("manifest","accepted_module","source_member","audit_member",','selected+=spec["stage_receipts"]+spec["stage_logs"]+spec["stage_started"]','if spec["cohort_receipt"] is not None: selected.append(spec["cohort_receipt"])','put(EVIDENCE/record_name/relative(pin["member"]),checked_member(bodies,pin))'));
 const mp=m=>m.replace(/\./g,"/");
 groups.preparation=targetModules.map(m=>"target-sources/"+mp(m)+".lean.txt").concat(targetModules.map((_,i)=>"ImportedAudit"+(i+1)+".lean.txt"),["runtime_manifest.original.json","dependency-context.json","provider-downloads.json"]);
 groups.native_attempt=A.stages.flatMap(s=>["stages/"+s.name+".started.json","stages/"+s.name+".json","logs/"+s.name+".log"]).concat(A.accepted.map(x=>"accepted-modules/"+x.module+".json"),["native-attempt-started.json","native-attempt-result.json","phase-execute-failure.json"]);
 groups.collector=targetModules.flatMap(m=>["original-target-inputs/"+m+"/source.lean.txt","original-target-inputs/"+m+"/audit.lean.txt"]).concat(targetModules.map(m=>"actual-target-files/"+mp(m)+".lean"),A.accepted.map(m=>"actual-target-files/"+mp(m.module)+".olean"),targetModules.map((_,i)=>"actual-imported-audits/ImportedAudit"+(i+1)+".lean.txt"),["actual-context-inventory.json","actual-provider-files/runtime_manifest.json","workflow-logs/r95-affine-nine-consumers-preflight.log","workflow-logs/r95-affine-nine-consumers-preparation.log","workflow-logs/r95-affine-nine-consumers-native.log","actual-run-identity.json","artifact-bindings.json"]);
 for(const[name,paths]of Object.entries(groups)){const claimed=M.groups.find(x=>x.name===name);check("independent inventory group "+name,claimed&&equal([...paths].sort(),[...claimed.paths].sort())&&claimed.count===paths.length,{derived_count:paths.length});}
 const originalPaths=Object.values(groups).flat(),transport=["archive_parts/part-0000.bin","archive_parts/part-0001.bin","archive_parts/part-0002.bin","archive_parts/part-0003.bin","archive_parts/CHUNKS.json","ORIGINAL_MEMBERS.json","CRITICAL_MEMBERS.json","transport/activation-commit.json","transport/original-run.json","transport/original-job.json","transport/original-artifact.json","transport/CONTROL_BUNDLE.json","FILE_MANIFEST.json","TRANSPORT_RECEIPT.json"];
 check("exact182 unique original paths",originalPaths.length===182&&new Set(originalPaths).size===182&&equal([...originalPaths].sort(),[...M.expected_original_member_paths].sort())&&M.expected_original_members===182&&M.expected_original_manifest_pins===181);
 const carrierPaths=originalPaths.map(x=>"members/"+x).concat(transport);
 check("exact196 unique carrier paths",carrierPaths.length===196&&new Set(carrierPaths).size===196&&equal([...carrierPaths].sort(),[...M.expected_carrier_paths].sort())&&equal(transport,M.transport_extra_paths)&&M.max_carrier_files_proposed===196&&M.complete_compare_limit===300);
 check("failed and unattempted objects never selected",!originalPaths.includes("accepted-targets.json")&&!originalPaths.includes("actual-target-files/"+mp(targetModules[2])+".olean")&&!originalPaths.includes("actual-target-files/"+mp(targetModules[3])+".olean"));
 check("actual inventory not yet claimed",M.actual_original_member_count===null&&M.actual_original_manifest_pins===null&&M.current_carrier===null&&M.current_intake===null);
 check("exact four contiguous fixed-size chunks",M.chunks.length===4&&M.chunks.every((x,i)=>x.index===i&&x.offset===i*2097152&&x.bytes===(i<3?2097152:1091243)&&x.sha256===null&&x.git_blob===null)&&M.chunks.reduce((a,x)=>a+x.bytes,0)===EXPECT.artifact_bytes);
 check("documentary caps agree with source-derived paths",S.caps.zip_members===originalPaths.length&&S.caps.carrier_files===carrierPaths.length&&S.publication.proposed_actual_maximum===carrierPaths.length&&S.publication.complete_added_file_limit===300);

 const artifact=J("artifact_metadata").artifacts.filter(x=>x.id===EXPECT.artifact_id);
 check("saved evidence artifact exact identity",artifact.length===1&&artifact[0].name==="serotine95-affine-nine-consumers-evidence-51961438920-1"&&artifact[0].size_in_bytes===EXPECT.artifact_bytes&&artifact[0].digest==="sha256:"+EXPECT.artifact_sha256);
 check("saved artifact original run and branch",artifact.length===1&&artifact[0].workflow_run.id===EXPECT.run_id&&artifact[0].workflow_run.head_sha===EXPECT.head_sha&&artifact[0].workflow_run.head_branch==="research/serotine95-affine-nine-consumers-r1-native-20261224");
 check("actual current core contract equals correction and binding frame",F.current_core_contract.content===correction.frames.find(x=>x.path==="CONTROL_REVIEW_CONTRACT.json").after&&F.current_core_contract.content===finalFrame.before);

 const failures=checks.filter(x=>x.status!=="PASS");
 return{schema:"p196-incoming-eleven-archive-static-checks-v1",status:failures.length?"FAIL":"PASS",checks_passed:checks.length-failures.length,checks_failed:failures.length,checks,blockers:failures.map(x=>x.id),input_pins:pins,regions,derived_inventory:{groups:Object.fromEntries(Object.entries(groups).map(([k,v])=>[k,v.length])),original_paths:originalPaths,carrier_paths:carrierPaths},full_public_types:fullTypes,original:EXPECT,accepted_modules:A.accepted.map(x=>x.module),accepted_endpoints:4,accepted_stages:6,total_completed_stages:7,partition:A.partition,original_artifact_requests:0,original_log_endpoint_requests:0,binary_body_reads:0,archival_program_invocations:0,self_test_invocations:0,native_proof_commands:0,intake_invocations:0,ref_mutations:0,qualification:"Static control/source/API and saved-report review only. No production program, original payload, native proof, or intake was invoked. Actual carrier/member CRC/object custody remains pending."};
}

