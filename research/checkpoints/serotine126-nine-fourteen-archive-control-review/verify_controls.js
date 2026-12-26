function reviewNineFourteenArchive(I,H,pythonRegions){
 const C=[],J=x=>JSON.stringify(x),eq=(a,b)=>J(a)===J(b),sort=a=>[...a].sort(),seteq=(a,b)=>eq(sort(a),sort(b)),check=(name,ok,evidence)=>C.push({name,pass:!!ok,...(evidence===undefined?{}:{evidence})});
 const cur=n=>I.current[n].text,ext=n=>I.external[n].text,jc=n=>JSON.parse(cur(n)),je=n=>JSON.parse(ext(n)),pinok=(text,p)=>{const h=H.pin(text);return h.bytes===p.bytes&&h.sha256===p.sha256&&h.git_blob_sha1===(p.git_blob_sha1||p.git_blob);};
 const core="9dcd78dca3486749f3b2da41faa6d9df6349bca1",final="ee7618455d10b160b00b829eb29834b5c6854233",prefix="research/checkpoints/serotine95-affine-nine-consumers-native-gate/transport-nine-fourteen-original";
 const contract=jc("CONTROL_REVIEW_CONTRACT.json"),delta=jc("CONTROL_DELTA.json"),req=jc("REQUEST.json"),storage=jc("STORAGE_CONTRACT.json"),binding=jc("ORIGINAL_BINDINGS.json"),bound=jc("MEMBER_BOUND.json"),prep=jc("PREPARATION.json"),route=jc("INTAKE_ROUTE.json"),functions=jc("FUNCTION_BINDINGS.json"),coreDelta=jc("CORE_BINDING_DELTA.json"),baseline=JSON.parse(I.baseline_review.text),saved=je("saved_acceptance"),transcript=je("saved_transcript");
 const controller=cur("archive_original.py"),hook=cur("expected_head_hook.py"),workflowName="research-serotine95-nine-fourteen-original-archive.yml.txt",workflow=cur(workflowName);
 for(const [name,r] of [...Object.entries(I.current),...Object.entries(I.external),["baseline_review",I.baseline_review]])check("Complete retained text identity: "+name,pinok(r.text,r)&&r.reported_git===(r.git_blob_sha1||r.git_blob));
 check("Genuine prior independent report identity",pinok(I.baseline_review.text,contract.baseline_genuine_review));
 check("Genuine prior report retains PASS/303/0",baseline.status==="PASS"&&baseline.checks_passed===303&&baseline.checks_failed===0&&eq(baseline.blockers,[]));
 check("Genuine prior root report identity",pinok(ext("baseline_root_report"),contract.baseline_root_review));
 check("Prior report binds actual fd757 baseline",baseline.reviewed_commit===delta.baseline.core&&baseline.complete_packet===delta.baseline.final);
 check("Current standard report contract",contract.required_report_schema==="p196-independent-original-archive-control-review-v1"&&contract.required_report_status==="PASS");
 check("Current exact reviewed/source bindings",[contract.reviewed_commit,contract.source_snapshot,contract.required_report_reviewed_commit].every(x=>x===core));
 check("Exactly eight role bindings",Object.keys(contract.input_roles).length===8);
 for(const [name,p] of Object.entries(contract.input_roles))check("Exact current core role: "+name,p.commit===core&&p.path===prefix+"/"+name&&pinok(cur(name),p));
 check("Controller/hash pins in unfrozen request",req.controller_sha256===H.pin(controller).sha256&&req.hook_sha256===H.pin(hook).sha256&&req.workflow_sha256===H.pin(workflow).sha256);
 check("UNFROZEN and no current approvals",req.status==="UNFROZEN"&&req.root_control_review===null&&req.root_control_review_evidence===null&&req.expected_activation_parent_sha===null&&prep.root_control_review===null&&prep.independent_control_review===null&&prep.activation_parent===null);
 check("No actual current custody invented",prep.actual_carrier===null&&prep.actual_intake_report===null&&prep.actual_descriptors===null&&route.actual_report===null&&route.actual_descriptors===null&&route.intake_code===null&&route.intake_review===null&&route.readiness===false);
 check("Current request one future acquisition/zero proof",req.proof_native_commands===0&&req.artifact_download_attempts===1&&eq(req.original_artifact_acquisitions,{prior:0,current:1,total:1}));
 check("Three executable deltas only",delta.executable_changes.length===3&&eq(delta.substitution_counts,{controller:16,hook:1,workflow:5}));
 for(const e of delta.executable_changes){
  const before=ext("baseline_"+e.role),after=cur(e.current_path.slice(prefix.length+1));
  check("Authenticated baseline/current whole "+e.role,pinok(before,e.before)&&pinok(after,e.after));
  check("Baseline role agrees genuine prior report: "+e.role,pinok(before,baseline[e.role]));
  let v=before;
  for(const s of e.substitutions){const count=v.split(s.before).length-1;check("Unique/count forward "+e.role+"/"+s.label,count===s.count,{observed:count,required:s.count});v=v.split(s.before).join(s.after);}
  check("Complete forward "+e.role,v===after);
  for(const s of [...e.substitutions].reverse()){const count=v.split(s.after).length-1;check("Exact inverse count "+e.role+"/"+s.label,count===s.count);v=v.split(s.after).join(s.before);}
  check("Complete inverse "+e.role,v===before);
 }
 const oldRegions=pythonRegions(ext("baseline_controller")),newRegions=pythonRegions(controller);
 check("Full Python region topology",oldRegions.length===35&&newRegions.length===35&&eq(oldRegions.map(x=>[x.name,x.kind]),newRegions.map(x=>[x.name,x.kind])));
 check("Thirty-two whole callables",newRegions.filter(x=>x.kind==="def").length===32);
 let same=0;const changed=[];
 for(let i=0;i<newRegions.length;i++){
  const a=oldRegions[i],b=newRegions[i],decl=functions.regions[i],ident=a.body===b.body;
  check("Complete declared region "+b.name,decl.name===b.name&&decl.kind===b.kind&&pinok(a.body,decl.before)&&pinok(b.body,decl.after)&&ident===decl.byte_identical);
  if(b.kind==="def"){if(ident)same++;else changed.push(b.name);}
 }
 check("Exactly26 unchanged and6 literal-only changed callables",same===26&&eq(changed,functions.changed_callable_names)&&eq(changed,["validate_request","Export.__init__","Export.preserve_archive","Export.preserve_controls","Export.publish_commit","self_test"]));
 const region=n=>newRegions.find(x=>x.name===n).body;
 for(const n of ["Export.preflight","Export.api","Export.original_metadata","Export.download_once","Export.preserve_members","Export.publish_ref","Export.signed_location","validate_infos","Export.run","main"]){
  check("Protected complete routine preserved: "+n,region(n)===oldRegions.find(x=>x.name===n).body);
 }
 const beforeRole={"REQUEST.json":"REQUEST.json","STORAGE_CONTRACT.json":"STORAGE_CONTRACT.json","ORIGINAL_BINDINGS.json":"ORIGINAL_BINDINGS.json"};
 check("Five full metadata frames",delta.metadata_changes.length===5);
 for(const m of delta.metadata_changes){
  let originalPin=beforeRole[m.path]?baseline.input_roles[beforeRole[m.path]]:I.external[m.path==="MEMBER_BOUND.json"?"baseline_member_bound":"baseline_intake_route"];
  check("Metadata authentic complete before "+m.path,pinok(m.before,m.before_pin)&&pinok(m.before,originalPin));
  check("Metadata authentic complete after "+m.path,m.after===cur(m.path)&&pinok(m.after,m.after_pin));
  check("Metadata complete inverse "+m.path,m.complete_raw_forward_inverse===true&&typeof m.before==="string"&&typeof m.after==="string");
 }
 const executed=je("executed_baseline_bundle"),receipt=je("executed_baseline_receipt"),observation=je("executed_baseline_observation"),eb=jc("EXECUTED_BASELINE_BINDINGS.json");
 function unbase64(s){const abc="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/",t=s.replace(/\s/g,"");let acc=0,bits=0,out=[];for(const ch of t){if(ch==="=")break;const v=abc.indexOf(ch);if(v<0)throw Error("Bad base64");acc=(acc<<6)|v;bits+=6;if(bits>=8){bits-=8;out.push((acc>>bits)&255);}}return decodeURIComponent(out.map(v=>"%"+v.toString(16).padStart(2,"0")).join(""));}
 check("Executed baseline has exact four controls",Object.keys(executed.files).length===4);
 for(const e of delta.executable_changes){const r=executed.files[e.baseline_path],body=unbase64(r.content);check("Actual executed baseline exact "+e.role,r.encoding==="base64"&&body===ext("baseline_"+e.role)&&pinok(body,r));}
 const oldRequestPath=delta.executable_changes[0].baseline_path.replace(/archive_original\.py$/,"REQUEST.json"),frozenRequest=JSON.parse(unbase64(executed.files[oldRequestPath].content));
 check("Prior execution request was genuinely frozen",frozenRequest.status==="FROZEN"&&frozenRequest.root_control_review==="PASS");
 check("Prior frozen pre-ref receipt retained honestly",receipt.ref_update_status==="NOT_ATTEMPTED"&&eb.immutable_receipt_ref_update_status==="NOT_ATTEMPTED");
 check("Prior actual success independently observed",observation.run.conclusion==="success"&&observation.job.conclusion==="success"&&observation.carrier===delta.baseline.carrier&&observation.original_artifact_latch.requests===1);
 check("Prior actual carrier/member accounting",receipt.original_member_count===196&&receipt.original_manifest_pin_count===195&&receipt.original_zip_chunk_count===4&&receipt.artifact_download_attempts===1&&eb.actual_carrier_files===210);
 check("Current provenance uses successful executed bytes",eq(req.storage_provenance,storage.storage_provenance)&&req.storage_provenance.method_reference.completed_carrier===observation.carrier&&req.storage_provenance.method_reference.retirement_commit===delta.baseline.retirement);
 const original={run_id:51948507121,run_attempt:1,job_id:160614847057,head_sha:"acb4a6cc2be6ae90b0f0d6f696cc352b62bc0bcd",conclusion:"failure",artifact_id:17912007860,artifact_bytes:7573863,artifact_sha256:"3919a3a20c115771e6b27985f80515acaa60ed14659decd81e3f8f5e563c7b58",metadata_checkpoint:"06781b2d96afd0c0fbb0040da6e1fb9c973c1662"};
 for(const [name,obj] of [["contract",contract],["request",req],["storage",storage],["bindings",binding],["member_bound",bound],["preparation",prep],["route",route]])check("Exact fixed original identity: "+name,eq(obj.original,original));
 check("Current archive remains UNREAD with zero requests",binding.original_artifact_payload_status==="UNREAD"&&binding.actual_artifact_requests===0&&binding.artifact.status==="UNREAD"&&binding.artifact.requests===0&&bound.original_zip_status==="UNREAD");
 check("Saved original identity matches",saved.identity.run_id===original.run_id&&saved.identity.job_id===original.job_id&&saved.identity.head===original.head_sha&&saved.identity.run_attempt===1&&saved.original_job_conclusion==="failure");
 check("Saved acceptance authentic177/0 partial result",saved.checks_passed===177&&saved.checks_failed===0&&eq(saved.blockers,[])&&saved.partial_acceptance_verified===true&&saved.full_cohort_native_acceptance===false);
 check("Saved transcript/log exact",transcript.log===ext("saved_terminal")&&H.pin(transcript.log).sha256===saved.terminal_log_sha256&&H.pin(transcript.log).bytes===saved.terminal_log_bytes);
 check("Saved original native branch/head/status",transcript.originalMetadata.run.id===original.run_id&&transcript.originalMetadata.run.head_sha===original.head_sha&&transcript.originalMetadata.run.head_branch==="research/serotine95-affine-nine-consumers-r1-native-20261224"&&transcript.originalMetadata.run.conclusion==="failure");
 check("Saved original job independently bound",transcript.originalMetadata.job.id===original.job_id&&transcript.originalMetadata.job.run_id===original.run_id&&transcript.originalMetadata.job.conclusion==="failure");
 check("Saved original full1-only accepted partition",saved.accepted_module_count===1&&saved.accepted_endpoint_count===1&&saved.partition.failed.length===1&&saved.partition.unattempted.length===2&&eq(saved.partition,binding.partition));
 check("Preserve all four actual stage receipts",eq(saved.stages,binding.expected_stages)&&eq(saved.stages.map(x=>x.name),["01-compile","01-replay","01-audit","02-compile"])&&eq(saved.stages.map(x=>x.status),["PASS","PASS","PASS","FAILED"]));
 check("Exact accepted record copied",eq(saved.accepted,binding.accepted_modules)&&binding.accepted_endpoint_count===1&&binding.whole_cohort_native_acceptance===false&&binding.cohort_receipt_member===null);
 check("All original source pairs remain actual four-target scope",eq(binding.source_pairs,transcript.scope.targets)&&binding.source_pairs.length===4);
 const accepted=saved.accepted[0],selected=binding.selected_modules[0],target=transcript.scope.targets[0],types=transcript.fullTypes.modules[0],module=accepted.module;
 check("Selected module exactly first accepted record",binding.selected_modules.length===1&&selected.module===module&&selected.source_sha256===undefined&&eq(selected.endpoints,accepted.endpoints)&&eq({bytes:selected.object.bytes,sha256:selected.object.sha256},accepted.object)&&selected.object.git_blob===null&&selected.object.crc32===null&&selected.object.member==="actual-target-files/"+module.replace(/\./g,"/")+".olean");
 for(const role of ["source","audit"]){const p=selected[role];check("Selected original "+role+" pin",p.bytes===target[role+"_bytes"]&&p.sha256===target[role+"_sha256"]&&p.git_blob===target[role+"_git_blob"]&&p.origin_commit===target[role+"_origin_commit"]&&p.origin_path===target[role+"_origin_path"]);}
 check("Full original public and imported type maps retained",eq(selected.full_public_types,types.full_public_types)&&eq(selected.full_expanded_types,types.full_expanded_types)&&eq(types.full_public_types,types.full_expanded_types));
 check("Exactly permitted observed standard axioms",Object.values(selected.observed_axioms).length===1&&Object.values(selected.observed_axioms).every(v=>seteq(v,["Classical.choice","Quot.sound","propext"]))&&eq(selected.observed_axioms,accepted.observed_axioms));
 check("Three accepted receipt bindings retained",eq(selected.stage_receipts,accepted.stage_receipts)&&accepted.stage_receipts.length===3&&accepted.stage_receipts.every(x=>x.status==="PASS"));
 check("Trace and canonical replay key remain null",selected.trace===null&&selected.canonical_replay_key===null&&binding.trace===null&&binding.canonical_replay_key===null);
 const obj={bytes:2243912,sha256:"4376289a0e18ae89c58cee3fbad275356301737885e1f8baf788f3c1f2f9a273"};
 check("Actual accepted object identity",eq(accepted.object,obj)&&accepted.source_bytes===23451&&accepted.source_sha256===target.source_sha256);
 for(const s of saved.stages){check("Actual source map preserved "+s.name,eq(s.source_hashes_before,binding.expected_target_source_hashes)&&eq(s.source_hashes_after,binding.expected_target_source_hashes));check("Actual accepted object remains same "+s.name,eq(s.object_hashes_after[module],obj)&&(s.name==="01-compile"?s.object_hashes_before[module]===null:eq(s.object_hashes_before[module],obj)));check("Other targets stay object-absent "+s.name,Object.entries(s.object_hashes_after).filter(([m])=>m!==module).every(([,o])=>o===null));}
 check("Accepted zero old build/replay",accepted.old_module_builds===0&&accepted.old_module_replays===0&&accepted.old_mathematical_credit===0);
 const collector=ext("native_collector"),descriptor=je("native_descriptor"),groups={};
 const list=name=>JSON.parse(new RegExp("^"+name+"=(\\[[\\s\\S]*?\\n\\])","m").exec(collector)[1]);
 groups.controls=list("CONTROL_FILES").map(x=>"controls/"+x).concat(["controls/actual-root-control-review.json","controls/actual-independent-control-review.json"]);
 groups.preflight=["preflight.json"];
 groups.foundation_evidence=je("baseline_member_bound").groups.find(x=>x.name==="foundation_evidence").paths;
 groups.additional_original_evidence=[];
 for(const m of descriptor.modules){const mod=m.expected.module,base="original-additional/"+mod+"/";groups.additional_original_evidence.push("original-inputs/"+mod+".provenance.json",base+"intake-review.json");const chosen=["manifest","accepted_module","source_member","audit_member","dependency_context","run_identity","native_result"].map(k=>m[k]).concat(m.stage_receipts,m.stage_logs,m.stage_started,m.cohort_receipt?[m.cohort_receipt]:[]);groups.additional_original_evidence.push(...chosen.map(p=>base+p.member),"original-additional-restoration/"+mod+".json");}
 groups.additional_original_evidence.push("original-four-additional-dependencies.json");
 const targets=transcript.scope.targets,mp=m=>m.replace(/\./g,"/");
 groups.preparation=targets.map(t=>"target-sources/"+mp(t.module)+".lean.txt").concat(targets.map((t,i)=>"ImportedAudit"+(i+1)+".lean.txt"),["runtime_manifest.original.json","dependency-context.json","provider-downloads.json"]);
 groups.native_attempt=saved.stages.flatMap(s=>["stages/"+s.name+".started.json","stages/"+s.name+".json","logs/"+s.name+".log"]).concat(saved.accepted.map(m=>"accepted-modules/"+m.module+".json"),["native-attempt-started.json","native-attempt-result.json","phase-execute-failure.json"]);
 groups.collector=targets.flatMap(t=>["original-target-inputs/"+t.module+"/source.lean.txt","original-target-inputs/"+t.module+"/audit.lean.txt"]).concat(targets.map(t=>"actual-target-files/"+mp(t.module)+".lean"),saved.accepted.map(t=>"actual-target-files/"+mp(t.module)+".olean"),targets.map((t,i)=>"actual-imported-audits/ImportedAudit"+(i+1)+".lean.txt"),["actual-context-inventory.json","actual-provider-files/runtime_manifest.json","workflow-logs/r95-affine-nine-consumers-preflight.log","workflow-logs/r95-affine-nine-consumers-preparation.log","workflow-logs/r95-affine-nine-consumers-native.log","actual-run-identity.json","artifact-bindings.json"]);
 for(const g of bound.groups)check("Independently derived path group "+g.name,g.count===groups[g.name].length&&seteq(g.paths,groups[g.name]));
 const paths=Object.values(groups).flat(),carrier=paths.map(p=>"members/"+p).concat(bound.transport_extra_paths);
 check("Exact171 original member set from collector",paths.length===171&&new Set(paths).size===171&&seteq(paths,bound.expected_original_member_paths)&&bound.expected_original_members===171&&bound.expected_original_manifest_pins===170);
 check("Saved upload declared171 regular files",/171 files/.test(ext("saved_terminal")));
 check("Exact artifact identity from saved original upload lines",ext("saved_terminal").includes("Uploaded bytes 7573863")&&ext("saved_terminal").includes("SHA256 digest of uploaded artifact zip is "+original.artifact_sha256)&&ext("saved_terminal").includes("Final size is 7573863 bytes. Artifact ID is 17912007860"));
 check("Actual member count not invented",bound.actual_original_member_count===null&&bound.actual_original_manifest_pins===null&&bound.current_carrier===null&&bound.current_intake===null);
 check("Fourteen transport paths/185 complete unique carrier paths",bound.transport_extra_paths.length===14&&carrier.length===185&&new Set(carrier).size===185&&Array.isArray(bound.expected_carrier_paths)&&seteq(carrier,bound.expected_carrier_paths));
 check("Carrier cap fits complete compare300",bound.max_members_proposed===171&&bound.max_carrier_files_proposed===185&&bound.complete_compare_limit===300&&carrier.length<300);
 const chunks=bound.chunks;
 check("Four exact contiguous chunks cover7573863",chunks.length===4&&chunks.every((c,i)=>c.index===i&&c.offset===i*2097152&&c.bytes===(i<3?2097152:1282407)&&c.sha256===null&&c.git_blob===null)&&chunks.reduce((n,c)=>n+c.bytes,0)===7573863);
 check("Whole-ZIP no stored-blob fabrication",storage.shared_storage_fields.original_zip_git_blob===null&&storage.shared_storage_fields.original_zip_path===null&&storage.shared_storage_fields.computed_original_zip_git_blob===null);
 check("Fixed caps preserve previous safe budgets",eq(storage.caps,{archive_bytes:67108864,member_bytes:67108864,total_expanded_bytes:268435456,zip_members:171,carrier_files:185,api_response_bytes:16777216,chunk_bytes:2097152,copier_wall_seconds:1200,workflow_minutes:30}));
 const required=[
 ["validate_request",'value.get("status")=="FROZEN" and value.get("root_control_review")=="PASS"'],
 ["validate_request",'value.get("proof_native_commands")==0 and value.get("artifact_download_attempts")==1'],
 ["Export.preflight",'os.environ.get("GITHUB_RUN_ATTEMPT")=="1"'],
 ["Export.preflight",'{REQUEST_PATH,WORKFLOW} and len(files)==2'],
 ["Export.preflight",'need(value is None,"CARRIER_ALREADY_EXISTS")'],
 ["Export.download_once",'self.receipt["artifact_download_attempts"]==0'],
 ["Export.download_once",'self.receipt["artifact_download_attempts"]=1'],
 ["Export.download_once",'not request.has_header("Authorization")'],
 ["Export.download_once",'total==ORIGINAL["artifact_bytes"] and digest.hexdigest()==ORIGINAL["artifact_sha256"]'],
 ["Export.preserve_archive",'len(chunks)==4 and chunks[-1]["bytes"]==1282407'],
 ["Export.original_metadata",'run.get("head_branch")=="research/serotine95-affine-nine-consumers-r1-native-20261224"'],
 ["Export.original_metadata",'job.get("conclusion")=="failure"'],
 ["Export.publish_ref",'current.get("object",{}).get("sha")==self.activation'],
 ["Export.publish_ref",'self.carrier_sha+":"+REMOTE_REF'],
 ["Export.publish_ref",'observed.get("object",{}).get("sha")==self.carrier_sha']];
 for(const [name,needle] of required)check("Specific fail-closed guard "+name+"/"+needle,region(name).includes(needle));
 check("Workflow remains unarmed template with30minute bound",workflow.includes("timeout-minutes: 30")&&workflow.includes("cancel-in-progress: false")&&workflow.includes("persist-credentials: false")&&!workflow.includes("workflow_dispatch")&&workflow.includes(req.branch)&&req.workflow.endsWith("research-serotine95-nine-fourteen-original-archive.yml"));
 check("Workflow contains no proof process",!/\b(?:lake|lean4checker|lean)\b/.test(workflow));
 check("Intake readiness explicitly pending",route.readiness===false&&route.expected_original_members===171&&route.expected_manifest_pins===170&&route.expected_carrier_files===185&&route.native_calls===0&&route.intake_invocations===0&&route.chunk_body_reads===0);
 check("Core/final commit identity and preserved parent",I.metadata.core_commit.sha===core&&eq(I.metadata.core_commit.parents.map(p=>p.sha),["65e0f95568d814941f675dc5176766898e3a316a"])&&I.metadata.final_commit.sha===final);
 const bc=coreDelta.changes[0];check("Complete current contract raw inverse",coreDelta.changes.length===1&&bc.before===ext("core_contract")&&bc.after===cur("CONTROL_REVIEW_CONTRACT.json")&&pinok(bc.before,bc.before_pin)&&pinok(bc.after,bc.after_pin));
 let objBefore=JSON.parse(bc.before),objAfter=JSON.parse(bc.after);
 for(const f of bc.leaf_changes){let o=objBefore;for(const k of f.path.slice(0,-1))o=o[k];const k=f.path[f.path.length-1];check("Final contract forward leaf "+f.path.join("."),eq(o[k],f.before)&&f.before===null&&f.after===core);o[k]=f.after;}
 check("Eleven final documentary fields reconstruct exact contract",bc.leaf_changes.length===11&&eq(objBefore,objAfter));
 for(const f of [...bc.leaf_changes].reverse()){let o=objAfter;for(const k of f.path.slice(0,-1))o=o[k];o[f.path[f.path.length-1]]=f.before;}
 check("Final contract complete inverse",eq(objAfter,JSON.parse(bc.before)));
 const allowedCore=["CONTROL_REVIEW_CONTRACT.json","CORE_BINDING_DELTA.json","CORE_READBACK_RECEIPT.json"].map(n=>prefix+"/"+n),cf=I.metadata.core_to_binding.files,ff=I.metadata.binding_to_final.files;
 check("Only three documentary paths from core to binding",seteq(cf.map(f=>f.filename),allowedCore)&&cf.length===3&&cf.filter(f=>f.status==="modified").length===1);
 check("Final child adds only publication receipt",ff.length===1&&ff[0].filename===prefix+"/PUBLICATION_READBACK.json"&&ff[0].status==="added");
 return {schema:"p196-independent-nine-fourteen-archive-checks-v1",checks_passed:C.filter(c=>c.pass).length,checks_failed:C.filter(c=>!c.pass).length,checks:C,derived_member_groups:Object.fromEntries(Object.entries(groups).map(([k,v])=>[k,{count:v.length,paths:v}])),observed_callables:{regions:newRegions.length,callables:32,unchanged:same,changed},operations:{original_endpoints:0,binary_reads:0,native_commands:0,archive_program_invocations:0,self_test_invocations:0,validator_invocations:0,ref_mutations:0}};
}
