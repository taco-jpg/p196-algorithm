return function verifyNineTwo(I,H,regions){
 const out=[];const C=(id,ok,evidence)=>out.push({id,status:ok?"PASS":"FAIL",evidence});const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const pin=(s,p)=>{const q=H.pin(s);return q.bytes===p.bytes&&q.sha256===p.sha256&&q.git_blob_sha1===(p.git_blob_sha1||p.git_blob);};
 const P=n=>JSON.parse(I.current[n]),core="ed6981915ca3df6106e7b5744b39ddacb89807d6",prefix=I.prefix,mod="P196.Actual196NongrowthAdjacency.NineTwoSevenAffineIncomingProfile";
 const co=P("CONTROL_REVIEW_CONTRACT.json"),d=P("CONTROL_DELTA.json"),fb=P("FUNCTION_BINDINGS.json"),mb=P("MEMBER_BOUND.json"),ob=P("ORIGINAL_BINDINGS.json"),rq=P("REQUEST.json"),st=P("STORAGE_CONTRACT.json"),pr=P("PREPARATION.json"),rt=P("INTAKE_ROUTE.json"),ac=JSON.parse(I.authority.acceptance),br=JSON.parse(I.baseline.review),bu=JSON.parse(I.baseline.bundle);
 const b64=s=>{const bytes=[];for(const ch of s){const p=ch.codePointAt(0);if(p<128)bytes.push(p);else if(p<2048)bytes.push(192|(p>>6),128|(p&63));else if(p<65536)bytes.push(224|(p>>12),128|((p>>6)&63),128|(p&63));else bytes.push(240|(p>>18),128|((p>>12)&63),128|((p>>6)&63),128|(p&63));}const t="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";let s2="";for(let i=0;i<bytes.length;i+=3){const a=bytes[i],b=bytes[i+1],c=bytes[i+2];s2+=t[a>>2]+t[((a&3)<<4)|((b||0)>>4)]+(b===undefined?"=":t[((b&15)<<2)|((c||0)>>6)])+(c===undefined?"=":t[c&63]);}return s2;};
 C("contract_snapshot",co.reviewed_commit===core&&co.source_snapshot===core&&co.required_report_reviewed_commit===core,core);
 C("contract_schema",co.required_report_schema==="p196-independent-original-archive-control-review-v1"&&co.required_report_status==="PASS",co.required_report_schema);
 C("eight_roles",Object.keys(co.input_roles).length===8,Object.keys(co.input_roles));
 for(const [n,p]of Object.entries(co.input_roles)){C("role_hash_"+n,pin(I.current[n],p),H.pin(I.current[n]));C("role_core_"+n,p.commit===core&&p.path===prefix+"/"+n&&I.metadata.core_directory.some(x=>x.path===p.path&&x.sha===p.git_blob_sha1),p.path);}
 C("baseline_genuine_report",pin(I.baseline.review,co.baseline_genuine_review)&&br.status==="PASS"&&br.reviewed_commit==="db16329a24f6e7d7df5394891d2993b12045ef82"&&br.checks_failed===0,br.checks_passed);
 for(const [role,bn,cn,n] of [["controller","archive_original.py","archive_original.py",18],["hook","expected_head_hook.py","expected_head_hook.py",1],["workflow","research-serotine95-outer-one-original-archive.yml.txt","research-serotine95-nine-two-original-archive.yml.txt",5]]){
  const old=I.baseline[bn],cur=I.current[cn],patches=d.text_deltas[role],bf=bu.files[I.base_prefix+"/"+bn];let s=old;
  C(role+"_baseline_pin",pin(old,br.input_roles[bn]),H.pin(old));
  C(role+"_actual_executed_bytes",bf.encoding==="base64"&&pin(old,bf)&&b64(old)===bf.content,bf.git_blob);
  C(role+"_delta_count",patches.length===n,n);
  for(const [i,p]of patches.entries()){const n=s.split(p.before).length-1;C(role+"_forward_"+i,n===p.occurrences&&pin(p.before,p.before_pin)&&pin(p.after,p.after_pin),{label:p.label,occurrences:n});s=s.split(p.before).join(p.after);}
  C(role+"_whole_forward",s===cur,H.pin(s));
  for(const [i,p]of [...patches].reverse().entries()){const n=s.split(p.after).length-1;C(role+"_inverse_"+i,n===p.occurrences,n);s=s.split(p.after).join(p.before);}
  C(role+"_whole_inverse",s===old,H.pin(s));
 }
 const oldr=regions(I.baseline["archive_original.py"]),newr=regions(I.current["archive_original.py"]),changed=[];
 C("all_regions_count",oldr.length===35&&newr.length===35&&fb.regions.length===35,35);
 for(const r of newr){const b=oldr.find(x=>x.name===r.name),f=fb.regions.find(x=>x.name===r.name);C("region_"+r.name,!!b&&!!f&&pin(b.body,f.before)&&pin(r.body,f.after)&&(b.body===r.body)===f.byte_identical,r.kind);if(r.kind==="def"&&b.body!==r.body)changed.push(r.name);}
 C("exact_seven_literal_changed_callables",eq(changed,["validate_request","Export.__init__","Export.original_metadata","Export.preserve_archive","Export.preserve_controls","Export.publish_commit","self_test"]),changed);
 C("twenty_five_unchanged_of32",newr.filter(x=>x.kind==="def").length===32&&changed.length===7&&fb.byte_identical_callables===25,25);
 const oldh=regions(I.baseline["expected_head_hook.py"]);for(const r of regions(I.current["expected_head_hook.py"])){const b=oldh.find(x=>x.name===r.name),f=fb.hook_functions.find(x=>x.name===r.name);C("hook_"+r.name,!!b&&!!f&&b.body===r.body&&pin(r.body,f.pin),H.pin(r.body));}
 for(const f of d.metadata_frames){const n=f.path.split("/").pop();C("metadata_before_"+n,pin(f.before,br.input_roles[n])&&pin(f.before,f.before_pin),H.pin(f.before));C("metadata_after_"+n,f.after===I.current[n]&&pin(f.after,f.after_pin),H.pin(f.after));}
 const bd=P("FINAL_BINDING_DELTA.json"),fr=bd.frames[0];let before=JSON.parse(fr.before),forward=JSON.parse(fr.before);
 C("binding_one_frame",bd.frames.length===1&&fr.path===prefix+"/CONTROL_REVIEW_CONTRACT.json",fr.path);
 C("binding_before_core",pin(fr.before,fr.before_pin)&&I.metadata.core_directory.some(x=>x.path===fr.path&&x.sha===fr.before_pin.git_blob),H.pin(fr.before));
 C("binding_after_current",fr.after===I.current["CONTROL_REVIEW_CONTRACT.json"]&&pin(fr.after,fr.after_pin),H.pin(fr.after));
 for(const [i,c]of fr.changes.entries()){let x=forward;for(const k of c.path.slice(0,-1))x=x[k];const k=c.path.at(-1);C("binding_field_"+i,c.operation==="replace"&&x[k]===null&&c.before===null&&c.after===core,c.path);x[k]=c.after;}
 C("binding11_forward",fr.changes.length===11&&JSON.stringify(forward,null,2)+"\n"===fr.after,fr.changes.length);
 for(const c of [...fr.changes].reverse()){let x=forward;for(const k of c.path.slice(0,-1))x=x[k];x[c.path.at(-1)]=c.before;}
 C("binding_whole_inverse",JSON.stringify(forward,null,2)+"\n"===fr.before,true);
 const changes=I.metadata.core_binding_compare.files,inside=changes.filter(x=>x.filename.startsWith(prefix+"/")),outside=changes.filter(x=>!x.filename.startsWith(prefix+"/"));
 C("packet_final_binding_only",eq(inside.map(x=>[x.filename.slice(prefix.length+1),x.status]),[["CONTROL_REVIEW_CONTRACT.json","modified"],["CORE_READBACK_RECEIPT.json","added"],["FINAL_BINDING_DELTA.json","added"]]),inside.map(x=>x.filename));
 C("interleaved_other_review_only",outside.length===6&&outside.every(x=>x.status==="added"&&x.filename.startsWith("research/checkpoints/serotine134-affine-carry-retry-independent-control-review/")),outside.map(x=>x.filename));
 C("final_receipt_only",I.metadata.binding_final_compare.total_commits===1&&I.metadata.binding_final_compare.files.length===1&&I.metadata.binding_final_compare.files[0].filename===prefix+"/PUBLICATION_READBACK.json"&&I.metadata.binding_final_compare.files[0].status==="added",true);
 C("final_direct_parent",I.metadata.final_commit.parents.length===1&&I.metadata.final_commit.parents[0].sha==="b6928a1831341da334ab0ebe14eee5141e20a15f",true);
 C("original_saved_authority_parent",I.metadata.core_commit.parents.some(x=>x.sha==="450f25141581edfd19ae85f8cf8ecab2d7ba4333"),true);
 for(const [n,k]of [["saved_original_acceptance","acceptance"],["saved_terminal","terminal"],["collector","collector"],["additional_restorer","additional_restorer"],["additional_descriptor","additional_descriptor"]])C("saved_authority_"+n,pin(I.authority[k],mb[n]),H.pin(I.authority[k]));
 C("fixed_original",co.original.run_id===51936027442&&co.original.job_id===160575642811&&co.original.run_attempt===1&&co.original.head_sha==="028d7f33d54dfa66b25167f092179a0078dc57b0"&&eq(rq.original,co.original),co.original);
 C("saved_identity",ac.identity.run_id===co.original.run_id&&ac.identity.job_id===co.original.job_id&&ac.identity.run_attempt===1&&ac.identity.head===co.original.head_sha,ac.identity);
 C("whole_original_failure",co.original.conclusion==="failure"&&ac.original_job_conclusion==="failure"&&ac.full_cohort_native_acceptance===false&&ob.whole_cohort_native_acceptance===false,true);
 const art=ac.artifacts_metadata.artifacts.find(x=>x.id===17906972731);
 C("single_artifact_identity",art&&art.size_in_bytes===7270485&&art.digest==="sha256:"+co.original.artifact_sha256&&eq(art,ob.artifact),art&&{id:art.id,bytes:art.size_in_bytes,digest:art.digest});
 C("exact_original_partition",eq(ob.partition,ac.partition)&&eq(ob.partition.accepted,[mod])&&ob.partition.failed.length===1&&ob.partition.unattempted.length===4,ob.partition);
 C("accepted_original_record",eq(ob.accepted_modules,ac.accepted)&&ac.accepted.length===1&&ob.accepted_endpoint_count===1,mod);
 C("all_stage_records",eq(ob.expected_stages,ac.stages),ac.stages.length);
 C("three_pass_then_failure",eq(ac.stages.map(x=>[x.name,x.status]),[["01-compile","PASS"],["01-replay","PASS"],["01-audit","PASS"],["02-compile","FAILED"]]),true);
 const a=ac.accepted[0];
 C("source_identity",a.source_bytes===11504&&a.source_sha256==="3e9b816f9487dcab95b818fca15214b5a2a03049600842714a3526883e9656f1"&&a.original_source_packet_commit==="98e3c90e64851ff615541ddc94ff6f7466b965b8"&&ob.source_pairs[0].source_origin_commit==="9dde8a3f5430bfec3ef185a7390c5499d4ff3e5b",a.source_sha256);
 C("object_identity",a.object.bytes===1176080&&a.object.sha256==="4726a851ad805bdb9c558e4db17c676bae5977f7fc139ce8b96189df627c221a",a.object);
 C("null_trace_key",a.trace===null&&a.canonical_replay_key===null&&ob.trace===null&&ob.canonical_replay_key===null,true);
 C("full_type_saved_identity",eq(ob.selected_complete_type,ac.full_type_inventory.modules.find(x=>x.module===mod)),mod);
 C("same_object_original_stages",ac.stages.slice(0,3).every(s=>eq(s.object_hashes_after[mod],a.object))&&ac.stages.slice(1,3).every(s=>eq(s.object_hashes_before[mod],a.object)),a.object);
 C("failed_unattempted_no_object",ac.stages.every(s=>Object.entries(s.object_hashes_after).filter(([m])=>m!==mod).every(([,v])=>v===null)),true);
 const names=ac.frozen_scope.targets.map(x=>x.module),g=Object.fromEntries(mb.groups.map(x=>[x.name,x.paths]));
 for(const v of mb.groups)C("member_group_"+v.name,v.count===v.paths.length&&new Set(v.paths).size===v.paths.length,v.count);
 const ctl=[...I.authority.collector.match(/CONTROL_FILES=\[([\s\S]*?)\n\]/)[1].matchAll(/"([^"]+)"/g)].map(x=>"controls/"+x[1]).concat(["controls/actual-root-control-review.json","controls/actual-independent-control-review.json"]);
 C("collector_controls_exact",eq(ctl,g.controls),ctl.length);
 const ds=JSON.parse(I.authority.additional_descriptor),additional=[];
 for(const s of ds.modules){const m=s.expected.module,pins=["manifest","accepted_module","source_member","audit_member","dependency_context","run_identity","native_result"].map(k=>s[k]).concat(s.stage_receipts,s.stage_logs,s.stage_started,s.cohort_receipt?[s.cohort_receipt]:[]),mg=mb.additional_original_groups.find(x=>x.module===m);C("additional_count_"+m,mg&&mg.selected_member_count===pins.length,pins.length);additional.push("original-inputs/"+m+".provenance.json","original-additional/"+m+"/intake-review.json",...pins.map(p=>"original-additional/"+m+"/"+p.member),"original-additional-restoration/"+m+".json");}
 additional.push("original-four-additional-dependencies.json");C("additional81_paths",eq(additional,g.additional_original_evidence)&&additional.length===81,additional.length);
 const pp=names.map(m=>"target-sources/"+m.replaceAll(".","/")+".lean.txt").concat(names.map((m,i)=>"ImportedAudit"+(i+1)+".lean.txt"),["runtime_manifest.original.json","dependency-context.json","provider-downloads.json"]);
 C("preparation15_paths",eq(pp,g.preparation),pp.length);
 const np=ac.stages.flatMap(s=>["stages/"+s.name+".started.json","stages/"+s.name+".json","logs/"+s.name+".log"]).concat(["accepted-modules/"+mod+".json","native-attempt-started.json","native-attempt-result.json","phase-execute-failure.json"]);
 C("native16_paths",eq(np,g.native_attempt),np.length);
 const cp=names.flatMap(m=>["original-target-inputs/"+m+"/source.lean.txt","original-target-inputs/"+m+"/audit.lean.txt"]).concat(names.map(m=>"actual-target-files/"+m.replaceAll(".","/")+".lean"),["actual-target-files/"+mod.replaceAll(".","/")+".olean"],names.map((m,i)=>"actual-imported-audits/ImportedAudit"+(i+1)+".lean.txt"),["actual-context-inventory.json","actual-provider-files/runtime_manifest.json","workflow-logs/r95-affine-nine-consumers-preflight.log","workflow-logs/r95-affine-nine-consumers-preparation.log","workflow-logs/r95-affine-nine-consumers-native.log","actual-run-identity.json","artifact-bindings.json"]);
 C("collector32_paths",eq(cp,g.collector),cp.length);
 const paths=mb.groups.flatMap(x=>x.paths);C("unique185_members",paths.length===185&&new Set(paths).size===185,185);C("manifest184",mb.expected_original_manifest_pins===184&&paths.filter(x=>x!=="artifact-bindings.json").length===184,184);
 C("saved_upload185",I.authority.terminal.includes("185 files uploaded"),true);
 C("saved_upload_identity",I.authority.terminal.includes("17906972731")&&I.authority.terminal.includes("7270485")&&I.authority.terminal.includes(co.original.artifact_sha256),true);
 C("directory_not_claimed_read",mb.actual_original_member_count===null&&mb.actual_original_manifest_pins===null&&mb.status==="SOURCE_DERIVED_BOUND_ARTIFACT_DIRECTORY_UNREAD",mb.status);
 C("four_exact_consecutive_chunks",mb.chunks.length===4&&mb.chunks.every((c,i)=>c.index===i&&c.offset===i*2097152&&c.bytes===(i<3?2097152:979029)&&c.sha256===null&&c.git_blob===null)&&mb.chunks.reduce((n,c)=>n+c.bytes,0)===7270485,mb.chunks);
 C("carrier199_below300",mb.transport_extra_paths.length===14&&new Set(mb.transport_extra_paths).size===14&&mb.expected_carrier_paths===199&&185+14===199&&199<mb.github_compare_complete_file_list_limit,199);
 C("resource_caps",eq(st.caps,{archive_bytes:67108864,member_bytes:67108864,total_expanded_bytes:268435456,zip_members:185,carrier_files:199,api_response_bytes:16777216,chunk_bytes:2097152,copier_wall_seconds:1200,workflow_minutes:30}),st.caps);
 const nr=Object.fromEntries(newr.map(x=>[x.name,x.body])),wf=I.current["research-serotine95-nine-two-original-archive.yml.txt"];
 C("request_unfrozen",rq.status==="UNFROZEN"&&rq.root_control_review===null&&rq.root_control_review_evidence===null&&rq.expected_activation_parent_sha===null,rq.status);
 C("one_future_acquisition_no_proof",rq.proof_native_commands===0&&rq.artifact_download_attempts===1&&eq(rq.original_artifact_acquisitions,{prior:0,current:1,total:1}),true);
 C("distinct_single_ref",rq.publish_mode==="expected-head-nonforce-single-ref"&&rq.branch==="research/serotine95-nine-two-archive-20261224",rq.branch);
 C("freeze_guard",nr.validate_request.includes('value.get("status")=="FROZEN"')&&nr.validate_request.includes('value.get("root_control_review")=="PASS"'),true);
 C("attempt_receipted_before_download",nr["Export.download_once"].indexOf('self.receipt["artifact_download_attempts"]=1')<nr["Export.download_once"].indexOf("self.opener.open")&&nr["Export.download_once"].indexOf("self.write_receipt()")<nr["Export.download_once"].indexOf("self.opener.open"),true);
 C("storage_no_authorization",nr["Export.download_once"].includes('not request.has_header("Authorization")')&&nr["Export.download_once"].includes("range(4)"),true);
 C("complete_crc_manifest_join",nr["Export.preserve_members"].includes("info.CRC")&&nr["Export.preserve_members"].includes('set(records)==set(pins)|{"artifact-bindings.json"}')&&nr["Export.preserve_members"].includes('"partial_acceptance":"NOT_INTERPRETED_BY_TRANSPORT"'),true);
 C("intake_not_fabricated",ob.actual_artifact_requests===0&&ob.actual_carrier===null&&ob.actual_restoration_descriptor===null&&ob.actual_intake_report===null&&rt.actual_report===null&&rt.actual_descriptor===null&&rt.intake_code===null&&rt.intake_review===null&&rt.intake_invocations===0,rt.status);
 C("preparation_inactive",pr.activation_parent===null&&pr.root_control_review===null&&pr.independent_control_review===null&&pr.actual_carrier===null&&pr.actual_intake_report===null&&pr.actual_descriptor===null,pr.status);
 C("workflow_fixed_bounded",wf.includes(rq.branch)&&wf.includes("cancel-in-progress: false")&&wf.includes("timeout-minutes: 30")&&wf.includes("persist-credentials: false"),true);
 C("workflow_no_proof_command",!/\b(?:lean|lake|kernel-replay|official-checker)\b/.test(wf),true);
 C("publication_failclosed",nr["Export.publish_ref"].includes("REF_MOVED_OR_RETIRED_BEFORE_PUSH")&&nr["Export.publish_ref"].includes("EXPECTED_HEAD_HOOK_RECEIPT_MISMATCH")&&nr["Export.publish_ref"].includes("PUBLISHED_REF_READBACK_MISMATCH")&&!nr["Export.publish_ref"].includes('"--force"'),true);
 C("transport_separate_from_native",nr["Export.publish_ref"].includes('"native_proof_acceptance":"NOT_ASSESSED_BY_TRANSPORT"'),true);
 return{schema:"p196-r126-nine-two-original-control-checks-v1",checks_passed:out.filter(x=>x.status==="PASS").length,checks_failed:out.filter(x=>x.status==="FAIL").length,checks:out};
};
