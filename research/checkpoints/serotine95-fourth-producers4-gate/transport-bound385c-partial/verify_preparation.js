/* Author metadata checks only. No network, Python, original-byte intake or native calls. */
function verifyBound385cPreparation(input, H, U, HB) {
  const checks=[],fixtures=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const check=(name,pass)=>checks.push({name,pass:!!pass});
  const C=input.current["archive_original.py"],W=input.current[input.workflowName];
  const R=JSON.parse(input.current["REQUEST.json"]),B=JSON.parse(input.current["ORIGINAL_BINDINGS.json"]);
  const E=JSON.parse(input.current["EXPECTED_MODULE_BINDING.json"]),S=JSON.parse(input.current["STORAGE_CONTRACT.json"]),I=JSON.parse(input.current["INTAKE_CONTRACT.json"]);
  const O=JSON.parse(input.originalRecordText),scope=JSON.parse(input.originalScopeText),T=scope.targets[0],base=input.baseline;
  function patches(before,after,ps,label){
    let t=before;
    for(const p of ps){
      check(label+" "+p.id+" forward span",t.slice(p.offset_utf16,p.offset_utf16+p.before.length)===p.before);
      t=t.slice(0,p.offset_utf16)+p.after+t.slice(p.offset_utf16+p.before.length);
    }
    check(label+" complete forward",t===after);
    for(const p of [...ps].reverse()){
      check(label+" "+p.id+" inverse span",t.slice(p.offset_utf16,p.offset_utf16+p.after.length)===p.after);
      t=t.slice(0,p.offset_utf16)+p.before+t.slice(p.offset_utf16+p.after.length);
    }
    check(label+" complete inverse",t===before);
  }
  patches(base.controller.content,C,input.controllerPatches,"controller");
  patches(base.workflow.content,W,input.workflowPatches,"workflow");
  check("exact15controller/4workflow edits",input.controllerPatches.length===15&&input.workflowPatches.length===4);
  check("hook byte-identical",input.current["expected_head_hook.py"]===base.hook.content);
  for(const [name,text] of Object.entries(input.current)){
    const actual=H(text),pin=input.currentPins[name];
    for(const k of ["bytes","sha256","git_blob"])check("source "+name+" "+k,actual[k]===pin[k]);
  }
  for(const rb of input.readbacks)check("full remote readback "+rb.name,rb.full_bytes_equal===true&&eq(H(input.current[rb.name]),{bytes:rb.bytes,sha256:rb.sha256,git_blob:rb.git_blob}));
  check("eight complete initial readbacks",input.readbacks.length===8);
  for(const [name,v] of Object.entries(base))check("baseline "+name+" Git identity",H(v.content).git_blob===v.sha);
  function spans(code){
    const ms=[...code.matchAll(/^(def|class) ([A-Za-z0-9_]+)/gm)],out={};
    for(let i=0;i<ms.length;i++){
      const block=code.slice(ms[i].index,i+1<ms.length?ms[i+1].index:code.length);
      if(ms[i][1]==="def")out[ms[i][2]]=block;
      else{
        const mm=[...block.matchAll(/^    def ([A-Za-z0-9_]+)/gm)];
        for(let j=0;j<mm.length;j++)out[ms[i][2]+"."+mm[j][1]]=block.slice(mm[j].index,j+1<mm.length?mm[j+1].index:block.length);
      }
    }
    return out;
  }
  const old=spans(base.controller.content),now=spans(C);
  const changed=["validate_request","Export.__init__","Export.preserve_archive","Export.preserve_controls","Export.publish_commit","self_test"];
  check("all29callables preserved",eq(Object.keys(old),Object.keys(now))&&Object.keys(now).length===29);
  check("only six documented callable spans change",eq(Object.keys(old).filter(k=>old[k]!==now[k]),changed));
  for(const b of input.functionBindings.bindings){
    check(b.name+" old full span pin",eq(H(old[b.name]),b.before));
    check(b.name+" new full span pin",eq(H(now[b.name]),b.after));
    check(b.name+" unchanged flag",b.unchanged===(old[b.name]===now[b.name]));
  }
  check("23 full callable bodies unchanged",input.functionBindings.unchanged_callable_count===23);
  check("publish_commit differs only in documentary run label",now["Export.publish_commit"].replace("Archive unchanged original run 51857840855 partial evidence bytes; no proof execution","Archive unchanged original run 51839752268 partial evidence bytes; no proof execution")===old["Export.publish_commit"]);
  check("complete comparison guard preserved",now["Export.publish_commit"].includes('len(changed)==len(expected) and {x["filename"] for x in changed}==set(expected)')&&now["Export.publish_commit"].includes('x.get("sha")==expected[x["filename"]]'));
  check("request exact original dictionary guard",now.validate_request.includes('value.get("original")==ORIGINAL'));
  check("fixed original dictionaries agree",eq(R.original,B.original)&&eq(R.original,S.original)&&eq(R.original,I.original));
  check("actual original evidence hash",eq(H(input.originalRecordText),{bytes:B.original_record.bytes,sha256:B.original_record.sha256,git_blob:B.original_record.git_blob}));
  check("actual original scope hash",eq(H(input.originalScopeText),{bytes:B.original_scope.bytes,sha256:B.original_scope.sha256,git_blob:B.original_scope.git_blob}));
  const fixed={run_id:51857840855,run_attempt:1,job_id:160325600517,head_sha:"ceaae934209136d085852bcdb626d093d3f97d5a",conclusion:"failure",artifact_id:17876905939,artifact_bytes:54774022,artifact_sha256:"46ad41f8cec4df4c6240c5627ebb11a7c54eecde393f5238325087662c83ec08",metadata_checkpoint:"f3f065aa9a913bd7a76ad2c43a4441e46ba1f23d"};
  check("exact fixed original identity",eq(R.original,fixed));
  check("native run/job/head observed",O.run_id===fixed.run_id&&O.job_id===fixed.job_id&&O.head===fixed.head_sha&&O.run_attempt===1);
  const a=O.artifact_metadata.artifacts.find(x=>x.id===fixed.artifact_id);
  check("artifact metadata identity",a.size_in_bytes===fixed.artifact_bytes&&a.digest==="sha256:"+fixed.artifact_sha256&&a.workflow_run.id===fixed.run_id&&a.workflow_run.head_sha===fixed.head_sha);
  check("uploader263 observation retained",B.observed_uploader_file_count===263&&O.original_terminal_log.includes(B.observed_uploader_evidence_line)&&B.observed_uploader_evidence_line.includes("263 files"));
  check("directory and member pins still unobserved",B.actual_zip_member_count===null&&B.actual_manifest_pin_count===null);
  check("whole original cohort remains failed",O.native_cohort_acceptance===false&&B.original_cohort_native_acceptance===false&&R.original.conclusion==="failure");
  check("one accepted observation copied exactly",O.accepted_modules.length===1&&eq(B.selected_accepted_module_observation,O.accepted_modules[0]));
  const A=O.accepted_modules[0];
  check("accepted Bound status and exact module",A.status==="STANDALONE_ACCEPTED_MODULE"&&A.module===E.module&&E.module===T.module);
  check("both original endpoints",E.endpoints.length===2&&eq(E.endpoints,T.endpoints)&&eq(E.endpoints,A.endpoints));
  check("native source head/snapshot/source bytes",A.source_commit===E.source_commit&&A.original_source_packet_commit===E.original_source_packet_commit&&A.source_sha256===E.source.sha256&&A.source_bytes===E.source.bytes);
  check("genuine source origin preserved",B.source_origin.commit===T.source_origin_commit&&T.source_origin_commit==="385c708518f2f16b23a414b3a678b5b298a2a1a7");
  check("genuine audit origin preserved",B.audit_origin.commit===T.audit_origin_commit&&T.audit_origin_commit===T.source_origin_commit);
  check("genuine prior source review preserved",eq(B.original_source_api_review,T.original_source_review));
  check("source pins from original descriptor",eq(E.source,{bytes:T.source_bytes,sha256:T.source_sha256,git_blob:T.source_git_blob}));
  check("audit pins from original descriptor",eq(E.audit,{bytes:T.audit_bytes,sha256:T.audit_sha256,git_blob:T.audit_git_blob}));
  check("expected dictionaries identical",eq(E,I.expected)&&eq(E,B.expected));
  check("null standalone trace/key",A.trace===null&&A.canonical_replay_key===null);
  check("accepted object exact",A.object.bytes===1640208&&A.object.sha256==="baa931c10fa75bb971ee7af150b36cc6177c202d7025eeac37d76fdf225e4c71"&&eq(I.object_expected,A.object));
  check("nine original contexts preserved",B.original_context_count===9&&eq(B.original_context_modules,scope.selected_old_modules)&&eq(I.original_context.modules,scope.selected_old_modules));
  check("truthful two project imports",eq(E.imports,T.imports)&&eq(E.source_imports,T.source_imports)&&eq(E.imports,E.source_imports)&&E.imports.length===2&&E.imports.every(x=>x.startsWith("P196.")));
  check("successful stages copied verbatim",eq(B.completed_stage_json_observations,O.stage_receipts.slice(0,3)));
  check("failed stage copied verbatim",eq(B.failed_forward_stage_json_observation,O.stage_receipts[3]));
  check("Forward failed/Q9 unattempted exact",eq(B.unaccepted_modules_observed,O.unaccepted_modules)&&O.unaccepted_modules[0].status==="FAILED_COMPILE_NO_OBJECT"&&O.unaccepted_modules[1].status==="NOT_ATTEMPTED_AFTER_PRIOR_FAILURE");
  check("zero old builds/replays preserved",O.old_module_builds===0&&O.old_module_replays===0&&B.old_builds===0&&B.old_replays===0);
  for(let j=0;j<3;j++){
    const st=O.stage_receipts[j],p=A.stage_receipts[j];
    check(st.name+" flags",st.name===["01-compile","01-replay","01-audit"][j]&&st.status==="PASS"&&st.returncode===0&&!st.timed_out&&!st.interrupted&&!st.warning_seen);
    check(st.name+" original receipt SHA",p.name===st.name&&p.status==="PASS"&&I.stage_receipt_sha256[st.name]===p.sha256);
    check(st.name+" original log SHA",I.stage_log_sha256[st.name]===st.log_sha256);
    check(st.name+" direct objects",eq(st.direct_dependency_bindings,I.original_context.direct_object_bindings));
    check(st.name+" original context SHA",st.dependency_context_sha256===A.dependency_context_sha256&&st.dependency_context_sha256===I.original_context.dependency_context_sha256);
  }
  for(const ep of E.endpoints){
    check(ep+" complete public type",B.full_public_types[ep]===T.expanded_audit_types[ep]&&I.full_public_types[ep]===T.expanded_audit_types[ep]);
    check(ep+" complete source declaration",B.full_source_declarations[ep]===T.public_source_types[ep]);
    check(ep+" original axioms",eq(A.observed_axioms[ep],["Classical.choice","Quot.sound","propext"]));
  }
  const caps={archive_bytes:67108864,member_bytes:67108864,total_expanded_bytes:268435456,zip_members:263,carrier_files:300,api_response_bytes:16777216,chunk_bytes:2097152,copier_wall_seconds:1200,workflow_minutes:30};
  check("all declared caps exact",eq(S.caps,caps));
  for(const line of ["MAX_ARCHIVE=64*1024**2","MAX_MEMBER=64*1024**2","MAX_TOTAL=256*1024**2","MAX_MEMBERS=263","MAX_FILES=300","MAX_API=16*1024**2","CHUNK=2*1024**2","BUDGET=1200"])check("executable "+line,C.split("\n").includes(line));
  check("fixed original fits64MiB restored cap",fixed.artifact_bytes<caps.archive_bytes&&caps.archive_bytes<77848984);
  check("27parts exact coverage",26*2097152+248070===fixed.artifact_bytes&&S.expected_chunks.count===27&&S.expected_chunks.last_offset===26*2097152&&S.expected_chunks.last_chunk_bytes===248070);
  check("complete carrier upper bound300",263+27+1+2+4+1+2===300&&S.compare_api_limit.max_files===300);
  check("all four metadata responses retained",eq([...C.matchAll(/self\.metadata\["([^"]+)"\]\s*=/g)].map(x=>x[1]),["activation-commit.json","original-run.json","original-job.json","original-artifact.json"]));
  check("exact four generated controls bundled",now["Export.preserve_controls"].includes('for path in (REQUEST_PATH,PACKET+"/archive_original.py",PACKET+"/expected_head_hook.py",TEMPLATE):')&&now["Export.preserve_controls"].includes('need(len(controls)==4,"CONTROL_BUNDLE_CARDINALITY")'));
  check("bundle exact bytes/SHA/Git/base64",now["Export.preserve_controls"].includes('{"bytes":len(raw),"sha256":sha(raw),"git_blob":git_blob(raw),')&&now["Export.preserve_controls"].includes('"encoding":"base64","content":base64.b64encode(raw).decode("ascii")'));
  check("all original members remain separate",old["Export.preserve_members"]===now["Export.preserve_members"]&&S.control_provenance.original_artifact_members_bundled===0);
  check("stored whole ZIP remains absent",S.shared_storage_fields.original_zip_git_blob===null&&S.shared_storage_fields.original_zip_path===null&&S.shared_storage_fields.original_zip_git_blob_status==="ABSENT"&&I.planned_descriptor_archive.path===null&&I.planned_descriptor_archive.git_blob===null);
  check("map identity distinct from archive identity",S.chunk_map.separate_stored_file_identity===true&&now["Export.preserve_archive"].includes('"bytes":len(manifest_raw)'));
  check("actual storage schemas v2 preserved",C.includes('"p196-exact-consecutive-zip-chunks-v2"')&&C.includes('"p196-carrier-file-inventory-v2"')&&C.includes('"p196-original-byte-carrier-receipt-v2"'));
  check("download counter precedes endpoint call",now["Export.download_once"].indexOf('self.receipt["artifact_download_attempts"]=1')<now["Export.download_once"].indexOf('"/actions/artifacts/"'));
  check("one original endpoint call site",C.split('API+"/actions/artifacts/"+str(ORIGINAL["artifact_id"])+"/zip"').length-1===1);
  check("no storage authorization forwarding",now["Export.download_once"].includes('need(not request.has_header("Authorization"),"STORAGE_AUTHORIZATION_FORBIDDEN")'));
  check("failure retains raw ZIP without retry",W.includes('/original.zip')&&now["Export.download_once"].includes('"DUPLICATE_ARTIFACT_DOWNLOAD"')&&now.main.includes('"FAILED_NO_ALTERNATIVE_ROUTE"'));
  check("original workflow runtime controls",W.includes("timeout-minutes: 30")&&W.includes("cancel-in-progress: false")&&W.includes("fetch-depth: 0")&&W.includes("persist-credentials: false"));
  check("no workflow native command",!/run:\s*(?:lake|lean|lean4checker)\b/.test(W));
  check("request inactive and root review absent",R.status==="UNFROZEN"&&R.root_control_review===null&&R.root_control_review_evidence===null&&R.expected_activation_parent_sha===null);
  check("authorized first acquisition0/1/1",eq(R.original_artifact_acquisitions,{prior:0,current:1,total:1})&&eq(R.original_artifact_acquisitions,I.original_artifact_acquisitions_authorized));
  check("request exact control hashes",R.controller_sha256===H(C).sha256&&R.hook_sha256===H(input.current["expected_head_hook.py"]).sha256&&R.workflow_sha256===H(W).sha256);
  check("case provenance consistent",eq(R.storage_provenance,S.storage_provenance)&&R.storage_schema===S.storage_schema&&R.storage_schema==="p196-bound385c-chunk-only-storage-v1");
  check("zero requested native commands",R.proof_native_commands===0&&R.artifact_download_attempts===1);
  check("no actual carrier/intake claimed",B.actual_carrier===null&&B.actual_intake===null&&S.actual_carrier===null&&S.actual_intake===null);
  check("all future bindings pending",Object.values(I.pending_bindings).every(x=>x===null));
  check("seven truthful artifact metadata fields",eq(Object.keys(I.planned_original_artifact_metadata),["artifact_id","bytes","sha256","run_id","job_id","source_commit","raw_payload_status"])&&I.planned_original_artifact_metadata.raw_payload_status===null);
  check("local ZIP name only for reconstruction",I.planned_descriptor_archive.local_file_role==="RECONSTRUCTED_EVIDENCE_NAME_ONLY"&&I.planned_descriptor_archive.whole_blob_status==="ABSENT");
  check("new Bound chunk reader explicitly required",I.consumer.requires_new_fixed_chunk_reader===true&&I.consumer.existing_growing_boundary_reader_is_not_a_bound385c_reader===true&&I.consumer.requires_std_reader_extension===false);
  check("preparation zero payload/native actions",Object.values(I.invocation_boundary).every(x=>x===0)&&S.actual_original_artifact_requests===0&&B.original_job_log_endpoint_calls===0&&B.original_artifact_endpoint_calls===0&&B.new_proof_commands===0);
  check("no inherited Serotine95 activator",eq(input.baseWorkflowNames.filter(x=>/^research-serotine95-.*\.yml$/.test(x)),["research-serotine95-metadata.yml"]));
  function encode64(b){const a="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";let s="";for(let j=0;j<b.length;j+=3){const n=(b[j]<<16)|((b[j+1]||0)<<8)|(b[j+2]||0);s+=a[(n>>>18)&63]+a[(n>>>12)&63]+(j+1<b.length?a[(n>>>6)&63]:"=")+(j+2<b.length?a[n&63]:"=");}return s;}
  const paths=S.control_provenance.exact_repository_paths;
  const text=Object.fromEntries(paths.map(p=>[p,input.current[p.slice(input.prefix.length+1)]]));
  const bundle={schema:"p196-bound385c-exact-transport-controls-v1",files:Object.fromEntries(paths.map(p=>{const b=U.utf8encode(text[p]);return[p,{...HB(b),encoding:"base64",content:encode64(b)}];}))};
  function valid(b){
    if(b.schema!==bundle.schema||!eq(Object.keys(b.files).sort(),paths.slice().sort()))throw Error("BUNDLE_PATHS_OR_SCHEMA");
    for(const p of paths){const f=b.files[p];if(f.encoding!=="base64"||!/^([A-Za-z0-9+/]{4})*([A-Za-z0-9+/]{2}==|[A-Za-z0-9+/]{3}=)?$/.test(f.content))throw Error("BUNDLE_ENCODING");const data=U.b64decode(f.content);if(!eq(HB(data),{bytes:f.bytes,sha256:f.sha256,git_blob:f.git_blob})||U.utf8decode(data)!==text[p])throw Error("BUNDLE_BYTES");}
  }
  function fixture(name,change,reject){const b=JSON.parse(JSON.stringify(bundle));if(change)change(b);let accepted=true;try{valid(b);}catch{accepted=false;}fixtures.push({name,expected:reject?"REJECT":"ACCEPT",actual:accepted?"ACCEPT":"REJECT",pass:accepted!==reject});}
  fixture("four inactive control texts roundtrip with both digests",null,false);
  fixture("missing control",b=>delete b.files[paths[0]],true);
  fixture("unexpected original member forbidden",b=>b.files["members/extra"]=b.files[paths[0]],true);
  fixture("size corruption",b=>b.files[paths[0]].bytes++,true);
  fixture("SHA corruption",b=>b.files[paths[0]].sha256="0".repeat(64),true);
  fixture("Git corruption",b=>b.files[paths[0]].git_blob="0".repeat(40),true);
  fixture("wrong encoding",b=>b.files[paths[0]].encoding="utf-8",true);
  fixture("truncated payload",b=>b.files[paths[0]].content=b.files[paths[0]].content.slice(4),true);
  fixture("wrong schema",b=>b.schema="unbound",true);
  return {schema:"p196-bound385c-custody-author-static-checks-v1",status:checks.every(x=>x.pass)&&fixtures.every(x=>x.pass)?"PASS":"FAIL",source_snapshot:input.sourceSnapshot,checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,javascript_bundle_fixtures:{accepted:fixtures.filter(x=>x.actual==="ACCEPT").length,rejected:fixtures.filter(x=>x.actual==="REJECT").length,failed:fixtures.filter(x=>!x.pass).length,cases:fixtures},execution_boundary:{python_executions:0,original_artifact_requests:0,original_job_log_requests:0,intake_invocations:0,native_calls:0},production_python_self_test:{status:"NOT_EXECUTED_IN_PREPARATION",expected_accepted:6,expected_rejected:35,note:"Existing body except the fixed request schema; actual counts remain a future runner observation."},note:"Author metadata checks and JavaScript format fixtures, not independent root review, production Python execution or original-byte intake."};
}
