function(){
 if(load("actual196History05HistoryRootRawAudit"))return load("actual196History05HistoryRootRawAudit").summary;
 const P=load("actual196History05OriginalHistoryFile:complete-prefix.json").value,plan=load("actual196History05HistoryPlan"),master=load("actual196History05OriginalHistoryFile:gate/strict-object-verification.json").value,gate=load("actual196History05OriginalHistory_gate_tree"),reportRoot=load("actual196History05OriginalHistory_report_root"),sourceRoot=load("actual196History05RootOuterFreshParsed_map_root"),commit=load("actual196History05OriginalHistory_report_commit");
 const b64=eval("("+load("DataBase64DecodeFunction")+")"),inflate=eval("("+load("DataInflateZlibFunction")+")"),decode=eval("("+load("DataUtf8DecodeFunction")+")"),sha=eval("("+load("DataSha256BytesFastFunction")+")"),h1=eval("("+load("DataSha1BytesFunction")+")"),utf8=eval("("+load("DataUtf8Function")+")");
 const checks=[],records=[],ck=(name,pass,evidence)=>{checks.push({name,pass:!!pass,evidence});if(!pass){store("actual196History05HistoryRootRawFailed",{checks,records});throw Error(name);}};
 ck("original_one_triple_one_print",P.captured_complete_pairs.length===1&&P.captured_endpoint_count===1&&P.original_blocked_targets.length===3&&P.original_master_status==="failed",1);
 ck("original_run_and_plan",P.source_commit===load("actual196History05OriginalSourceCommit")&&P.run_id==="51965485055"&&P.run_attempt==="1"&&P.source_plan_sha256===load("actual196History05HistoryPlanPins").sha256,{run:P.run_id,plan:P.source_plan_sha256});
 ck("no_old_binary_payload",P.accepted_dependency_payloads_embedded===false&&Object.keys(P.files).filter(x=>x.endsWith(".olean")).length===1,1);
 ck("original_report_commit_chain",commit.sha==="35d863bfc49d3adb20f42ce9355e041a13e831a3"&&commit.parents.length===1&&commit.parents[0].sha==="8ee1ac99bf94ef495c138d51a551555ff97f1a14"&&load("actual196History05OriginalPositive_report_commit").parents[0].sha===P.source_commit,commit.sha);
 for(const r of sourceRoot.tree.filter(x=>x.path!=="reports")){const got=reportRoot.tree.find(x=>x.path===r.path);ck("source_scope_"+r.path,got?.sha===r.sha&&got?.mode===r.mode&&got?.type===r.type,r.sha);}
 ck("complete_original_gate_tree",!gate.truncated&&gate.sha==="5b6d3b3270e0b155b296960421e6925ca1fcacf5",gate.tree.length);
 for(const pair of P.captured_complete_pairs){
  const target=plan.targets[pair.module],rec=master.targets[pair.module],row={module:pair.module,index:pair.index,endpoints:pair.endpoints,axioms:pair.axioms,source:null,object:null,encoded_locator:{packet:load("actual196History05OriginalHistoryFile:complete-prefix.json").pin,source_path:pair.source_path,object_path:pair.object_path,receipt_path:pair.receipt_path}};
  ck("exact_source_endpoint_authority",target.source_sha256===pair.source_sha256&&JSON.stringify(target.endpoints)===JSON.stringify(pair.endpoints)&&rec.status==="passed"&&rec.stage==="complete",target.source_blob);
  for(const kind of ["source","object"]){
   const path=pair[kind+"_path"],r=P.files[path];ck(kind+"_encoded_record",r.encoding==="zlib+base64"&&r.sha256===pair[kind+"_sha256"],{path,bytes:r.bytes});
   let raw=load("actual196History05HistoryRawBytes:"+path);if(raw===undefined){raw=Array.from(inflate(b64(r.data),r.bytes));store("actual196History05HistoryRawBytes:"+path,raw);}
   const p={blob:h1(Array.from(utf8("blob "+raw.length+"\0")).concat(raw)),sha256:sha(raw),bytes:raw.length},git=gate.tree.find(e=>e.path===path.slice(5));
   ck(kind+"_whole_raw_identity",p.sha256===r.sha256&&p.bytes===r.bytes,p);
   ck(kind+"_exact_original_git_identity",git?.sha===p.blob&&git?.size===p.bytes&&git?.mode==="100644",git?.sha);
   if(kind==="source"){store("actual196History05HistoryOriginalSource:"+pair.module,decode(raw));ck("exact_reviewed_source_body",p.blob===target.source_blob&&p.bytes===target.source_bytes,target.source_blob);}
   else ck("object_matches_original_replayed_object",p.sha256===rec.object_sha256&&rec.object_unchanged_after_replay&&rec.object_unchanged&&rec.strict_object_and_replayed_object_identical,rec.object_sha256);
   row[kind]=p;
  }
  records.push(row);
 }
 const summary={checks:checks.length,new_original_objects_raw_verified:1,new_original_sources_verified:1,source_bytes:records[0].source.bytes,object_bytes:records[0].object.bytes,endpoints:1,accepted_old_binary_decompressions:0,proof_invocations:0,mathematical_admission:0};
 store("actual196History05HistoryRootRawAudit",{schema:"p196.history05.history-root-sole-raw-original-verification.v1",status:"PASS_NEW_RAW_BYTES_METADATA_REVIEW_PENDING",source_commit:P.source_commit,report_commit:commit.sha,run:51965485055,attempt:1,complete_prefix:load("actual196History05OriginalHistoryFile:complete-prefix.json").pin,receipt_manifest:load("actual196History05OriginalHistoryFile:receipt_manifest.json").pin,summary,records,checks,qualification:"Only the one complete original triple has raw-byte verification. FirstOddNine failed and three downstream targets are blocked."});return summary;
}
