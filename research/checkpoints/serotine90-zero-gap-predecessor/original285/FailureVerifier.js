function verifyOriginal285Failure(I) {
  "use strict";
  const U=Function(I.byte_utility+";return P196RawDataBytes;")();
  const id=s=>U.rawIdentity(U.utf8Encode(s));
  const checks=[], ck=(name,pass)=>{checks.push({name,pass:!!pass});if(!pass)throw Error(name);};
  const same=(a,b)=>U.equalLosslessValues(a,b);
  const run=JSON.parse(I.run_raw),jobs=JSON.parse(I.jobs_raw),provider=JSON.parse(I.provider_raw);
  const M=JSON.parse(I.manifest_raw),R=JSON.parse(I.report_raw);
  const A=U.parseLosslessJSON(I.intake_raw).value;
  const failed="P196.Actual196NongrowthAdjacency.ZeroGapActualSource35NextGrowingOutput";
  ck("actual original285 identity and terminal failure",run.id===51995312297&&run.run_attempt===1&&run.head_sha==="b36eb89c0e307a72a113fda418a4e5722a0d23ed"&&run.head_commit.tree_id==="d41d4990286ef0cf898d26245ccda6cfa5585f5f"&&run.status==="completed"&&run.conclusion==="failure");
  ck("one original job",jobs.jobs.length===1&&jobs.jobs[0].id===160762692899&&jobs.jobs[0].conclusion==="failure");
  const steps=new Map(jobs.jobs[0].steps.map(s=>[s.number,s]));
  for(const n of [1,2,3,4,5,6,7,8,12,13])ck("stage "+n+" success",steps.get(n)?.conclusion==="success");
  ck("canonical stage failed and downstream acceptance stages skipped",steps.get(9)?.conclusion==="failure"&&steps.get(10)?.conclusion==="skipped"&&steps.get(11)?.conclusion==="skipped");
  for(const [k,sha] of [["whole_log","3b3fec597c2751d380a609ff4fb813946541e76d"],["manifest_raw","19519b9885e0becb9b6327438d702ed4d3c6865d"],["report_raw","e0f4c7b44be2f2d25fcbdc1d4a33be8117fa5fe2"],["intake_raw","6ad94503ca2a8a4c0fd22c7217415bb571b00d50"]])ck(k+" exact Git bytes",id(I[k]).computed_git_blob===sha);
  const records=[];
  for(const [line,s] of I.whole_log.split("\n").entries()){const m=s.match(/^\d{4}-\d\d-\d\dT\S+ (\{.*\})\r?$/);if(m){try{records.push({line,value:JSON.parse(m[1])});}catch{}}}
  const chunks=records.map(x=>x.value).filter(x=>x.schema==="p196-corridor22-raw-current-chunk-v1");
  ck("exact26 transported raw chunks",chunks.length===26);
  for(const [role,key,n] of [["canonical_report","report_raw",18],["current_intake","intake_raw",8]]){
    const rows=chunks.filter(x=>x.role===role).sort((a,b)=>a.part_index-b.part_index);
    ck(role+" complete part count",rows.length===n&&rows.every(x=>x.part_count===n));
    const whole=id(I[key]),out=new Uint8Array(whole.bytes);let offset=0;
    for(const [j,x] of rows.entries()){
      const b=U.decodeCanonicalBase64(x.data);
      ck(role+" chunk"+j+" transport and raw identity",x.part_index===j&&x.offset===offset&&x.encoding==="base64"&&x.raw_json_reserialized===false&&x.acceptance_claimed===false&&same(U.asciiIdentity(x.data),x.transport)&&same(U.rawIdentity(b),x.raw_part)&&same(x.whole,whole));
      out.set(b,offset);offset+=b.length;
    }
    ck(role+" exact assembled file",offset===whole.bytes&&U.utf8Decode(out)===I[key]);
  }
  const collectors=records.map(x=>x.value).filter(x=>x.binding&&x.copied_files!==undefined);
  ck("single original collector summary",collectors.length===1);
  const C=collectors[0];
  ck("saved collector exact",same(C,JSON.parse(I.collector_raw)));
  ck("collector retains complete original279 without custody errors",C.acceptance_claimed===false&&C.copied_files===401&&C.original279_acquisitions===1&&C.current_parent_acquisition_count_known===true&&C.current_parent_acquisitions===1&&C.original279_complete_zip_retained===true&&C.custody_errors.length===0&&Object.keys(C.unverified_diagnostic_files).length===0);
  ck("binding exact identity",C.binding.bytes===121541&&C.binding.computed_git_blob==="b9c6aefe0cde16a1c71a410c5533ba40c47863d9"&&C.binding.sha256==="c3b04bb6811abc66c7f1479a291ff7724201885064c8a14f0dbdab0c8e52e299");
  ck("failed original source and base",R.source_commit===run.head_sha&&R.base==="19efdc558725ef265f5e2a63e03f96a36b866a4c"&&M.base_commit===R.base&&A.base_commit===R.base&&A.source_commit===run.head_sha);
  ck("no successful kernel phase or full audit",R.status==="failed"&&same(R.errors,["lake build failed"])&&same(Object.keys(R.phases).sort(),["build","rules"])&&R.phases.rules.status==="passed"&&R.phases.build.status==="failed"&&R.phases.build.returncode===1);
  ck("exact namespace diagnostic and elaboration sorryAx are rejected",R.phases.build.diagnostic_tail.includes("P196/Actual196NongrowthAdjacency/ZeroGapActualSource35NextGrowingOutput.lean:247:4: unknown identifier 'NormalizationBridge.outer_large_overflow'")&&R.phases.build.diagnostic_tail.includes("sorryAx")&&R.phases.build.diagnostic_tail.includes("Some required builds logged failures:\n- "+failed+"\nerror: build failed"));
  ck("fixed22 full24 382 scope",M.targets.length===22&&M.endpoints.length===24&&Object.values(M.audit_explicit_argument_counts).reduce((a,b)=>a+b,0)===382&&same(M.targets.map(x=>x.module),A.target_modules)&&same([...M.targets.map(x=>x.module)].sort(),[...R.requested_build_modules].sort()));
  ck("frozen full public inputs preserved in intake",M.endpoints.every(e=>A.explicit_argument_counts[e]===M.audit_explicit_argument_counts[e]&&A.full_public_types[e]===M.audit_public_types[e]&&A.full_result_types[e]===M.audit_result_types[e]));
  ck("accepted105 restored without recompilation or replay",A.status==="EXACT_ACCEPTED_FIFTEEN_MODULES_105_PRODUCTS_READY"&&A.retained_modules===15&&A.retained_products===105&&A.installed_files_including_ledger===106&&Object.keys(A.installed_dependency_fingerprints).length===105&&A.accepted_input_compilations===0&&A.accepted_input_replays===0&&A.ledger_entries_synthesized===0&&A.fresh_products_absent.length===154);
  ck("genuine original279 ledger",A.genuine_original279_ledger.bytes===11937&&A.genuine_original279_ledger.computed_git_blob==="d1401645fbccca16fdcdcf471bc17ab906fa9c43"&&A.genuine_original279_ledger.sha256==="e8580bc815c70f07d9a616686e68c52aa3fdf2b217c8c8b695bab443ff08ee77");
  ck("single old279 archive consumed",A.acquisition.original279_acquisitions===1&&A.acquisition.old_original_provider_acquisitions===0&&A.acquisition.historical_semantic_controller_calls===0&&A.acquisition.separate_capsule_acquisitions===0&&A.acquisition.archive.bytes===2357792789&&A.acquisition.archive.sha256==="1ddb4e7c31b9b2bf93f059c052b8a9ecf2d904658b52f6793182e7d1b99a9e04");
  ck("all source bodies present",I.sources.length===22);
  for(const t of M.targets){const s=I.sources.find(x=>x.module===t.module),z=id(s.body);ck(t.module+" exact source",z.computed_git_blob===t.git_blob&&z.bytes===t.bytes&&z.sha256===R.source_modules_sha256[t.module]);}
  const old=I.sources.find(x=>x.module===failed).body;
  ck("repair is only one namespace qualifier",old.split("NormalizationBridge.outer_large_overflow").length===2&&old.replace("NormalizationBridge.outer_large_overflow","OverflowNormalizationNine.outer_large_overflow")===I.repaired_source&&id(I.repaired_source).computed_git_blob==="d109976d9f33b38c40453a4758911400c616c729");
  ck("full13 audit literal",id(I.unchanged_audit).computed_git_blob==="3ae30c13466874cec9561ea5b670835c3e824ac6");
  ck("accepted Foundation exact helper namespace",id(I.foundation).computed_git_blob==="8a865176625283648a8a20dd2411ed77670eb0a2"&&I.foundation.includes("namespace OverflowNormalizationNine")&&I.foundation.includes("theorem outer_large_overflow (q : Nat → Nat) (L : Nat)")&&I.repaired_source.includes("OverflowNormalizationNine.outer_large_overflow (columnSum r W) W hrAdm (by omega)"));
  const missingProducts=C.missing.filter(x=>x.startsWith("lean/.lake/build/"));
  ck("only six products of failed module missing",C.missing.length===12&&missingProducts.length===6&&missingProducts.every(x=>x.includes("ZeroGapActualSource35NextGrowingOutput."))&&!missingProducts.some(x=>x.endsWith(".ilean")));
  ck("no recorded successful acceptance or audit file",C.missing.includes(M.runtime+"-acceptance.json")&&C.missing.includes(M.runtime+"-full-imported-audits.json")&&C.missing.includes(M.runtime+"-after.json"));
  const P=provider.artifacts;
  ck("original285 output artifact pinned",P.length===1&&P[0].id===17930293016&&P[0].size_in_bytes===2432071468&&P[0].digest==="sha256:d3e8b62cb02ce8c6cecf1626da5f1c1b2dedef1a9aada7427dfe825f2bd3e352"&&P[0].workflow_run.id===run.id&&P[0].workflow_run.head_sha===run.head_sha);
  return {schema:"P196.Root179.Original285FailureAudit.v1",status:"ORIGINAL_FAILURE_CONFIRMED_NO_NEW_ACCEPTANCE",checks_passed:checks.length,checks,run:run.id,job:jobs.jobs[0].id,source:run.head_sha,base:R.base,new_accepted_endpoints:0,scoped_accepted_endpoints:247,first_replays_completed:0,full_imported_audits_completed:0,repair_source:"d109976d9f33b38c40453a4758911400c616c729",cache_candidates:{modules:21,products:147,authority:"COMPILE_CACHE_ONLY_PENDING_RAW_ARTIFACT_ADMISSION",failed_module_products:"ALL_EXCLUDED"},custody:{original285_log:"SPENT1",original285_artifact:"UNACQUIRED",original279_artifact:"SPENT_AT_285"},qualifications:["The output artifact and its binding/product bytes have not been acquired by this audit; cache candidates require exact future authentication.","The final old105 fingerprint comparison was skipped; this audit makes no after-build unchanged-stat claim.","The repaired source remains uncompiled. No original196 entry, First228 witness, physical return or all-time nonpalindrome proof is established."]};
}
