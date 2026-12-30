return function(sourceRaw){
 const S=JSON.parse(sourceRaw),hashRecord=S.records.find(r=>r.role==="hash.js");
 if(!hashRecord)throw Error("HASH_ROLE");
 const H=new Function(hashRecord.complete_utf8)(),same=(a,b)=>a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob===b.git_blob,R={};
 if(S.records.length!==22)throw Error("RECORD_DOMAIN");
 for(const r of S.records){if(R[r.role]||!same(H.pin(r.complete_utf8),r.identity))throw Error("WHOLE_RECORD:"+r.role);R[r.role]=r;}
 const inputs={};for(const role of S.reproduction.input_roles){if(!R[role])throw Error("MISSING_ROLE:"+role);inputs[role]=R[role];}
 const result=new Function(R["check-source.js"].complete_utf8)()(H,inputs),raw=JSON.stringify(result,null,2)+"\n";
 if(raw!==R["source-checks.json"].complete_utf8)throw Error("EXACT_REPLAY");
 return {schema:"p196-fixed-python-evidence-transfer-package-replay-v1",whole_records:S.records.length,
  source_checks:result.checks,qualified_renderer_models:result.qualified_renderer_models,
  exact_result:H.pin(raw),python_cases_executed:null,archive_requests:0,blob_publications:0,activation:null};
};