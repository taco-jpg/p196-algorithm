function checkNative8ThreeBinding(F,I,H){
 const checks=[],add=(name,pass)=>checks.push({name,pass:!!pass}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const D=JSON.parse(F["binding/BINDING_DELTA.json"]),contract=JSON.parse(F["REVIEW_CONTRACT.json"]),ready=JSON.parse(F["READINESS.json"]),plan=JSON.parse(F["RECEIVE_PLAN.json"]);
 const expected=[["REVIEW_CONTRACT.json","reviewed_source_commit"],["READINESS.json","source_commit"]];
 add("actual core identity",/^[0-9a-f]{40}$/.test(I.core_commit.sha)&&I.core_commit.sha===D.source_commit);
 add("two documentary frames only",eq(D.modifications.map(d=>[d.path,d.field]),expected));
 const coreFiles={...F};
 for(const d of D.modifications){
  add("whole bound body "+d.path,F[d.path]===d.after&&eq(H(d.after),d.after_pin));
  add("whole original body "+d.path,eq(H(d.before),d.before_pin));
  const before=JSON.parse(d.before),after=JSON.parse(d.after);
  add("only declared field "+d.path,eq({...after,[d.field]:before[d.field]},before)&&before[d.field]===null&&after[d.field]===I.core_commit.sha);
  coreFiles[d.path]=d.before;
 }
 add("current contract source",contract.reviewed_source_commit===I.core_commit.sha);
 add("current readiness source",ready.source_commit===I.core_commit.sha);
 add("current nonauthor controls pending",ready.root_review===null&&ready.independent_review===null&&ready.activation_base===null);
 add("unarmed plan remains literal",plan.status==="PREPARED_NOT_AUTHORIZED_TO_RUN"&&["activation_base","reviewed_source_commit","root_review","independent_review","prepared_plan_sha256"].every(k=>plan[k]===null));
 add("literal receiver validator workflow and plan",Object.entries(I.runtime_pins).every(([p,pin])=>eq(H(F[p]),pin)));
 add("all original core files reconstruct exactly",I.core_manifest.files.every(r=>typeof coreFiles[r.path]==="string"&&eq(H(coreFiles[r.path]),{bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob})));
 add("no executable or activation delta",D.changed_runtime_files.length===0&&D.activation_fields_still_null===true);
 add("current prepared-plan contract pin",eq(contract.prepared_plan_pin,H(F["RECEIVE_PLAN.json"])));
 add("current program contract pins",eq(contract.receiver_pin,H(F["receive_originals.py"]))&&eq(contract.validator_pin,H(F["validate_originals.py"]))&&eq(contract.workflow_pin,H(F["workflow_candidate.yml.txt"])));
 add("author boundary preserved",contract.author==="R134 /root/verification_access"&&contract.two_distinct_non_author_reviewers_required===true);
 add("zero original native and ref actions",I.original_requests===0&&I.native_processes===0&&I.ref_mutations===0);
 return{schema:"p196-native8-three-receiver-binding-checks-v1",status:checks.every(c=>c.pass)?"PASS":"FAIL",checks_passed:checks.filter(c=>c.pass).length,checks_failed:checks.filter(c=>!c.pass).length,checks,qualification:"Documentary binding checks only; the current author259 static checks and26 metadata models remain separate."};
}

