function checkStructural32PreflightRepair1Outer(I,H){
  "use strict";
  const P=I.packet,rows=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),check=(name,pass,evidence)=>rows.push({name,pass:!!pass,evidence});
  const texts=P.texts,man=JSON.parse(texts["source_manifest.json"]),q=JSON.parse(texts["review_request.json"]),dq=JSON.parse(texts["owned_decoder/review_request.json"]),plan=JSON.parse(texts["plan.json"]),dispatch=JSON.parse(texts["activation_dispatch_contract.json"]);
  const byPath=Object.fromEntries(man.files.map(r=>[r.path,r])),pin=p=>H.pinText(texts[p]),oldMan=JSON.parse(I.old_raws["source_manifest.json"]);
  check("complete manifest count and unique paths",man.file_count===man.files.length&&new Set(man.files.map(x=>x.path)).size===man.files.length,{count:man.file_count});
  check("exact three self/outer exclusions",["source_manifest.json","review_request.json","owned_decoder/review_request.json"].every(p=>byPath[p]===undefined)&&man.self_and_two_outer_requests_excluded===true,{excluded:3});
  for(const [p,raw]of Object.entries(texts)){
    const r=byPath[p],identity=H.pinText(raw);
    if(["source_manifest.json","review_request.json","owned_decoder/review_request.json"].includes(p))continue;
    check("new current text manifest binding "+p,!!r&&r.bytes===identity.bytes&&r.sha256===identity.sha256&&r.git_blob===identity.git_blob&&r.mode==="100644",{identity});
  }
  for(const a of P.aliases){const r=byPath[a.path];check("exact prior history alias "+a.path,!!r&&r.bytes===a.bytes&&r.sha256===a.sha256&&r.git_blob===a.git_blob,{git_blob:a.git_blob,bytes:a.bytes});}
  const changed=new Set(P.changed_existing);
  check("all unchanged donor paths retained exactly",oldMan.files.filter(r=>!changed.has(r.path)).every(r=>{const n=byPath[r.path];return n&&n.bytes===r.bytes&&n.sha256===r.sha256&&n.git_blob===r.git_blob&&n.mode===r.mode;}),{retained_paths:oldMan.files.filter(r=>!changed.has(r.path)).length,old_semantic_checks_replayed:0});
  check("all changed old raws retained",P.changed_existing.every(p=>{const a=byPath["history/before_preflight_repair1/"+p],r=H.pinText(I.old_raws[p]);return a&&a.bytes===r.bytes&&a.sha256===r.sha256&&a.git_blob===r.git_blob;}),{paths:P.changed_existing.length});
  const descriptors={q,dq};
  for(const [name,j]of Object.entries(descriptors)){
    for(const [k,v]of Object.entries(j)){
      if(!v||typeof v!=="object"||Array.isArray(v)||typeof v.path!=="string"||v.sha256===undefined)continue;
      if(k==="historical_derivation")continue;
      const actual=texts[v.path]!==undefined?H.pinText(texts[v.path]):byPath[v.path];
      check(name+" current descriptor "+k,actual&&v.bytes===actual.bytes&&v.sha256===actual.sha256&&v.git_blob===actual.git_blob,{path:v.path});
    }
    check(name+" required field count",j.required_review_fields_count===Object.keys(j.required_review_fields).length,{count:j.required_review_fields_count});
    check(name+" current immutable donor",j.accepted_parent.commit===I.scope.donor_commit&&j.accepted_parent.accepted_operations===I.prior_review.commit&&j.accepted_parent.accepted_checks_replayed===0,{donor:I.scope.donor_commit});
    check(name+" future actual tuple pending",j.actual_source_commit===null&&j.actual_run_id===null&&j.actual_job_id===null&&j.execution_authorized===false&&j.source_only===true,{source_only:j.source_only});
  }
  for(const b of dispatch.bindings){const expected=b.path==="source_manifest.json"?pin("source_manifest.json"):b.identity;check("current operations required pin "+b.field,q.required_review_fields[b.field]===expected.sha256,{path:b.path,sha256:expected.sha256});}
  for(const [k,v]of Object.entries(I.ops_extra))check("new operations field "+k,eq(q.required_review_fields[k],v),{expected:v});
  for(const [k,v]of Object.entries(I.decoder_extra))check("new decoder field "+k,eq(dq.required_review_fields[k],v),{expected:v});
  check("current review count consumer agreement",q.required_review_fields_count===dispatch.required_review_fields_count&&dq.required_review_fields_count===dispatch.required_decoder_review_fields_count,{operations:q.required_review_fields_count,decoder:dq.required_review_fields_count});
  check("current decoder contract request pin",dq.required_review_fields.contract_sha256===pin("owned_decoder/binding_contract.json").sha256&&dq.required_review_fields.contract_bytes===pin("owned_decoder/binding_contract.json").bytes,{contract:pin("owned_decoder/binding_contract.json")});
  check("current decoder intake request pin",dq.required_review_fields.original_intake_contract_sha256===pin("original_intake_contract.json").sha256,{intake:pin("original_intake_contract.json")});
  check("current decoder plan and manifest pins",dq.required_review_fields.plan_sha256===pin("plan.json").sha256&&dq.required_review_fields.source_manifest_sha256===pin("source_manifest.json").sha256,{plan:pin("plan.json"),manifest:pin("source_manifest.json")});
  check("current decoder branch workflow and donor",dq.required_review_fields.branch===I.scope.new_branch&&dq.required_review_fields.workflow_path===I.scope.new_workflow&&dq.required_review_fields.accepted_donor_operations_commit===I.scope.donor_commit,{branch:I.scope.new_branch});
  check("exact current counts unchanged",eq(man.counts,oldMan.counts)&&man.accepted_dependencies===14&&man.target_closure===15,{counts:man.counts});
  check("source and source API unchanged",eq(man.source,oldMan.source)&&eq(man.source_API,oldMan.source_API)&&eq(man.Root_source_API,oldMan.Root_source_API),{source:man.source});
  check("prior accepted checks and coverage gap retained",man.prior_accepted_operations.accepted_checks===1787&&man.prior_accepted_operations.accepted_checks_replayed===0&&man.prior_accepted_operations.limitation.includes("parent_inventory.commit"),{checks:1787});
  check("author checks distinguish current and retained",q.author_current_data_checks===220&&q.historical_author_data_checks===JSON.parse(I.old_raws["review_request.json"]).author_current_data_checks,{current:q.author_current_data_checks,historical:q.historical_author_data_checks});
  check("current request source status is inert",q.required_review_fields.full_kernel_acceptance===false&&dq.required_review_fields.full_kernel_acceptance===false&&plan.full_kernel_acceptance===false&&man.target_compiled===false,{execution_authorized:false});
  check("publication row count and uniqueness",P.current_rows.length===man.files.length+3&&new Set(P.current_rows.map(x=>x.path)).size===P.current_rows.length,{paths:P.current_rows.length});
  return{schema:"p196.structural32.preflight_repair1.final_outer_binding_comparisons.v1",status:rows.every(r=>r.pass)?"PASS":"FAIL",pass:rows.filter(r=>r.pass).length,fail:rows.filter(r=>!r.pass).length,checks:rows,adopted_core_checks:206,core_checks_replayed:0,retained_accepted_checks:1787,retained_accepted_checks_replayed:0,subject_calls:0,old_validator_calls:0,original_calls:0,decoder_calls:0,compiler_calls:0,ref_calls:0};
}
