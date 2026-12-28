function reviewTask32Binding(S,B,I,H){
 const rows=[],sort=v=>Array.isArray(v)?v.map(sort):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,sort(v[k])])):v;
 const eq=(a,b)=>JSON.stringify(sort(a))===JSON.stringify(sort(b)),add=(id,ok)=>rows.push({id,pass:!!ok}),pin=r=>({bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob});
 const memo=new Map(),hash=t=>{if(!memo.has(t))memo.set(t,H(t));return memo.get(t);};
 const J=k=>JSON.parse(B[k]),A=J("binding/ACTUAL_SOURCE_BINDING.json"),AC=J("binding/ACTUAL_GIT_COMMIT.json"),R=J("PUBLICATION_READBACK.json"),AR=J("author_checks/AUTHOR_REPORT.json"),AI=J("author_checks/INPUT_REFERENCES.json");
 const K=JSON.parse(S["REVIEW_CONTRACT.json"]),P=JSON.parse(S["RECEIVE_PLAN.json"]),C=JSON.parse(S[P.cases[0].path]);
 for(const[k,r]of Object.entries(I.bound_references))add("whole-bound-reference/"+k,typeof B[k]==="string"&&eq(hash(B[k]),pin(r)));
 for(const[tag,commit,parent,count]of [["binding",I.binding,I.core,4],["author",I.author_commit,I.binding,8],["final",I.author_final,I.author_commit,1]]){
  const m=I.metadata[tag],d=I.metadata[tag+"_diff"];
  add("actual-lineage/"+tag,m.sha===commit&&m.parents.length===1&&m.parents[0].sha===parent&&d.sha===commit&&d.commit.tree.sha===m.tree.sha);
  add("additive-only/"+tag,d.files.length===count&&d.files.every(f=>f.status==="added"&&f.filename.startsWith(I.prefix+"/")));
  for(const f of d.files){const k=f.filename.slice(I.prefix.length+1);add("actual-publication/"+tag+"/"+k,!!B[k]&&hash(B[k]).git_blob===f.sha);}
 }
 add("receipt-only-final",I.metadata.final_diff.files[0].filename===I.prefix+"/PUBLICATION_READBACK.json");
 add("actual-final-tree",I.metadata.final.tree.sha===I.final_tree);
 let tree=I.final_tree;
 for(const[i,name]of I.prefix.split("/").entries()){const m=I.final_path_trees[i],r=m.tree.find(x=>x.path===name);add("final-subtree-path/"+name,m.sha===tree&&!m.truncated&&r?.mode==="040000"&&r?.type==="tree");tree=r?.sha;}
 const T=I.final_subtree_metadata;
 add("exact-final-subtree",tree===I.final_subtree&&T.sha===tree&&!T.truncated);
 const leaves=T.tree.filter(x=>x.type==="blob"),expected={...Object.fromEntries(Object.keys(A.source_files).map(k=>[k,S[k]])),...B};
 add("thirty-current-files",leaves.length===30&&Object.keys(expected).length===30);
 for(const r of leaves)add("current-final-leaf/"+r.path,r.mode==="100644"&&typeof expected[r.path]==="string"&&hash(expected[r.path]).git_blob===r.sha&&hash(expected[r.path]).bytes===r.size);
 add("binding-schema-status",A.schema==="p196-task32-receiver-actual-source-binding-v1"&&A.status==="ACTUAL_SOURCE_BOUND_CURRENT_CONTROLS_PENDING");
 add("binding-source",A.source_commit===I.core&&A.source_tree===I.tree&&A.source_parent===I.parent);
 add("binding-actual-commit",AC.sha===I.core&&AC.tree.sha===I.tree&&AC.parents.length===1&&AC.parents[0].sha===I.parent);
 add("binding-prefix-count",A.prefix===I.prefix&&A.source_file_count===17&&Object.keys(A.source_files).length===17);
 for(const[k,r]of Object.entries(A.source_files)){
  add("bound-core-origin/"+k,r.commit===I.core&&r.path===I.prefix+"/"+k&&eq(pin(r),hash(S[k])));
  const d=A.actual_git_delta.find(x=>x.path===r.path);
  add("bound-core-git-leaf/"+k,d?.change==="ADD"&&d.before===null&&d.after.mode==="100644"&&d.after.type==="blob"&&d.after.sha===r.git_blob&&d.after.size===r.bytes);
 }
 add("binding-core-additions",A.actual_git_delta.length===17);
 const names={receiver:"receive_originals.py",validator:"validate_originals.py",workflow:"workflow_candidate.yml.txt",prepared_plan:"RECEIVE_PLAN.json"};
 for(const[k,n]of Object.entries(names)){
  const p=hash(S[n]);add("current-exact-pin/"+k,eq(A[k+"_pin"],p)&&eq(K[k+"_pin"],p)&&eq(AR.current_pins[k],p)&&eq(R.current_pins[k],p));
 }
 add("immutable-null-contract-resolved-additively",K.reviewed_source_commit===null&&A.source_commit===I.core&&A.review_contract_file==="REVIEW_CONTRACT.json");
 add("required-current-report-schema",K.report_schema===A.report_schema&&A.report_schema==="p196-one-bundle-task32-receiver-control-review-v1"&&R.required_current_control_schema===A.report_schema);
 add("current-source-author-excluded",K.author===I.source_author&&A.source_author===I.source_author&&AR.source_author===I.source_author&&I.reviewer!==I.source_author);
 const scope={selected_modules:[C.providers[0].module],selected_module_count:1,full_endpoint_count:1,selected_member_count:10,original_stage_receipts:3,historical_provider_count:123,prospective_provider_count:124};
 add("exact-current-scope",eq(A.scope,scope)&&eq(AR.current_scope,scope)&&eq(R.current_scope,scope));
 add("unarmed-current-controls",A.controls_pending===true&&A.activated===false&&A.retention_performed===false&&AR.ready_to_activate===false&&R.ready_to_activate===false&&R.retention_performed===false);
 add("archive-unrequested",A.archive_latch.state==="UNREQUESTED0"&&A.archive_latch.requests===0&&A.archive_latch.maximum_requests===1&&R.original_archive_latch==="UNREQUESTED0");
 add("spent-original-channels",A.original_terminal_latch==="CLOSED_SPENT1"&&A.saved_parser_latch==="CLOSED_SPENT1"&&R.original_log_latch==="CLOSED_SPENT1"&&R.original_parser_latch==="CLOSED_SPENT1");
 add("binding-no-external-actions",["archive_requests","original_parser_invocations","native_processes","accepted_proof_replays","opaque_body_reads","ref_mutations"].every(k=>A[k]===0));
 add("author-no-external-actions",Object.values(AR.operations).every(n=>n===0)&&Object.values(R.operations).every(n=>n===0));
 add("whole-author-references-metadata",AI.reference_count===37&&AI.references.length===37&&AI.complete_reference_bytes===1284715&&AI.references.reduce((n,r)=>n+r.bytes,0)===1284715);
 add("author-input-authority",AI.source_commit===I.core&&AI.binding_commit===I.binding&&AI.source_author===I.source_author);
 add("author-evidence-only",AR.source_checks_passed===392&&AR.binding_checks_passed===51&&AR.checks_failed===0&&AR.core_prepublication_count_included_in_source_checks===true);
 add("receipt-source-binding-author-chain",R.source.commit===I.core&&R.source.tree===I.tree&&R.source.parent===I.parent&&R.binding.commit===I.binding&&R.binding.parent===I.core&&R.author.commit===I.author_commit&&R.author.parent===I.binding);
 add("receipt-binding-origin",R.binding.path===I.prefix+"/binding/ACTUAL_SOURCE_BINDING.json"&&eq(pin(R.binding),hash(B["binding/ACTUAL_SOURCE_BINDING.json"])));
 add("receipt-full-readback-inventory",R.whole_readback_count===29&&R.whole_readbacks.length===29&&new Set(R.whole_readbacks.map(r=>r.path)).size===29);
 for(const r of R.whole_readbacks){
  const k=r.path.slice(I.prefix.length+1),ref=I.bound_references[k]||A.source_files[k];
  add("author-receipt-whole-pin/"+k,!!ref&&r.commit===ref.commit&&r.path===ref.path&&r.whole_body_read===true&&eq(pin(r),hash(expected[k])));
 }
 add("returned-author-evidence-attributed",R.returned_runner.source_checks_passed===392&&R.returned_runner.binding_checks_passed===51&&R.returned_runner.reference_checks_passed===37&&R.returned_runner.reproduction_checks_passed===5&&R.returned_runner.total_checks_passed===485&&R.returned_runner.checks_failed===0);
 add("original-authority-unchanged",eq(R.original_authority,C.original));
 add("limits-unchanged",eq(R.limits,C.limits));
 add("source-remains-unmodified",I.metadata.binding_diff.files.every(f=>!Object.keys(A.source_files).some(k=>f.filename===I.prefix+"/"+k))&&I.metadata.author_diff.files.every(f=>!Object.keys(A.source_files).some(k=>f.filename===I.prefix+"/"+k)));
 return{schema:"p196-r134-task32-receiver-binding-checks-v1",status:rows.every(x=>x.pass)?"PASS":"FAIL",source_commit:I.core,binding_commit:I.binding,author_final:I.author_final,checks_passed:rows.filter(x=>x.pass).length,checks_failed:rows.filter(x=>!x.pass).length,rows,whole_bound_files:13,whole_final_files:30,author_checks_attributed:485,author_checker_executed:false,external_actions:0};
}
