function checkIncomingReceiver3(I,X,H){
 const checks=[],ok=(id,v)=>checks.push({id,status:v?"PASS":"FAIL"});
 const norm=x=>Array.isArray(x)?x.map(norm):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,norm(x[k])])):x;
 const eq=(a,b)=>JSON.stringify(norm(a))===JSON.stringify(norm(b));
 const pick=r=>({bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob});
 for(const[k,r]of Object.entries(X)){
  ok("direct-full-read:"+k,eq(H(r.text),pick(r))&&r.binding.entry.sha===r.git_blob&&r.binding.entry.size===r.bytes&&r.metadata.sha===r.commit);
  ok("direct-actual-path:"+k,r.binding.chain[0].tree===r.metadata.tree.sha&&r.binding.chain.every((p,n)=>p.path===r.path.split("/")[n]&&(n===0||p.tree===r.binding.chain[n-1].sha)));
 }
 for(const k of["receiver","validator","workflow","plan"])ok("recovered-whole:"+k,I[k]===X[k].text);
 ok("actual-core",I.actual.sha==="53ca98d7a083e010a0eb8bd8e64296d554fb6aba"&&eq(I.actual.parents.map(p=>p.sha),["1aef39fd2276b59ad8510dcfcbddcb3e9fb1de73"])&&eq(I.actual,X.receiver.metadata));
 const C=JSON.parse(X.case.text),P=JSON.parse(X.plan.text),K=JSON.parse(X.contract.text);
 ok("actual-case",eq(C,I.case)&&X.case.git_blob==="d030cea174841d849c69fe2366d9240a0b47266c");
 ok("actual-current-contract",eq(K,I.binding.contract)&&K.reviewed_source_commit===I.actual.sha&&X.contract.commit===I.binding.actual.sha);
 ok("actual-author-final",X.receipt.commit===I.binding.final.sha&&eq(X.receipt.metadata.parents.map(p=>p.sha),[X.contract.commit]));
 for(const[k,key]of[["receiver","receiver_pin"],["validator","validator_pin"],["workflow","workflow_pin"],["plan","prepared_plan_pin"]])ok("current-contract-pin:"+k,eq(H(X[k].text),K[key]));
 ok("inactive-plan",P.status==="PREPARED_NOT_AUTHORIZED_TO_RUN"&&["activation_base","reviewed_source_commit","root_review","independent_review","prepared_plan_sha256"].every(k=>P[k]===null));
 ok("current-root-input-parent",P.prepared_input_parent==="1aef39fd2276b59ad8510dcfcbddcb3e9fb1de73");
 ok("exact-input-count",Object.keys(P.input_pins).length===11&&Object.keys(I.files).length===11);
 for(const[p,s]of Object.entries(I.files))ok("whole-input:"+p,eq(H(s),P.input_pins[p]));
 ok("three-programs-literal",H(I.receiver).git_blob==="e6d7f7d90bdd68b429b19c63c2d115bc185f4b5f"&&I.validator===I.old_validator&&H(I.workflow).git_blob==="0e13dfa8eae486191c862f9dcd30085ce2e37c19");
 for(const[file,before,after]of[["receive_originals.py",I.old_receiver,I.receiver],["workflow_candidate.yml.txt",I.old_workflow,I.workflow]]){
  let f=before,b=after,counts=true;for(const frame of I.frames.filter(x=>x.file===file)){counts&&=f.split(frame.before).length-1===frame.count;f=f.split(frame.before).join(frame.after);}
  for(const frame of I.frames.filter(x=>x.file===file).reverse()){counts&&=b.split(frame.after).length-1===frame.count;b=b.split(frame.after).join(frame.before);}
  ok("whole-forward-inverse:"+file,counts&&f===after&&b===before);
 }
 ok("exact31-frames-26-blocks",I.frames.length===31&&I.blocks.length===26&&I.blocks.filter(x=>x.status==="CHANGED").length===5&&I.blocks.filter(x=>x.status==="UNCHANGED").length===21&&I.blocks.every(x=>I.old_receiver.includes(x.before)&&I.receiver.includes(x.after)&&(x.status!=="UNCHANGED"||x.before===x.after)));
 const stage=X.producer.text;
 ok("producer-write-before-marker",stage.indexOf('record("stages/"+name+".json",receipt)')>=0&&stage.indexOf('record("stages/"+name+".json",receipt)')<stage.indexOf('{"name":name,**receipt}'));
 ok("producer-excerpt-pin",H(stage).git_blob==="c42ff67d89c91817eccde743721f1a97c8fcdb7d");
 const restored=JSON.parse(JSON.stringify(C));
 restored.providers.forEach(p=>p.saved_stage_records=p.saved_stage_records.map((s,n)=>({name:p.accepted_record.stage_receipts[n].name,...s})));
 ok("exact-nine-field-inverse",eq(H(JSON.stringify(restored,null,2)+"\n"),{bytes:357267,sha256:"961783492d03fa7bdaef51341f016aae089e9132403a8bb590def92f208249eb",git_blob:"e63cf2fc1922d853b39eabea41d4a02b32e9f033"}));
 const sizes=[6433,6374,6386,6287,6225,6233,6510,6449,6457];let n=0;
 const sourceMap=Object.fromEntries(C.original_scope.targets.map(t=>[t.module,t.source_sha256]));
 const objects={...C.expected_old_objects};
 for(const[i,p]of C.providers.entries()){
  ok("accepted-module:"+i,p.accepted_record.status==="STANDALONE_ACCEPTED_MODULE"&&p.accepted_record.source_sha256===p.source.sha256&&eq(p.accepted_record.object,p.object)&&p.accepted_record.trace===null&&p.accepted_record.canonical_replay_key===null&&eq(p.accepted_record.endpoints,p.endpoints)&&p.accepted_record.explicit_imported_types===p.endpoints.length);
  const deps=Object.fromEntries(p.imports.map(m=>[m,objects[m]]));
  ok("topological-dependencies:"+i,p.imports.every(m=>objects[m])&&eq(Object.fromEntries(Object.entries(p.direct_dependency_pins).map(([m,v])=>[m,v.object])),deps));
  for(const[j,s]of p.saved_stage_records.entries()){
   const role=["compile","replay","audit"][j],pin=H(JSON.stringify(norm(s),null,2)+"\n"),accepted=p.accepted_record.stage_receipts[j];
   ok("stored-receipt-pin:"+i+":"+role,!Object.hasOwn(s,"name")&&pin.bytes===sizes[n++]&&pin.sha256===accepted.sha256&&accepted.status==="PASS"&&accepted.name===String(i+1).padStart(2,"0")+"-"+role);
   ok("old-marker-hash-rejected:"+i+":"+role,H(JSON.stringify(norm({name:accepted.name,...s}),null,2)+"\n").sha256!==accepted.sha256);
   ok("strict-stage-binding:"+i+":"+role,s.kind===role&&s.module===p.module&&s.status==="PASS"&&s.returncode===0&&!s.timed_out&&!s.interrupted&&!s.warning_seen&&s.failure===null&&eq(s.source_hashes_before,sourceMap)&&eq(s.source_hashes_after,sourceMap)&&eq(s.object_hashes_after[p.module],p.object)&&eq(s.direct_dependency_bindings,deps)&&s.dependency_context_sha256===C.dependency_context_sha256&&s.address_space_limit_bytes===8589934592&&s.aggregate_wall_seconds<=1200);
  }objects[p.module]=p.object;
 }
 ok("fixed-counts",n===9&&C.providers.length===3&&C.providers.reduce((s,p)=>s+p.endpoints.length,0)===4&&C.selected_member_count===24&&Object.keys(C.expected_old_objects).length===114&&C.original_scope.targets.length===8);
 ok("exact-original",C.original.run_id===52170111601&&C.original.job_id===161323008323&&C.original.artifact_id===17999184046&&C.original.run_attempt===1&&C.original.head==="c1171a2fb06d9f0f8daaef49935abb94e5849a06");
 ok("exact-bundle-pins",C.original.zip_bytes===13318917&&C.original.zip_sha256==="b70f860f4accff29bda48d6963319dc15dbf4c928e887ecdc93f904430921c57"&&C.original.tar_bytes===13409119&&C.original.tar_sha256==="4ff96e0315ab525ee04259445d37ba7b79f91b1cfae9d9af89de3846b6fa603d");
 ok("owned-unspent-archive",C.archive_latch.owner==="Root95"&&C.archive_latch.state==="UNREQUESTED0"&&C.archive_latch.requests===0&&C.archive_latch.maximum_requests===1&&C.original_terminal_latch==="CLOSED_SPENT1"&&C.saved_parser_latch==="CLOSED_SPENT1");
 ok("measured-object-and-archive-caps",C.limits.max_object_bytes===6170680&&Math.max(...C.providers.map(p=>p.object.bytes))===6170680&&C.limits.max_selected_total_bytes===31732907&&C.limits.max_zip_bytes===C.original.zip_bytes&&C.limits.max_tar_gzip_bytes===C.original.tar_bytes);
 const r=I.receiver,receive=r.slice(r.indexOf("def receive("),r.indexOf("def tree_lookup("));
 ok("one-shot-persisted-before-request",receive.indexOf('"status": "UNKNOWN_NO_RETRY"')<receive.indexOf('with api("actions/artifacts/"')&&receive.indexOf("record_state()")<receive.indexOf('with api("actions/artifacts/"')&&receive.split('with api("actions/artifacts/"').length===2);
 ok("no-native-ref-or-log-api",r.includes('(method == "POST" and suffix in ("git/blobs", "git/trees", "git/commits"))')&&r.includes('ORIGINAL_IDS = ((52170111601, 17999184046),)')&&r.includes('"native_processes": 0')&&r.includes('"ref_mutations": 0'));
 ok("literal-validator-full-receipt-equality",I.validator.includes("stage == saved[0]"));
 ok("group-v2-and-real-origins",r.includes('"schema": "p196-verified-original-modules-receiving-v2"')&&r.includes('"commit": core["sha"]')&&r.includes('"canonical_keys": {module: None for module in verified}'));
 ok("two-current-nonauthor-controls",K.author==="R134 /root/verification_access"&&K.two_distinct_non_author_reviewers_required&&r.includes('report["reviewer"] != "R134 /root/verification_access"')&&r.includes('require(len(reviewers) == 2'));
 ok("fixed-next-native-exclusion",P.forbidden_active_workflows.includes(".github/workflows/research-serotine95-next-history.yml"));
 ok("literal-workflow-resources",I.workflow.includes("timeout-minutes: 12")&&I.workflow.includes("ulimit -v 1048576")&&I.workflow.includes("ulimit -s 65536")&&I.workflow.includes("ulimit -t 180")&&I.workflow.includes("timeout --signal=TERM --kill-after=10s 600")&&I.workflow.includes("if: always()"));
 const bad=checks.filter(c=>c.status==="FAIL");
 return{schema:"p196-incoming-receiver3-current-recovered-checks-v1",status:bad.length?"FAIL":"PASS",checks_passed:checks.length-bad.length,checks_failed:bad.length,checks,original_requests:0,native_processes:0,python_processes:0,ref_mutations:0};
}