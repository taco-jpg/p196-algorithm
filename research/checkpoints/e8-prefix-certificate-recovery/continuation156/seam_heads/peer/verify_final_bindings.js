function verifySeamHeadsClosure(T,h,H,G){
 const checks=[],J=k=>JSON.parse(T[k]),pin=t=>G.textPin(t),eq=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b)),C=(id,p,detail)=>checks.push({id,result:p?"PASS":"FAIL",detail});
 const p=J("packet_file"),o=J("outer_file"),f=J("freeze"),ad=J("actual_admission"),ia=J("input_admission"),m=J("manifest"),cust=J("custody_file");
 C("exact root-admitted freeze whole dictionary",eq(f,ad.actual_freeze),pin(T.freeze));
 C("selected frozen source plan",eq(pin(T.frozen_plan),ad.source_plan)&&o.proof.plan_sha256===ad.source_plan.sha256&&o.proof.plan_bytes===ad.source_plan.bytes,ad.source_plan);
 C("local-only source tuple",o.proof.source_commit===f.source_commit&&o.proof.source_tree===f.source_tree&&J("source_commit_record").source_commit===f.source_commit&&J("source_commit_record").source_tree===f.source_tree,{commit:f.source_commit,tree:f.source_tree,remote_get:false});
 C("opaque bundle identity bound",o.scope.source_bundle_only.git_blob===ad.bundle.git_blob_sha&&o.proof.source_bundle.sha256===ad.bundle.sha256&&o.proof.source_bundle.bytes===ad.bundle.bytes&&o.proof.base_commit===f.bundle_base,{git_blob:ad.bundle.git_blob_sha,sha256:ad.bundle.sha256,bytes:ad.bundle.bytes});
 C("source root and API authority",eq(pin(T.actual_admission),p.current_source_authority)&&eq(pin(T.actual_admission),J("api_file").actual_source_root)&&eq(pin(T.source_genuine),ad.source_genuine),pin(T.actual_admission));
 C("single exact admitted LEFT input",eq(pin(T.input_admission),p.current_input_authority)&&eq(pin(T.input_map),ad.accepted_map)&&eq(pin(T.required101),ad.required101),pin(T.input_admission));
 for(const[k,role]of [["map","input_map"],["receipt","input_receipt"],["plan","input_plan"]])C("actual input authority "+k,eq(ia.actual[k],pin(T[role])),ia.actual[k]);
 for(let i=0;i<2;i++){const r=ad.sources[i],body=T[i?"source_second":"source_first"],frozen=J("frozen_plan").modules[r.module];C("admitted selected source body "+r.module,eq(pin(body),r.source)&&frozen.sha256===r.source.sha256&&frozen.bytes===r.source.bytes,r.source);C("admitted selected public endpoints "+r.module,eq(frozen.endpoints,r.endpoints)&&eq(frozen.imports,r.imports),r.endpoints);}
 C("all author manifest rows complete",m.payloads.length===67&&m.payload_count===67&&m.payload_bytes===m.payloads.reduce((s,r)=>s+r.bytes,0)&&m.payload_bytes===12485217,67);
 C("manifest exact candidate and packet",m.candidate===h.candidate.commit&&m.tree===h.candidate.tree&&eq(m.packet,h.packet),h.candidate);
 C("author custody exact manifest",eq(cust.manifest,pin(T.manifest))&&cust.payload_count===m.payload_count&&cust.payload_bytes===m.payload_bytes,cust.manifest);
 C("author custody same root and selection",cust.candidate===h.candidate.commit&&cust.tree===h.candidate.tree&&cust.sole_parent===h.candidate.sole_parent&&eq(cust.source_authority,pin(T.actual_admission))&&eq(cust.input_authority,pin(T.input_admission)),cust.source_authority);
 C("author readback full receipt",J("readbacks_file").failed.length===0&&J("readbacks_file").payload_count===67&&J("readbacks_file").all_complete_text_equality===true,pin(T.readbacks_file));
 C("native result remains unproduced",cust.results.native_run===null&&cust.results.native_job===null&&cust.results.master===null&&cust.results.accepted_new_modules===0,cust.results);
 C("exact strict target limit preserved",o.limits.original_proof_stage_limits.cpu_affinity_count===1&&o.limits.original_proof_stage_limits.proof_action_cpu_seconds===1200&&o.limits.original_proof_stage_limits.proof_action_wall_seconds===1210&&o.limits.original_proof_stage_limits.address_space_bytes===8589934592,o.limits.original_proof_stage_limits);
 C("no supplied proofs accepted by review",ad.custody.source_only===true&&ad.custody.native_result===null&&h.scope.actual_native_result===null&&h.scope.accepted_LEFT_recompile_or_replay===false,h.scope.actual_native_result);
 const failed=checks.filter(c=>c.result!=="PASS");return{schema:"p196.seam-heads-native01-genuine-final-binding-checks.v1",status:failed.length?"BLOCKED":"PASS",checks,check_count:checks.length,failed};
}
