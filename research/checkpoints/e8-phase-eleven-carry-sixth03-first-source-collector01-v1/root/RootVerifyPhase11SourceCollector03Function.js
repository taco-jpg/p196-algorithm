function verifyPhase11SourceCollector03() {
 const H=eval(load("RootRecoveryUtilitiesSource")),G=eval(load("RootGitObjectIntegrityUtilitiesSource")),b=load("Phase11SourceCollector03LibraryBodies"),p=load("Phase11SourceCollector03Packet"),iv=JSON.parse(b["EXACT_INVERSES.json"]),api=JSON.parse(b["SOURCE_API.json"]),d=JSON.parse(b["original/COMPLETE_ORIGINAL102.json"]),plan=JSON.parse(b["original/EXPECTED_SOURCE_PLAN.json"]),checks=[];
 const eq=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b));
 function ck(name,ok){checks.push({name,ok:!!ok});if(!ok)throw Error(name);}
 function pin(name,text,want){ck(name,eq(G.textPin(text),want));}
 for(const f of p.members)pin("Full member "+f.path,b[f.path],{git_blob:f.git_blob,sha256:f.sha256,bytes:f.bytes});
 for(const [label,base,next,groups]of[["source",b["baseline/publish_original_artifacts.py"],b["source/publish_original_artifacts.py"],iv.source_groups],["workflow",b["baseline/workflow.yml"],b["source/workflow.yml"],iv.workflow_groups]]){
  let x=base;
  for(const g of groups){ck(label+" before "+g.label,H.sha256(x)===g.before_sha256);const positions=[];for(let q=x.indexOf(g.old);q>=0;q=x.indexOf(g.old,q+g.old.length))positions.push(q);ck(label+" positions "+g.label,eq(positions,g.before_positions)&&positions.length===g.occurrences);x=x.split(g.old).join(g.new);ck(label+" after "+g.label,H.sha256(x)===g.after_sha256);}
  ck(label+" whole forward",x===next);
  for(const g of [...groups].reverse()){ck(label+" reverse input "+g.label,H.sha256(x)===g.after_sha256);x=x.split(g.new).join(g.old);ck(label+" reverse output "+g.label,H.sha256(x)===g.before_sha256);}
  ck(label+" whole inverse",x===base);
 }
 ck("Exact substitution counts",iv.source_groups.length===8&&iv.workflow_groups.length===6);
 const src=b["source/publish_original_artifacts.py"],base=b["baseline/publish_original_artifacts.py"];
 for(const f of iv.functions){const x=src.slice(f.new_start,f.new_end),y=base.slice(f.old_start,f.old_end);pin("New actual span "+f.name,x,f.new_pin);pin("Old actual span "+f.name,y,f.old_pin);if(f.unchanged)ck("Unchanged generic "+f.name,x===y);}
 ck("Eight unchanged generic declarations",iv.functions.filter(x=>x.unchanged).length===8);
 for(const s of api.spans){const x=src.slice(s.start_character,s.end_character);ck("API exact text "+s.name,x===s.text);pin("API actual pin "+s.name,x,s.pin);}
 const map=load("Actual622Map");ck("Exactly102 full original records",Object.keys(d.records).length===102);
 for(const[n,r]of Object.entries(d.records))ck("Whole accepted original record "+n,eq(r,map[n]));
 ck("Three target order",eq(plan.target_order,p.scope.target_order)&&plan.target_order.length===3);
 const root=load("Phase11Prepare03RootReview");ck("Genuine root preparation pin",p.source_preparation_root.git_blob==="06e3444759b35d5a84b344a0de8a7946b5405547");
 ck("Source scope matches prior genuine review",eq(p.scope.targets.map(x=>({module:x.module,source:x.source,source_packet:x.source_packet,endpoints:x.endpoints})),root.source_targets.map(x=>({module:x.module,source:x.source,source_packet:x.source_packet,endpoints:x.endpoints}))));
 ck("Ten endpoints",p.scope.targets.reduce((n,x)=>n+x.endpoints.length,0)===10);
 ck("No accepted future targets",p.scope.targets.every(x=>x.accepted===false)&&p.scope.pending_external_imports.length===0&&p.scope.same_cohort_edges.length===2);
 ck("Fixed original producer",p.original.head==="38eded4fd5c679f9aa84597a7402f7883d8a8dab"&&p.original.run===51995638066&&p.original.job===160763723175&&p.original.attempt===1);
 const metadata=load("Phase11Prepare03OriginalArtifactMetadata");for(const a of p.selected_originals){const q=metadata.artifacts.find(x=>x.id===a.id);ck("Original metadata "+a.id,!!q&&q.size_in_bytes===a.bytes&&q.digest==="sha256:"+a.sha256&&!q.expired);}
 ck("Original log already consumed",load("Phase11Prepare03OriginalLogAPIStarted")===true&&p.original_log.raw_git_blob===load("Phase11Prepare03OriginalLogPin").git_blob);
 ck("No original pair previously claimed",!load("Phase11SourceCollector03PairAcquisitionStarted"));
 ck("All14 future identities null",Object.keys(p.future).length===14&&Object.values(p.future).every(x=>x===null));
 ck("No proof or intake action",p.actions.compiler===0&&p.actions.checker===0&&p.actions.original_apis===0&&p.scope.new_mathematical_acceptance===0);
 ck("Exact resource caps",eq(p.resources,{address_space_bytes:1073741824,cpu_seconds:600,wall_seconds:1200,cpu_affinity_count:1,outer_seconds:1260,job_minutes:30}));
 ck("Fixed archive caps",eq(p.archive_caps,{expanded_bytes:536870912,member_bytes:67108864,max_member_count:10000,part_bytes:4194304}));
 ck("Full Library410 checks",load("Phase11SourceCollector03LibraryVerification").checks.length===410);
 return{schema:"e8-root-phase11-sourcecollector03-independent-controls-v1",status:"PASS_SOURCE_CONTROL_ONLY_UNINVOKED",checks,source:p.source,workflow:p.workflow,source_inverse_groups:8,workflow_inverse_groups:6,unchanged_generic_declarations:8,full_original_records:102,target_count:3,endpoint_count:10,original_pair_untouched:true,compiler_calls:0,new_acceptance:0};
}
