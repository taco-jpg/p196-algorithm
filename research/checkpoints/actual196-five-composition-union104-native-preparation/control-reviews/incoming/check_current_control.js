function checkFive104Current(I, H, U) {
  const checks=[], add=(name,ok,detail=null)=>checks.push({name,pass:!!ok,...(detail===null?{}:{detail})});
  const same=(a,b)=>U.canonical(a)===U.canonical(b), pin=(t,p)=>{const q=H(t);return q.bytes===p.bytes&&q.sha256===p.sha256&&q.git_blob===(p.git_blob??p.git_blob_sha1);};
  const f=I.files, j=p=>JSON.parse(f[p]), C=I.bound_contract, scope=j("scope.json"), T=scope.targets;
  const controller=f["prepare_five_union104_gate.py"],reader=f["git_origin_cache.py"],workflow=f["research-serotine95-five-composition-union104.yml.txt"];
  const delta=j("CONTROL_DELTA.json"),fb=j("FUNCTION_BINDINGS.json"),inventory=j("FULL_TYPE_INVENTORY.json"),project=j("PROJECT_CLOSURE.json");
  const u91=j("PROVIDER_UNION.json"),u94=j("PROVIDER_UNION94.json"),u98=j("PROVIDER_UNION98.json"),u104=j("PROVIDER_UNION104.json");
  const p4=j("EXTRA_EXISTING_GIT4_PLAN.json"),p6=j("EXTRA_RECEIVED_GIT6_PLAN.json"),manifest=j("GIT_ORIGIN_CACHE_MANIFEST.json");
  const short=p=>{if(!p.startsWith(I.prefix+"/"))throw Error("Outside preparation "+p);return p.slice(I.prefix.length+1);};
  const fullPin=p=>({bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob??p.git_blob_sha1});
  add("actual current source core",I.core==="fee4c03eaaafd5f37adf4ff46402364a8a9239e5"&&I.metadata.core.sha===I.core&&I.metadata.core.tree.sha==="15862a3d74b8e7f5cf1ce7c44dc2359d81405a12");
  add("actual sole installer parent",same(I.metadata.core.parents.map(x=>x.sha),[I.metadata.installer.sha])&&I.metadata.installer.sha==="acb08a8a36940899135e8f66fccd785ab2c27649");
  add("actual current binding parent",I.bound==="9087441917222208c154eeabec3a0b1b9d0bbc82"&&same(I.metadata.bound.parents.map(x=>x.sha),[I.core]));
  add("actual author receipt parent",same(I.metadata.author_final.parents.map(x=>x.sha),[I.bound])&&I.metadata.author_final.sha==="8cf9244cbbc3ef12a466d4f3c30c054f4bc44623");
  add("actual Root report and final lineage",same(I.metadata.root_report.parents.map(x=>x.sha),[I.metadata.author_final.sha])&&same(I.metadata.root_final.parents.map(x=>x.sha),[I.metadata.root_report.sha])&&I.metadata.root_final.sha==="e86e0bccec775bf40b0a80c39a664d4e454c6691");
  add("current core exact additions",I.deltas.core.length===125&&I.deltas.core.every(x=>x.status==="added"&&x.path.startsWith(I.prefix+"/")));
  add("current binding documentary boundary",I.deltas.bound.length===11&&I.deltas.bound.filter(x=>x.status==="added").length===8&&same(I.deltas.bound.filter(x=>x.status==="modified").map(x=>short(x.path)).sort(),["CONTROL_REVIEW_CONTRACT.json","READINESS.json","RUNTIME_SOURCE_BINDING.json"]));
  add("author final receipt-only delta",I.deltas.author_final.length===1&&I.deltas.author_final[0].status==="added"&&I.deltas.author_final[0].path===I.prefix+"/runtime_binding/PUBLICATION_READBACK.json");
  add("Root current report and receipt additions",I.deltas.root_report.length===6&&I.deltas.root_report.every(x=>x.status==="added")&&I.deltas.root_final.length===1&&I.deltas.root_final[0].status==="added");
  const coreRows=j("CURRENT_CORE_FILE_MANIFEST.json").files;
  add("all176 current full readbacks retained",coreRows.length===175&&Object.keys(I.core_readbacks).length===176&&Object.keys(f).length===84);
  for(const row of coreRows){
    const r=I.core_readbacks[row.path];
    add("actual core file "+row.path,!!r&&r.commit===I.core&&r.path===I.prefix+"/"+row.path&&same(fullPin(r),fullPin(row))&&r.entry.sha===row.git_blob&&r.entry.size===row.bytes&&r.entry.mode==="100644"&&r.entry.type==="blob"&&(!(row.path in f)||pin(f[row.path],row)));
  }
  add("manifest self complete hash",pin(f["CURRENT_CORE_FILE_MANIFEST.json"],I.core_readbacks["CURRENT_CORE_FILE_MANIFEST.json"]));
  add("bound contract current identity",C.reviewed_commit===I.core&&C.source_identity_binding_pending===false&&C.required_report_schema==="p196-five-composition-union104-control-review-v1"&&C.required_status==="CONTROL_SOURCE_PASS_NATIVE_PENDING");
  add("bound contract counts",C.new_module_count===5&&C.new_endpoint_count===8&&C.old_module_count===104&&C.new_native_stages===15&&C.legacy_module_count===6&&C.legacy_graft_count===111&&Object.keys(C.roles).length===34);
  for(const [role,r] of Object.entries(C.roles))add("current role "+role,pin(f[short(r.path)],r));
  for(const [name,r] of Object.entries(I.baseline_sources))add("actual whole baseline "+name,r.commit==="7638d53c5a6e78b7289f4de9c327a153460c7b49"&&pin(r.text,r)&&r.text===f[{"controller":"baseline-runtime/prepare_six_union94_gate.py","reader":"baseline-runtime/git_origin_cache.py","workflow":"baseline-runtime/workflow.yml.txt"}[name]]);
  const baseline={controller:I.baseline_sources.controller.text,reader:I.baseline_sources.reader.text,workflow:I.baseline_sources.workflow.text},current={controller,reader,workflow};
  add("51 explicit reversible frames",delta.frames.length===51);
  const forward={...baseline},reverse={...current};
  delta.frames.forEach((frame,i)=>{forward[frame.file]=U.applyFrame(forward[frame.file],frame);add("forward frame "+i,true,{file:frame.file,callable:frame.callable,label:frame.label});});
  [...delta.frames].reverse().forEach(frame=>{reverse[frame.file]=U.applyFrame(reverse[frame.file],frame,true);});
  for(const name of Object.keys(current))add("whole forward and inverse "+name,forward[name]===current[name]&&reverse[name]===baseline[name]);
  const beforeBlocks=U.blocks(baseline.controller),afterBlocks=U.blocks(controller);
  add("top-level block inventory",Object.keys(beforeBlocks).length===28&&same(Object.keys(beforeBlocks),Object.keys(afterBlocks))&&fb.functions.length===28);
  add("only five controller blocks changed",same(fb.functions.filter(x=>x.changed).map(x=>x.name).sort(),["NativeGate","bind_control_review","load_scope","preflight","prepare"].sort()));
  for(const r of fb.functions)add("whole controller block "+r.name,pin(beforeBlocks[r.name],r.before)&&pin(afterBlocks[r.name],r.after)&&(r.changed?beforeBlocks[r.name]!==afterBlocks[r.name]:beforeBlocks[r.name]===afterBlocks[r.name]));
  const beforeMethods=U.blocks(beforeBlocks.NativeGate,true),afterMethods=U.blocks(afterBlocks.NativeGate,true);
  add("NativeGate method inventory",Object.keys(beforeMethods).length===7&&same(Object.keys(beforeMethods),Object.keys(afterMethods)));
  for(const r of fb.native_gate_methods)add("whole native method "+r.name,pin(beforeMethods[r.name],r.before)&&pin(afterMethods[r.name],r.after)&&(r.changed?beforeMethods[r.name]!==afterMethods[r.name]:beforeMethods[r.name]===afterMethods[r.name]));
  add("strict native stage literal",beforeMethods.stage===afterMethods.stage&&H(afterMethods.stage).sha256==="70080dd2d6620a526914134aa1823674e0bb9be56857b2817c4f62e409ff6edc");

  const names=["ThreeTenFourteenAcceptedContinuations","ThreeTenFourteenClockCompleteContinuations","ThreeTenFourteenFiveNineContinuations","SixteenNineSmallClockCompleteProfile","ThreeTenFourteenFiveNineGrowthRefinement"],modules=names.map(x=>"P196.Actual196NongrowthAdjacency."+x),endpoints=T.flatMap(t=>t.endpoints);
  add("fixed selection and full inventory",same(T.map(t=>t.module),modules)&&T.length===5&&endpoints.length===8&&inventory.new_module_count===5&&inventory.new_endpoint_count===8&&inventory.modules.length===5);
  add("scope remains inactive",scope.status==="PREPARED_INACTIVE"&&["source_commit","activation_base","root_control_review","independent_control_review"].every(k=>scope[k]===null));
  add("scope resource and execution counts",scope.new_module_count===5&&scope.new_endpoint_count===8&&scope.new_native_stages===15&&scope.old_module_count===104&&scope.provider_union_count===104&&scope.old_builds===0&&scope.old_replays===0&&scope.new_tool_builds===0&&scope.new_trace_files===0&&scope.new_ledger_entries===0);
  add("no pending provider fiction",scope.extra3_restoration_binding_pending===false&&scope.existing4_restoration_binding_pending===false&&scope.received6_restoration_binding_pending===false&&scope.portable_provider_ready_count===104);
  add("descriptor digest",H(U.canonical(T)).sha256==="634b323c044a9ff8a00db80a391e0b2e063543b3f9f92b46e466648c7876cad5"&&C.target_descriptor_sha256==="634b323c044a9ff8a00db80a391e0b2e063543b3f9f92b46e466648c7876cad5");
  add("controller fixed module and endpoint globals",same(U.assignment(controller,"EXPECTED_MODULES"),modules)&&same(U.assignment(controller,"EXPECTED_ENDPOINTS"),endpoints));
  const cacheByAddress=new Map(manifest.entries.map(e=>[e.original_commit+":"+e.original_path,e]));
  for(const t of T){
    const source=f[short(t.source_path)],audit=f[short(t.audit_path)],review=j(t.original_source_review.local_file),inv=inventory.modules.find(x=>x.module===t.module),types=U.leanTypes(source,audit,t.module,t.endpoints);
    for(const role of ["source","audit"]){
      const expected={bytes:t[role+"_bytes"],sha256:t[role+"_sha256"],git_blob:t[role+"_git_blob"]},body=role==="source"?source:audit,r=review[role],e=cacheByAddress.get(t[role+"_origin_commit"]+":"+t[role+"_origin_path"]);
      add(t.module+" "+role+" current/original/review binding",pin(body,expected)&&!!e&&same(fullPin(e.expected),expected)&&r.commit===t[role+"_origin_commit"]&&r.path===t[role+"_origin_path"]&&r.bytes===expected.bytes&&r.sha256===expected.sha256&&U.aliasAccepts(r,expected.git_blob));
    }
    add(t.module+" exact genuine review",pin(f[t.original_source_review.local_file],t.original_source_review)&&review.schema===t.source_review_schema&&review.schema==="p196-independent-source-api-review-v1"&&review.checks_failed===0&&review.blockers.length===0&&same(review.endpoints,t.endpoints));
    add(t.module+" complete public and imported types",same(types.publicTypes,inv.full_public_types)&&same(types.auditTypes,inv.full_expanded_types)&&same(types.publicTypes,types.auditTypes)&&same(review.full_public_types,types.publicTypes)&&same(review.full_expanded_types,types.auditTypes));
    add(t.module+" raw type preservation",same(review.raw_public_types,inv.raw_public_types)&&same(review.raw_expanded_types,inv.raw_expanded_types)&&Object.keys(inv.raw_public_types).every(k=>inv.raw_public_types[k].trim()===types.publicTypes[k]));
    add(t.module+" source imports exact",same([...source.matchAll(/^import\s+([A-Za-z0-9_.]+)/gm)].map(x=>x[1]),t.imports));
  }
  const aliasModels=[
    [{git_blob:"a"},"a",true],[{git_blob_sha1:"a"},"a",true],[{git_blob:"a",git_blob_sha1:"a"},"a",true],
    [{},"a",false],[{git_blob:"b"},"a",false],[{git_blob_sha1:"b"},"a",false],[{git_blob:"a",git_blob_sha1:"b"},"a",false],[{git_blob:"b",git_blob_sha1:"a"},"a",false],[{git_blob:null,git_blob_sha1:"a"},"a",false],[{git_blob:"a",git_blob_sha1:null},"a",false]
  ];
  aliasModels.forEach((m,i)=>add("strict alias boundary "+i,U.aliasAccepts(m[0],m[1])===m[2]));
  add("implemented alias guard checks every declared alias",afterBlocks.preflight.replace(/\s+/g,"").includes('aliases=[entry[key]forkeyin("git_blob","git_blob_sha1")ifkeyinentry]')&&afterBlocks.preflight.replace(/\s+/g,"").includes('aliasesandall(value==target[role+"_git_blob"]forvalueinaliases)'));
  const unions=[[u91,91],[u94,94],[u98,98],[u104,104]];
  for(const [u,n] of unions)add("exact union "+n,u.provider_count===n&&(n===91?u.source_object_files===undefined:u.source_object_files===2*n)&&u.providers.length===n&&new Set(u.providers.map(p=>p.module)).size===n&&same(u.order,u.providers.map(p=>p.module)));
  add("all91 provider tuples preserved",same(u94.providers.slice(0,91),u91.providers));
  add("all94 provider tuples preserved",same(u98.providers.slice(0,94),u94.providers)&&same(u104.providers.slice(0,94),u94.providers));
  add("all98 provider tuples preserved",u98.providers.every(p=>u104.providers.some(q=>q.module===p.module&&same(p,q))));
  add("four exact existing providers",same(u98.providers.slice(94).map(p=>p.module),p4.module_order)&&same(p4.module_order,["TwelveSevenNineAffineIncomingProfile","FiveNineSmallIncomingProfile","FiveNineUpperSmallIncomingProfile","SixteenNineSmallFivePredecessorProfile"].map(x=>"P196.Actual196NongrowthAdjacency."+x)));
  add("six exact received providers",same(u104.providers.filter(p=>!u98.order.includes(p.module)).map(p=>p.module).sort(),[...p6.module_order].sort())&&same(p6.module_order,["SixThreeNineIncomingProfile","SixThreeFourteenFourPredecessorProfile","FiveNineNineIncomingProfile","ThreeFourFourIncomingObstruction","ThreeTenFourteenAffineIncomingProfile","ThreeTenFourteenSelectedIncomingProfile"].map(x=>"P196.Actual196NongrowthAdjacency."+x)));
  add("excluded accepted174 and unselected SevenSix",!u104.order.some(x=>/TenSeventeenFourIncomingProfile$|SevenSixElevenAffineIncomingProfile$/.test(x))&&u104.accepted174_included===false);
  const available=new Set(u104.standard_modules);
  for(const row of u104.providers){add("provider dependency order "+row.module,row.imports.every(x=>available.has(x)));available.add(row.module);}
  for(const t of T){add("target dependency order "+t.module,t.imports.every(x=>available.has(x)));available.add(t.module);}
  add("109 project nodes",project.project_order.length===109&&new Set(project.project_order).size===109&&same(project.project_order,[...u104.order,...modules])&&project.old_module_count===104&&project.new_module_count===5);
  add("restoration plans fixed transitions",p4.provider_count_before===94&&p4.provider_count_after===98&&p4.source_object_files_before===188&&p4.source_object_files_added===8&&p4.source_object_files_after===196&&p6.provider_count_before===98&&p6.provider_count_after===104&&p6.source_object_files_before===196&&p6.source_object_files_added===12&&p6.source_object_files_after===208);
  add("restoration plans exact union pins",pin(f["PROVIDER_UNION94.json"],p4.base_union_pin)&&pin(f["PROVIDER_UNION98.json"],p4.complete_union_pin)&&pin(f["PROVIDER_UNION98.json"],p6.base_union_pin)&&pin(f["PROVIDER_UNION104.json"],p6.complete_union_pin));
  add("literal received validator pin",pin(f["validate_received_originals.py"],p6.validator_pin)&&H(f["validate_received_originals.py"]).git_blob==="a8167954ca8451bdab4cc1f75341918e0f822349");
  add("bounded object and aggregate limits",p4.limits.max_object_bytes===4194304&&p4.limits.max_metadata_bytes===1048576&&p4.limits.max_total_bytes===8388608&&p6.limits.max_object_bytes===4194304&&p6.limits.max_metadata_bytes===1048576&&p6.limits.max_total_bytes===16777216);
  for(const [name,p] of [["git4",p4],["git6",p6]])add(name+" no execution credit",p.original_endpoint_requests===0&&p.accepted_proof_replays===0&&p.native_processes===0&&p.canonical_keys_created===0&&p.trace_files_created===0&&p.ref_mutations===0&&p.production_intake_performed_by_this_preparation===false);

  const address=o=>o.commit+":"+o.path, readOrigin=o=>{const t=I.provider_texts[address(o)];if(!t||!pin(t.text,o))throw Error("Missing or altered ordinary member "+o.path);return t.text;};
  const objectPair=p=>({source:U.pair(p.source),object:U.pair(p.object)}), providerByName=new Map(u104.providers.map(p=>[p.module,p]));
  for(const [key,r] of Object.entries(I.provider_texts))add("ordinary received text "+key,pin(r.text,r.origin)&&same(H(r.text),r.pin)&&!/\.(?:olean|log)$/.test(r.origin.path)&&!r.origin.path.includes("/logs/"));
  let bytes4=0;
  for(const p of p4.providers){
    const accepted=JSON.parse(readOrigin(p.members.accepted_record)),context=JSON.parse(readOrigin(p.members.dependency_context)),row=providerByName.get(p.module);
    add(p.module+" existing full accepted record",same(accepted,p.accepted_record)&&accepted.status==="STANDALONE_ACCEPTED_MODULE"&&accepted.canonical_replay_key===null&&accepted.trace===null&&accepted.old_module_builds===0&&accepted.old_module_replays===0&&accepted.canonical_verifier_invoked===false&&accepted.ledger_written===false);
    add(p.module+" existing source object audit pins",same(U.pair(p.source),U.pair(p.members.source))&&same(U.pair(p.object),U.pair(p.members.object))&&same(U.pair(p.audit),U.pair(p.members.audit))&&same(objectPair(p),objectPair(row))&&accepted.source_bytes===p.source.bytes&&accepted.source_sha256===p.source.sha256&&same(accepted.object,U.pair(p.object)));
    add(p.module+" existing full context",same(context,p.dependency_context)&&H(readOrigin(p.members.dependency_context)).sha256===accepted.dependency_context_sha256);
    add(p.module+" existing direct imports match94",p.imports.every(m=>m==="Std"||(u94.order.includes(m)&&same(objectPair(providerByName.get(m)),objectPair(context.dependencies[m])))));
    add(p.module+" existing full endpoint inventory",same(p.endpoints,p.full_type.endpoints)&&same(accepted.endpoints,p.endpoints)&&accepted.explicit_imported_types===p.endpoints.length);
    for(const [i,kind] of ["compile","replay","audit"].entries()){
      const o=p.members[kind+"_receipt"],stage=JSON.parse(readOrigin(o)),saved=p.saved_stage_records[i],withoutName=x=>{const y={...x};delete y.name;return y;};
      add(p.module+" existing "+kind+" original receipt",same(withoutName(stage),withoutName(saved))&&stage.kind===kind&&stage.module===p.module&&stage.status==="PASS"&&stage.returncode===0&&stage.timed_out===false&&stage.interrupted===false&&stage.warning_seen===false&&accepted.stage_receipts[i].sha256===o.sha256&&accepted.stage_receipts[i].status==="PASS");
    }
    const memberValues=Object.values(p.members);bytes4+=memberValues.reduce((n,o)=>n+o.bytes,0);
    add(p.module+" existing member cap",memberValues.length===10&&memberValues.every(o=>o.bytes<=(o===p.members.object?p4.limits.max_object_bytes:p4.limits.max_metadata_bytes)));
  }
  add("exact existing4 aggregate fits",bytes4===8189049&&bytes4<=p4.limits.max_total_bytes,{bytes:bytes4,cap:p4.limits.max_total_bytes});
  let bytes6=0,receivedMembers=0;
  const selectedSeen=new Set(u98.order);
  for(const g of p6.groups){
    const body=readOrigin(g.descriptor_origin),d=JSON.parse(body),caseBody=f[g.case_file],c=JSON.parse(caseBody);
    add(g.case_id+" exact CASE authority",pin(caseBody,g.case_pin)&&same(g.case_pin,fullPin(g.case_origin))&&c.case_id===g.case_id&&same(c.original,g.original)&&same(c.original_partition,g.original_partition));
    add(g.case_id+" verified original descriptor",d.schema==="p196-verified-original-modules-receiving-v2"&&d.status==="VERIFIED"&&d.case_id===g.case_id&&same(d.original,g.original)&&same(d.original_partition,g.original_partition)&&same(d.carrier,g.carrier)&&same(d.module_order,g.module_order));
    add(g.case_id+" descriptor actual sole carrier parent",same(I.origin_metadata[g.descriptor_origin.commit].parents.map(x=>x.sha),[g.carrier.commit])&&I.origin_metadata[g.carrier.commit].tree.sha===g.carrier.tree);
    add(g.case_id+" one spent intake and zero proof processes",d.received_original_requests===1&&d.native_processes===0&&d.accepted_proof_processes===0&&d.ref_mutations===0&&g.module_order.every(m=>d.canonical_keys[m]===null));
    const members=Object.values(g.carrier.members);receivedMembers+=members.length;bytes6+=g.descriptor_origin.bytes+members.reduce((n,o)=>n+o.bytes,0);
    add(g.case_id+" exact member inventory",members.length===g.selected_member_count&&members.length===7*g.module_order.length+3&&d.selected_member_count===members.length);
    const context=JSON.parse(readOrigin(g.carrier.members.dependency_context));
    add(g.case_id+" preserved complete historical context",context.old_module_count===g.historical_context_provider_count&&Object.keys(context.dependencies).length===g.historical_context_provider_count&&H(readOrigin(g.carrier.members.dependency_context)).sha256===c.dependency_context_sha256&&d.dependency_context_sha256===c.dependency_context_sha256&&same(d.expected_old_objects,c.expected_old_objects));
    for(const m of g.module_order){
      const cp=c.providers.find(x=>x.module===m),dp=d.providers[m],row=providerByName.get(m),member=role=>g.carrier.members[m+"/"+role],accepted=JSON.parse(readOrigin(member("accepted_record")));
      add(m+" received accepted record authority",same(accepted,cp.accepted_record)&&same(accepted,d.accepted_records.find(x=>x.module===m))&&accepted.status==="STANDALONE_ACCEPTED_MODULE"&&accepted.canonical_replay_key===null&&accepted.trace===null&&accepted.old_module_builds===0&&accepted.old_module_replays===0);
      add(m+" received pin pairs and full type",same(objectPair(cp),objectPair(dp))&&same(objectPair(dp),objectPair(row))&&same(U.pair(cp.source),U.pair(member("source")))&&same(U.pair(cp.object),U.pair(member("object")))&&same(U.pair(cp.audit),U.pair(member("audit")))&&same(cp.full_type,d.full_public_types[m])&&same(accepted.endpoints,cp.endpoints));
      add(m+" direct dependencies in restored current closure",cp.imports.every(x=>x==="Std"||(selectedSeen.has(x)&&same(objectPair(providerByName.get(x)),cp.direct_dependency_pins[x])))&&same(cp.imports,dp.imports)&&same(cp.imports,row.imports));
      for(const [i,kind] of ["compile","replay","audit"].entries()){
        const o=member(kind+"_receipt"),stage=JSON.parse(readOrigin(o)),saved=cp.saved_stage_records[i],withoutName=x=>{const y={...x};delete y.name;return y;};
        add(m+" received "+kind+" exact receipt",(saved===undefined||saved===null||same(withoutName(stage),withoutName(saved)))&&stage.kind===kind&&stage.module===m&&stage.status==="PASS"&&stage.returncode===0&&stage.warning_seen===false&&stage.interrupted===false&&stage.timed_out===false&&accepted.stage_receipts[i].sha256===o.sha256&&accepted.stage_receipts[i].status==="PASS");
      }
      selectedSeen.add(m);
    }
    add(g.case_id+" received member cap",members.every(o=>o.bytes<=(o.original_member.endsWith(".olean")?p6.limits.max_object_bytes:p6.limits.max_metadata_bytes))&&g.descriptor_origin.bytes<=p6.limits.max_metadata_bytes);
  }
  add("exact received6 aggregate fits",bytes6===15644954&&bytes6<=p6.limits.max_total_bytes&&receivedMembers===51,{bytes:bytes6,cap:p6.limits.max_total_bytes,members:receivedMembers});
  add("current closure does not absorb unrelated historical93",p6.groups.find(g=>g.case_id==="run-52119975011").historical_context_provider_count===93&&!selectedSeen.has("P196.Actual196NongrowthAdjacency.SevenSixElevenAffineIncomingProfile")&&selectedSeen.size===104);

  add("cache schema and exact counts",manifest.schema==="p196-git-origin-cache-v1"&&manifest.entries.length===254&&manifest.scope.addresses===254&&manifest.scope.original_commits===31&&manifest.scope.opaque_binary_entries===27&&manifest.scope.unread_saved_log_entries===16&&Object.keys(I.origin_metadata).length===31);
  add("cache binding actual DATA",I.cache_binding.snapshot_commit==="7c1ba4940a70fb56cbdd142e64eac6a0cd44470e"&&I.cache_binding.snapshot_cache_tree==="60d42d2335ef456e4c313982bdff40a8684d8ac7"&&I.cache_binding.address_count===254&&I.cache_binding.original_api_commit_count===31&&I.cache_binding.opaque_member_count===27);
  const prefix=U.assignment(reader,"CACHE_PREFIX"),prefixRoot=prefix.slice(0,prefix.lastIndexOf("/"))+"/";
  add("current derived snapshot prefix guard",prefix===I.prefix+"/origin-cache"&&reader.includes('str(relative(origin["path"])).startswith(CACHE_PREFIX.rsplit("/", 1)[0] + "/")'));
  const validRelative=p=>typeof p==="string"&&!p.startsWith("/")&&!p.split("/").some(x=>!x||x==="."||x==="..")&&!p.includes("\\");
  const prefixCases=[
    [I.prefix+"/GIT_ORIGIN_CACHE_MANIFEST.json",true],
    ["research/checkpoints/actual196-eight-exterior-native-preparation/GIT_ORIGIN_CACHE_MANIFEST.json",false],
    ["research/checkpoints/actual196-five-exterior-union93-native-preparation/GIT_ORIGIN_CACHE_MANIFEST.json",false],
    [I.prefix+"-other/GIT_ORIGIN_CACHE_MANIFEST.json",false],
    [I.prefix+"/../GIT_ORIGIN_CACHE_MANIFEST.json",false],
    ["/"+I.prefix+"/GIT_ORIGIN_CACHE_MANIFEST.json",false],
    [I.prefix+"/nested/GIT_ORIGIN_CACHE_MANIFEST.json",true]
  ];
  prefixCases.forEach(([p,expected],i)=>add("snapshot prefix boundary "+i,(validRelative(p)&&p.startsWith(prefixRoot))===expected));
  add("cache reader callable bodies preserved",same(U.blocks(reader),U.blocks(baseline.reader)));
  add("cache reader exact global counts",reader.includes("ADDRESS_COUNT, ORIGIN_COUNT, OPAQUE_COUNT = 254, 31, 27"));
  add("cache unique addresses and paths",new Set(manifest.entries.map(e=>e.original_commit+":"+e.original_path)).size===254&&new Set(manifest.entries.map(e=>e.cache_path)).size===254&&I.address_bindings.length===254);
  for(const [commit,m] of Object.entries(I.origin_metadata))add("actual original API record "+commit,m.sha===commit&&same(m,manifest.original_api_commits[commit]));
  const chainMatches=(chain,root,path,expected)=>{
    const segments=path.split("/");if(chain.length!==segments.length)return false;
    let tree=root;
    for(let i=0;i<chain.length;i++){const e=chain[i],last=i===chain.length-1;if(e.tree!==tree||e.path!==segments[i]||e.mode!==(last?"100644":"040000")||e.type!==(last?"blob":"tree"))return false;tree=e.sha;}
    return tree===expected.git_blob_sha1&&chain.at(-1).size===expected.bytes;
  };
  for(const a of I.address_bindings){
    const e=cacheByAddress.get(a.original_commit+":"+a.original_path),m=I.origin_metadata[a.original_commit],expected=e.expected;
    const originalManifestChain=e.original_path_chain.map(x=>({tree:x.parent_tree_sha,path:x.path,sha:x.sha,mode:x.mode,type:x.type,...(x.size===undefined?{}:{size:x.size})}));
    add("exact original/current cache leaf "+a.original_commit+":"+a.original_path,same(a.expected,expected)&&a.cache_path===prefix+"/"+a.original_commit+"/"+a.original_path&&validRelative(a.cache_path)&&a.payload_body_read===false&&a.original_leaf.sha===expected.git_blob_sha1&&a.current_leaf.sha===expected.git_blob_sha1&&a.original_leaf.size===expected.bytes&&a.current_leaf.size===expected.bytes&&same(a.original_chain,originalManifestChain)&&chainMatches(a.original_chain,m.tree.sha,a.original_path,expected)&&chainMatches(a.current_chain,I.metadata.core.tree.sha,a.cache_path,expected));
  }
  const inputPins=U.assignment(controller,"INPUT_PINS");
  for(const [path,p] of Object.entries(inputPins))add("embedded controller input pin "+path,pin(f[path],p));
  const controlFiles=U.assignment(controller,"CONTROL_FILES"),executableFiles=U.assignment(controller,"EXECUTABLE_INPUT_FILES");
  add("control file boundaries",controlFiles.length===52&&executableFiles.length===43&&new Set(controlFiles).size===52&&new Set(executableFiles).size===43&&controlFiles.every(p=>p in f)&&executableFiles.every(p=>p in f));
  const g4=f["restore_existing_git4.py"],g6=f["restore_received_git6.py"];
  add("both complete installer plan pins",pin(f["EXTRA_EXISTING_GIT4_PLAN.json"],U.assignment(g4,"PLAN_PIN"))&&pin(f["EXTRA_RECEIVED_GIT6_PLAN.json"],U.assignment(g6,"PLAN_PIN")));
  add("installer metadata caps independently bounded",g4.includes("MAX_OBJECT_BYTES = 4194304")&&g6.includes("MAX_OBJECT_BYTES = 4194304")&&g4.includes("MAX_TOTAL_BYTES = 8388608")&&g6.includes("MAX_TOTAL_BYTES = 16777216"));
  const compact=s=>s.replace(/\s+/g,"");
  const prep=compact(afterBlocks.prepare),init=compact(afterMethods.__init__),pre=compact(afterBlocks.preflight);
  const transitions=[
    ['restoration["status"]=="VERIFIED"andrestoration["provider_count"]==91andrestoration["source_object_files"]==182',"verified91"],
    ['extra_result["provider_count"]==94andextra_result["source_object_files"]==6',"extra3"],
    ['existing4_result["provider_count"]==98andexisting4_result["source_object_files"]==8',"extra4"],
    ['received6_result["provider_count"]==104andreceived6_result["source_object_files"]==12',"extra6"]
  ];
  transitions.forEach(([s,name])=>add("prepare exact restoration transition "+name,prep.includes(s)));
  add("restoration call order91 then94 then98 then104",prep.indexOf('restoration["provider_count"]==91')<prep.indexOf('extra_result["provider_count"]==94')&&prep.indexOf('extra_result["provider_count"]==94')<prep.indexOf('existing4_result["provider_count"]==98')&&prep.indexOf('existing4_result["provider_count"]==98')<prep.indexOf('received6_result["provider_count"]==104'));
  add("prepared complete context104/208",prep.includes('"old_module_count":104')&&prep.includes('"source_object_files":208')&&prep.includes('"old_builds":0')&&prep.includes('"old_replays":0')&&prep.includes('"receiver_original_requests":0'));
  add("entry revalidates complete context104/208",init.includes('["old_module_count"]==self.bound["provider_union_count"]==104')&&init.includes('["source_object_files"]==208')&&init.includes('["provider_count"]==104'));
  add("literal full historical validator invoked",g6.includes("output = validator.validate_original_members(case, members)")&&g6.includes('CASE_CONTEXT_COUNTS')&&g6.includes('Original/current direct dependency identity'));
  add("installer read-only original route and protected writes",[g4,g6].every(s=>!s.includes("urlopen(")&&!s.includes("requests.get(")&&!s.includes("/actions/artifacts/")&&s.includes("cache.read(")&&s.includes("chmod(0o444)")&&s.includes("is_symlink()")));
  add("source full type and review guards retained",pre.includes('reviewed["full_public_types"]')&&pre.includes('reviewed["full_expanded_types"]')&&pre.includes('forrolein("source","audit")')&&pre.includes('entry=reviewed[role]'));
  add("strict source settings preserved",controller.includes('FLAGS=["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"]')&&controller.includes("len(os.sched_getaffinity(0))==1"));
  add("current workflow exact owned route",workflow.includes("branches: [research/serotine95-affine-nine-consumers-r1-native-20261224]")&&workflow.includes("contents: read")&&workflow.includes("actions: read")&&!workflow.includes("contents: write")&&!workflow.includes("workflow_dispatch"));
  add("current workflow strict resources",["timeout-minutes: 40","fetch-depth: 2",'LEAN_NUM_THREADS: "1"',"ulimit -v 8388608","ulimit -s 65536","ulimit -t 1200",'taskset -c "$R95_CPU" timeout --signal=TERM --kill-after=10s 1200'].every(s=>workflow.includes(s)));
  add("collection and partial-results mechanics literal",afterBlocks.collect===beforeBlocks.collect&&afterBlocks.main===beforeBlocks.main&&workflow.includes("if: always()")&&afterMethods.stage===beforeMethods.stage);
  add("current source reproduction remains separately attributed",I.author_reproduction.source.passed===617&&I.author_reproduction.source.failed===0&&I.author_reproduction.source.frames===51&&I.author_reproduction.source.generated_files===68&&I.author_reproduction.source.python_or_native_invocations===0);
  const bindingRun=JSON.parse(I.author_reproduction.binding_runner.outputs[0]);
  add("current binding reproduction remains separate",bindingRun.binding_checks===55&&bindingRun.failed===0&&bindingRun.core_checker_reexecuted===false);
  const rootReport=JSON.parse(I.root_current_control.report_text);
  add("actual Root current control binds same core",rootReport.reviewed_commit===I.core&&rootReport.checks_passed===804&&rootReport.checks_failed===0&&Object.entries(C.roles).every(([k,v])=>same(rootReport[k],v)));
  add("all independent action boundaries",Object.values(I.action_counters).every(x=>x===0));
  const failed=checks.filter(x=>!x.pass);
  return {schema:"p196-five104-incoming-current-checks-v1",status:failed.length?"FAIL":"PASS",passed:checks.length-failed.length,failed:failed.length,checks,failures:failed,counts:{new_module_count:5,new_endpoint_count:8,new_native_stages:15,old_module_count:104,project_node_count:109,core_full_text_versions:176,current_roles:34,cache_addresses:254,origin_commits:31,opaque_members:27,ordinary_provider_texts:78},models:{source_review_aliases:aliasModels.length,snapshot_prefix:prefixCases.length},actions:I.action_counters,author_reproduction:{source:617,binding:55,independent_credit:false},qualification:"Pure JavaScript source/data/authority checks. No Python syntax, Lean elaboration, runtime restoration, accepted proof replay, original parser, archive or object payload execution is claimed."};
}
