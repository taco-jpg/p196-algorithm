function checkNative117Restoration(R,H){
 const I=R.construction,S=I.restorer,P=JSON.parse(I.plan),B=JSON.parse(I.base_union),U=JSON.parse(I.union),C=JSON.parse(I.case),D=JSON.parse(I.descriptor);
 const rows=[],ck=(name,passed)=>rows.push({name,passed:!!passed}),canon=x=>x&&typeof x==="object"?(Array.isArray(x)?x.map(canon):Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])]))):x,eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b)),pair=x=>({bytes:x.bytes,sha256:x.sha256}),pin=x=>({bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob});
 const modules=["P196.Actual196NongrowthAdjacency.ThreeTenFourteenFiveNineGrowthRefinement","P196.Actual196NongrowthAdjacency.ThreeTenFourteenGrowingBitZeroFourthProfile","P196.Actual196NongrowthAdjacency.ThreeTenFourteenFiveNineNongrowingSelection"];
 const by=new Map(B.providers.map(r=>[r.module,r])),current=new Map(U.providers.map(r=>[r.module,r]));
 ck("actual immutable restoration core",R.source_commit.sha==="6f2a113c73d0bdba5b7b9b27ff3b3b088253ccb3"&&R.source_commit.tree.sha==="a957e3beab2f7353d288c3078b760eab8e318647"&&R.source_commit.parents.length===1);
 ck("all58 actual text leaves",Object.keys(R.files).length===58&&R.source_tree.tree.filter(e=>e.type==="blob").every(e=>{const p=H(R.files[e.path]);return e.mode==="100644"&&e.sha===p.git_blob&&e.size===p.bytes}));
 ck("current complete manifest",R.manifest.files.length===57&&R.manifest.files.every(e=>eq(pin(e),H(R.files[e.path]))));
 ck("actual baseline body and tree",I.baseline===R.actual_baseline&&H(I.baseline).git_blob===R.actual.baseline_binding.leaf.sha&&R.actual.baseline_binding.commit==="a29933ff421ee4ba7b4a0bf741cd5237b72789d8");
 ck("literal114 union from actual a299",H(I.base_union).git_blob===R.actual.base_union_binding.leaf.sha&&R.actual.base_union_binding.leaf.size===H(I.base_union).bytes);
 ck("literal original validator",H(R.validator).git_blob==="a8167954ca8451bdab4cc1f75341918e0f822349"&&H(R.validator).git_blob===R.actual.validator_binding.leaf.sha);
 ck("actual descriptor whole text",I.descriptor===R.actual_descriptor&&H(I.descriptor).git_blob===R.actual.descriptor_binding.leaf.sha&&R.actual.descriptor_binding.commit===P.groups[0].descriptor_origin.commit);
 let f=I.baseline;for(const x of R.delta.frames){ck("whole forward "+x.id,f.split(x.before).length-1===x.count);f=f.split(x.before).join(x.after);}ck("entire current executable",f===S);
 for(const x of [...R.delta.frames].reverse()){ck("whole inverse "+x.id,f.split(x.after).length-1===x.count);f=f.split(x.after).join(x.before);}ck("entire old executable recovered",f===I.baseline);
 ck("unchanged ten helper bodies",S.slice(S.indexOf("\ndef require("),S.indexOf("def restore("))===I.baseline.slice(I.baseline.indexOf("\ndef require("),I.baseline.indexOf("def restore(")));
 ck("fixed8MiB1MiB16MiB caps",["MAX_OBJECT_BYTES = 8388608","MAX_METADATA_BYTES = 1048576","MAX_TOTAL_BYTES = 16777216"].every(x=>S.includes(x)&&I.baseline.includes(x))&&eq(P.limits,{max_object_bytes:8388608,max_metadata_bytes:1048576,max_total_bytes:16777216}));
 const literal=name=>JSON.parse(S.match(new RegExp("^"+name+" = (.*)$","m"))[1]);
 ck("all actual embedded pins",eq(literal("PLAN_PIN"),H(I.plan))&&eq(literal("BASE_UNION_PIN"),H(I.base_union))&&eq(literal("COMPLETE_UNION_PIN"),H(I.union))&&eq(literal("CASE_PINS")[C.case_id],H(I.case))&&eq(literal("VALIDATOR_PIN"),H(R.validator)));
 ck("phase114to117and228to234",B.provider_count===114&&B.source_object_files===228&&P.provider_count_before===114&&P.provider_count_after===117&&P.extra_provider_count===3&&P.source_object_files_added===6&&P.source_object_files_after===234&&U.provider_count===117&&U.source_object_files===234);
 ck("literal old114 rows and order",B.providers.length===114&&by.size===114&&eq(U.providers.slice(0,114),B.providers)&&eq(U.order.slice(0,114),B.order));
 ck("exact unique new three",U.providers.length===117&&current.size===117&&eq(U.order,U.providers.map(r=>r.module))&&eq(U.order.slice(114),modules)&&modules.every(m=>!by.has(m)));
 ck("fixed one original group",P.groups.length===1&&P.groups[0].case_id==="run-52170111601"&&eq(P.module_order,modules)&&eq(D.module_order,modules)&&eq(C.providers.map(p=>p.module),modules));
 ck("correctedCASE and original partition",H(I.case).git_blob==="d030cea174841d849c69fe2366d9240a0b47266c"&&eq(P.groups[0].original,C.original)&&eq(C.original,D.original)&&eq(C.original_partition,D.original_partition)&&eq(C.original_partition.accepted,modules)&&C.original_partition.failed.length===1&&C.original_partition.unattempted.length===4);
 ck("original receiving single request data only",D.received_original_requests===1&&D.native_processes===0&&D.accepted_proof_processes===0&&D.ref_mutations===0&&D.schema==="p196-verified-original-modules-receiving-v2"&&D.status==="VERIFIED");
 ck("descriptor exact group",eq(P.groups[0].carrier,D.carrier)&&eq(P.groups[0].case_origin,D.case_origin)&&eq(P.groups[0].receiver_identity,D.receiver)&&D.case_origin.git_blob===H(I.case).git_blob&&D.original_source_packet_commit===C.original_source_packet_commit);
 ck("actual carrier root",R.actual.carrier_meta.sha===D.carrier.commit&&R.actual.carrier_meta.tree.sha===D.carrier.tree&&R.actual.carrier_prefix.leaf.sha===R.actual.carrier_tree.sha);
 const wanted=new Map(Object.entries(C.shared_member_paths).map(([k,p])=>[k,p]));for(const p of C.providers)for(const [role,path]of Object.entries(p.member_paths))wanted.set(p.module+"/"+role,path);
 ck("exact24 members",wanted.size===24&&Object.keys(D.carrier.members).length===24&&D.selected_member_count===24&&D.original_stage_receipts===9&&eq([...wanted.keys()].sort(),Object.keys(D.carrier.members).sort()));
 const basePath=D.case_origin.path.slice(0,-"/CASE.json".length);
 let total=H(I.descriptor).bytes,ordinary=0,opaque=0;
 for(const [key,o]of Object.entries(D.carrier.members)){
  const row=I.members[key],leaf=R.actual.carrier_tree.tree.find(x=>x.path===o.path.slice(basePath.length+1));
  ck("actual member identity "+key,o.commit===D.carrier.commit&&o.original_member===wanted.get(key)&&o.path===basePath+"/members/"+o.original_member&&leaf?.type==="blob"&&leaf.mode==="100644"&&leaf.sha===o.git_blob&&leaf.size===o.bytes&&eq(pin(row),pin(o)));
  if(key.endsWith("/object")){opaque++;ck("opaque boundary "+key,row.content_read===false&&!Object.hasOwn(row,"text")&&o.bytes<=8388608);}
  else{ordinary++;ck("whole ordinary member "+key,eq(H(row.text),pin(o))&&o.bytes<=1048576);}
  total+=o.bytes;
 }
 ck("exact byte budget and input boundary",total===16596224&&P.measured_selected_and_descriptor_bytes===total&&total<=16777216&&ordinary===21&&opaque===3);
 const ctx=JSON.parse(I.members.dependency_context.text),artifact=JSON.parse(I.members.artifact_bindings.text),identity=JSON.parse(I.members.run_identity.text);
 ck("whole original114 context equals current114",Object.keys(ctx.dependencies).length===114&&eq(Object.keys(ctx.dependencies).sort(),[...by.keys()].sort())&&B.providers.every(r=>eq(ctx.dependencies[r.module].source,pair(r.source))&&eq(ctx.dependencies[r.module].object,pair(r.object)))&&ctx.old_module_count===114&&ctx.source_object_files===228);
 ck("complete original object map",eq(Object.keys(C.expected_old_objects).sort(),[...by.keys()].sort())&&B.providers.every(r=>eq(C.expected_old_objects[r.module],pair(r.object))));
 ck("original scope and context pins",H(I.members.dependency_context.text).sha256===C.dependency_context_sha256&&ctx.scope_sha256===C.original_scope_pin.sha256&&ctx.head===C.original.head&&ctx.old_builds===0&&ctx.old_replays===0&&ctx.new_tool_builds===0&&ctx.lake_trace_synthesized===false&&ctx.ledger_written===false);
 ck("official original toolchain pins",ctx.toolchain.lean.sha256===C.runtime.lean_sha256&&ctx.toolchain.checker.sha256===C.runtime.checker_sha256&&C.runtime.address_space_limit_bytes===8589934592&&C.runtime.max_native_wall_seconds===1200&&eq(C.runtime.flags,["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"]));
 ck("original run identity",identity.source_commit===C.original.head&&identity.github_run_id===String(C.original.run_id)&&identity.github_run_attempt==="1"&&identity.github_job==="standalone"&&identity.mode==="standalone"&&identity.canonical_verifier_invoked===false&&identity.canonical_ledger_written===false);
 ck("artifact complete selected member map",artifact.head===C.original.head&&Object.entries(D.carrier.members).every(([k,o])=>k==="artifact_bindings"||eq(artifact.files[o.original_member],pair(o))));
 const available=new Map(B.providers.map(r=>[r.module,{source:pair(r.source),object:pair(r.object)}]));
 const sourceHashes=Object.fromEntries(C.original_scope.targets.map(t=>[t.module,t.source_sha256])),acceptedBy=new Map(C.original_accepted_records.map(r=>[r.module,r]));
 let stages=0,full=0;
 for(const p of C.providers){
  const m=p.module,u=current.get(m),record=JSON.parse(I.members[m+"/accepted_record"].text),output=D.providers[m];
  ck("exact accepted source/object/type "+m,eq(record,p.accepted_record)&&eq(record,acceptedBy.get(m))&&eq(D.accepted_records.find(x=>x.module===m),record)&&eq(D.full_public_types[m],p.full_type)&&eq(record.endpoints,p.endpoints)&&record.explicit_imported_types===p.endpoints.length&&eq(output.source,pair(p.source))&&eq(output.object,pair(p.object))&&eq(output.source,pair(u.source))&&eq(output.object,pair(u.object)));
  ck("standalone authority without key "+m,u.accepted_key===null&&u.trace===null&&u.restoration==="received_native8_three"&&u.acceptance_kind==="ORIGINAL_STANDALONE_ACCEPTANCE_RECEIVED_GIT"&&record.trace===null&&record.canonical_replay_key===null&&record.canonical_verifier_invoked===false&&record.ledger_written===false&&D.canonical_keys[m]===null);
  ck("actual current direct imports "+m,eq(output.imports,p.imports)&&eq(u.imports,p.imports)&&eq(I.members[m+"/source"].text.split("\n").filter(s=>s.trim().startsWith("import ")).map(s=>s.trim().slice(7)),p.imports)&&p.imports.every(dep=>available.has(dep)&&eq(available.get(dep),p.direct_dependency_pins[dep])));
  full+=p.endpoints.length;
  const before=Object.fromEntries(C.original_scope.targets.map((t,i)=>[t.module,i<p.original_target_index-1&&acceptedBy.has(t.module)?acceptedBy.get(t.module).object:null])),after={...before,[m]:p.object};
  for(const kind of ["compile","replay","audit"]){
   stages++;const raw=I.members[m+"/"+kind+"_receipt"].text,s=JSON.parse(raw),receipt=record.stage_receipts.find(r=>r.name===String(p.original_target_index).padStart(2,"0")+"-"+kind),saved=p.saved_stage_records.filter(r=>r.kind===kind),modulePath=m.replaceAll(".","/");
   const command=kind==="compile"?[ctx.toolchain.lean.path,...C.runtime.flags,"-o",modulePath+".olean",modulePath+".lean"]:kind==="replay"?[ctx.toolchain.checker.path,"-v",m]:[ctx.toolchain.lean.path,...C.runtime.flags,"ImportedAudit"+p.original_target_index+".lean"];
   ck("exact corrected archived receipt "+m+" "+kind,!Object.hasOwn(s,"name")&&saved.length===1&&eq(s,saved[0])&&receipt?.status==="PASS"&&receipt.sha256===H(raw).sha256&&s.module===m&&s.kind===kind&&s.status==="PASS"&&s.returncode===0&&s.failure===null&&s.warning_seen===false&&s.timed_out===false&&s.interrupted===false);
   ck("whole same-object source map "+m+" "+kind,eq(s.source_hashes_before,sourceHashes)&&eq(s.source_hashes_after,sourceHashes)&&eq(s.object_hashes_before,kind==="compile"?before:after)&&eq(s.object_hashes_after,after)&&eq(s.direct_dependency_bindings,Object.fromEntries(p.imports.map(dep=>[dep,available.get(dep).object]))));
   ck("official bounded stage "+m+" "+kind,eq(s.command,command)&&s.cwd===C.runtime.context_path&&s.dependency_context_sha256===C.dependency_context_sha256&&s.address_space_limit_bytes===8589934592&&s.cpu_affinity.length===1&&s.environment.LEAN_NUM_THREADS==="1"&&s.environment.KERNEL_REPLAY_JOBS==="1"&&s.environment.KERNEL_REPLAY_BATCH_SIZE==="1"&&Number.isFinite(s.elapsed_seconds)&&s.elapsed_seconds>=0&&s.elapsed_seconds<=1200&&Number.isFinite(s.aggregate_wall_seconds)&&s.aggregate_wall_seconds<=1200);
  }
  available.set(m,{source:pair(u.source),object:pair(u.object)});
 }
 ck("four endpoints nine receipts117 context",full===4&&stages===9&&available.size===117&&eq([...available.keys()],U.order));
 const clauses=[
 ["base phase enforced",'base_result["status"] == "VERIFIED" and base_result["provider_count"] == 114'],
 ["base count enforced",'base_result["source_object_files"] == 228'],
 ["base pair equality",'row[role] == pair_pin(by[module][role])'],
 ["full old row equality",'all(complete_by[module] == row for module, row in by.items())'],
 ["exact role whitelist",'set(origins) == expected_keys and len(origins) == member_count'],
 ["duplicate member rejection",'name in wanted and name not in members'],
 ["complete member hash",'pins(raw) == {field: origin[field] for field in'],
 ["literal validator call",'validator.validate_original_members(case, members)'],
 ["validator result equality",'output == descriptor["providers"] and list(output) == list(modules)'],
 ["topological direct dependency",'dep in available'],
 ["actual dependency bytes",'pair_pin(pins(path.read_bytes())) == available[dep][role]'],
 ["no overwritten target",'not path.exists() and not path.is_symlink()'],
 ["exclusive new write",'with path.open("xb") as handle'],
 ["destination symlink rejection",'not any(parent.is_symlink() for parent in path.parents)'],
 ["immutable output files",'path.chmod(0o444)'],
 ["whole installed readback",'pair_pin(pins(path.read_bytes())) == output[module][role]'],
 ["final exact selected count",'len(restored) == 3 and selected_members == 24'],
 ["complete available117",'set(available) == set(complete_by) and len(available) == 117'],
 ["no trace or ledger",'not list(context.rglob("*.trace")) and not list(context.rglob("kernel-replay-ok.json"))'],
 ["result explicit added six",'"source_object_files": 6'],
 ["result pending controller merge",'"status": "VERIFIED_RECEIVED_NATIVE8_THREE_DATA_ONLY"']
 ];
 for(const [name,text]of clauses)ck(name,S.includes(text));
 ck("no external process or network API",!/(^|\n)(?:import|from) [^\n]*(?:subprocess|requests|urllib|socket)\b/.test(S)&&!/\b(?:subprocess|requests|urllib|socket)\s*[.(]/.test(S));
 ck("ordinary review only",Object.values(R.boundary).every(n=>n===0));
 return {schema:"p196-native117-restoration-independent-checks-v1",status:rows.every(r=>r.passed)?"PASS":"FAIL",checks_passed:rows.filter(r=>r.passed).length,checks_failed:rows.filter(r=>!r.passed).length,checks:rows,qualification:"Current source/metadata inspection only. Whole author132 is separate. No Python, Lean, native, accepted-proof replay, original request, opaque body, workflow or ref action. Controller integration is still pending."};
}
