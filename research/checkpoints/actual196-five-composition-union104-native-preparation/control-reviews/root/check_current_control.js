function checkFive104(I,H){
 const checks=[];const T=(n,b)=>checks.push({name:n,pass:!!b}),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const pin=(s,p)=>{const g=H(s);return g.bytes===p.bytes&&g.sha256===p.sha256&&g.git_blob===(p.git_blob??p.git_blob_sha1);};
 const J=p=>JSON.parse(I.files[p]);const prefix=I.prefix;
 const block=(s,n)=>{const m=new RegExp("^(?:def|class) "+n+"[(:]","m").exec(s);if(!m)throw Error(n);const start=m.index,next=/\n(?:def|class) /.exec(s.slice(start+1));return s.slice(start,next?start+1+next.index+1:s.length);};
 const method=(s,n)=>{const m=new RegExp("^    def "+n+"\\(","m").exec(s);if(!m)throw Error(n);const start=m.index,next=/\n    def /.exec(s.slice(start+1));return s.slice(start,next?start+1+next.index+1:s.length);};
 const canonical=o=>o===null||typeof o!=="object"?JSON.stringify(o):Array.isArray(o)?"["+o.map(canonical).join(",")+"]":"{"+Object.keys(o).sort().map(k=>JSON.stringify(k)+":"+canonical(o[k])).join(",")+"}";
 const pythonCanonical=o=>canonical(o).replace(/[\u007f-\uffff]/g,c=>"\\u"+c.charCodeAt(0).toString(16).padStart(4,"0"));
 const contract=I.contract,scope=J("scope.json"),cur=I.files["prepare_five_union104_gate.py"],delta=J("CONTROL_DELTA.json"),fb=J("FUNCTION_BINDINGS.json");
 T("bound actual executable core",contract.reviewed_commit===I.core.sha&&I.core.sha==="fee4c03eaaafd5f37adf4ff46402364a8a9239e5");
 T("core sole actual installer parent",same(I.core.parents.map(p=>p.sha),["acb08a8a36940899135e8f66fccd785ab2c27649"]));
 T("exact fixed module endpoint stage provider counts",scope.new_module_count===5&&scope.new_endpoint_count===8&&scope.new_native_stages===15&&scope.old_module_count===104&&scope.provider_union_count===104);
 T("exact legacy6 and111",scope.legacy_module_count===6&&scope.legacy_graft_count===111);
 T("inactive scope identities",scope.status==="PREPARED_INACTIVE"&&["source_commit","activation_base","root_control_review","independent_control_review"].every(k=>scope[k]===null));
 T("fixed no old proof execution",["old_builds","old_replays","new_tool_builds","new_trace_files","new_ledger_entries"].every(k=>scope[k]===0)&&scope.canonical_verifier_invoked===false);
 T("five complete target descriptor",H(pythonCanonical(scope.targets)).sha256===contract.target_descriptor_sha256);
 const leaves=new Map(I.tree.tree.map(x=>[prefix+"/"+x.path,x]));
 T("complete actual subtree metadata",I.tree.truncated===false&&I.tree.sha===I.preparation_tree);
 for(const [role,p] of Object.entries(contract.roles)){
  const local=p.path.slice(prefix.length+1),leaf=leaves.get(p.path);
  T("current role full bytes "+role,pin(I.files[local],p));
  T("current role actual leaf "+role,leaf?.sha===p.git_blob&&leaf.size===p.bytes&&leaf.mode==="100644");
 }
 T("exact34 reviewed roles",Object.keys(contract.roles).length===34);
 for(const p of I.baseline_paths)T("baseline actual original path "+p.role,p.leaf.sha===delta.baseline[p.role].git_blob&&p.commit===delta.baseline_origin.commit);
 const base={controller:I.files["baseline-runtime/prepare_six_union94_gate.py"],reader:I.files["baseline-runtime/git_origin_cache.py"],workflow:I.files["baseline-runtime/workflow.yml.txt"]};
 const current={controller:cur,reader:I.files["git_origin_cache.py"],workflow:I.files["research-serotine95-five-composition-union104.yml.txt"]};
 for(const role of Object.keys(base)){T("whole baseline pin "+role,pin(base[role],delta.baseline[role]));T("whole current pin "+role,pin(current[role],delta.current[role]));}
 const reversed={...current};
 for(let n=delta.frames.length-1;n>=0;n--){
  const f=delta.frames[n],section=f.callable?block(reversed[f.file],f.callable):reversed[f.file],count=section.split(f.after).length-1;
  T("unique reverse frame "+n+" "+f.label,count===1);
  if(count!==1)throw Error("Ambiguous frame "+n);
  const changed=section.replace(f.after,f.before);reversed[f.file]=f.callable?reversed[f.file].replace(section,changed):changed;
 }
 T("exact51 frames",delta.frames.length===51);
 for(const role of Object.keys(base))T("complete inverse "+role,reversed[role]===base[role]);
 for(const f of fb.functions){
  const before=block(base.controller,f.name),after=block(cur,f.name);
  T("whole current and baseline callable "+f.name,pin(before,f.before)&&pin(after,f.after));
  T("literal or disclosed changed callable "+f.name,(before!==after)===f.changed&&f.literal_unchanged===!f.changed);
 }
 const oldClass=block(base.controller,"NativeGate"),newClass=block(cur,"NativeGate");
 for(const f of fb.native_gate_methods){
  const before=method(oldClass,f.name),after=method(newClass,f.name);
  T("exact native method binding "+f.name,pin(before,f.before)&&pin(after,f.after)&&(before!==after)===f.changed);
 }
 T("native strict stage literally unchanged",method(oldClass,"stage")===method(newClass,"stage")&&H(method(newClass,"stage")).bytes===5290);
 T("native strict compile flags",cur.includes('FLAGS=["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"]'));
 T("fixed resources and axiom policy",cur.includes('CAP=8*1024**3')&&cur.includes('BUDGET=1200')&&cur.includes('ALLOWED={"propext","Classical.choice","Quot.sound"}'));
 const pre=block(cur,"preflight"),prep=block(cur,"prepare");
 T("two distinct current controls",pre.includes("len(reviewers)==len(set(reviewers))==2"));
 T("reject all inconsistent source Git aliases",pre.includes('aliases=[entry[key] for key in ("git_blob","git_blob_sha1") if key in entry]')&&pre.includes('assert aliases and all(value==target[role+"_git_blob"] for value in aliases)'));
 T("no verification tree change",pre.includes('git("diff","--exit-code",base,"--","lean","tools")'));
 T("restoration exact94 then4 then6",prep.indexOf("old94_snapshot=canonical_json(old)")<prep.indexOf("existing4_result=existing4_module.restore")&&prep.indexOf("old98_snapshot=canonical_json(old)")<prep.indexOf("received6_result=received6_module.restore"));
 T("old94 and98 exact snapshots retained",prep.includes('canonical_json({m:old[m] for m in EXPECTED_PREVIOUS_MODULES})==old94_snapshot')&&prep.includes('canonical_json({m:old[m] for m in EXPECTED_INTERMEDIATE_MODULES})==old98_snapshot'));
 const u94=J("PROVIDER_UNION94.json"),u98=J("PROVIDER_UNION98.json"),u104=J("PROVIDER_UNION104.json"),project=J("PROJECT_CLOSURE.json");
 T("literal previously accepted94 union",I.files["PROVIDER_UNION94.json"]===I.prior94);
 T("literal94 prefix of98",same(u98.providers.slice(0,94),u94.providers)&&same(u98.order.slice(0,94),u94.order));
 T("complete98 and104 pair counts",u98.provider_count===98&&u98.source_object_files===196&&u104.provider_count===104&&u104.source_object_files===208);
 const by104=new Map(u104.providers.map(p=>[p.module,p]));
 T("unique104 and exact order",by104.size===104&&u104.providers.length===104&&same(u104.order,u104.providers.map(p=>p.module)));
 for(const p of u98.providers)T("preserved prior provider "+p.module,same(by104.get(p.module),p));
 T("new targets exclude accepted providers",scope.targets.every(t=>!by104.has(t.module)));
 T("unused174 and SevenSix excluded",!u104.order.some(m=>m.endsWith(".TenSeventeenFourIncomingProfile")||m.endsWith(".SevenSixElevenIncomingProfile")));
 const expectedNames=["ThreeTenFourteenAcceptedContinuations","ThreeTenFourteenClockCompleteContinuations","ThreeTenFourteenFiveNineContinuations","SixteenNineSmallClockCompleteProfile","ThreeTenFourteenFiveNineGrowthRefinement"];
 T("fixed exact five modules",same(scope.targets.map(t=>t.module.split(".").pop()),expectedNames));
 const seen=new Set();for(const node of [...project.old_modules,...project.new_modules]){
  const deps=node.imports.filter(d=>d.startsWith("P196."));
  T("actual DAG dependencies "+node.module,same(project.project_edges[node.module],deps)&&deps.every(d=>seen.has(d)));seen.add(node.module);
 }
 T("complete109-node graph",seen.size===109&&same(project.project_order,[...u104.order,...scope.targets.map(t=>t.module)]));
 let endpoints=0;
 for(const t of scope.targets){
  const S=I.files[t.source_path.slice(prefix.length+1)],A=I.files[t.audit_path.slice(prefix.length+1)],R=J(t.original_source_review.local_file);
  endpoints+=t.endpoints.length;
  for(const role of ["source","audit"]){
   const body=role==="source"?S:A,local=t[role+"_path"],leaf=leaves.get(local),r=R[role],p={bytes:t[role+"_bytes"],sha256:t[role+"_sha256"],git_blob:t[role+"_git_blob"]};
   T("full candidate body and actual leaf "+t.module+" "+role,pin(body,p)&&leaf.sha===p.git_blob&&leaf.size===p.bytes);
   const aliases=["git_blob","git_blob_sha1"].filter(k=>k in r).map(k=>r[k]);
   T("genuine role authority "+t.module+" "+role,r.commit===t[role+"_origin_commit"]&&r.path===t[role+"_origin_path"]&&r.bytes===p.bytes&&r.sha256===p.sha256&&aliases.length>0&&aliases.every(x=>x===p.git_blob));
  }
  T("existing genuine source review retained "+t.module,R.schema==="p196-independent-source-api-review-v1"&&R.status==="SOURCE_API_PASS_NATIVE_PENDING"&&R.reviewed_commit===t.source_origin_commit&&R.native_acceptance===false&&R.checks_failed===0&&same(R.endpoints,t.endpoints)&&R.full_expanded_audit_matches_public_type_byte_for_byte===true);
  const pub={};for(const m of S.matchAll(/^theorem ([A-Za-z0-9_]+)\b/gm))pub[t.module+"."+m[1]]=S.slice(m.index+m[0].length,S.indexOf(":=",m.index+m[0].length)).trim();
  const expanded={},examples=[...A.matchAll(/^example\b/gm)];for(let i=0;i<examples.length;i++)expanded[t.endpoints[i]]=A.slice(examples[i].index+examples[i][0].length,A.indexOf(":=",examples[i].index)).trim();
  T("all complete public and imported types "+t.module,examples.length===t.endpoints.length&&same(pub,R.full_public_types)&&same(expanded,R.full_expanded_types)&&same(pub,expanded));
  T("exact source import list "+t.module,same([...S.matchAll(/^import (.+)$/gm)].map(x=>x[1]),t.imports));
  const commands=[...S.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),resolved=commands.map(x=>x.includes(".")?x:t.module+"."+x);
  T("all resolved source and audit axiom commands "+t.module,same(resolved,t.endpoints)&&same([...A.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),t.endpoints));
 }
 T("all eight complete endpoints",endpoints===8);
 const cache=J("GIT_ORIGIN_CACHE_MANIFEST.json");
 T("cache fixed254 addresses31origins27opaque",cache.entries.length===254&&Object.keys(cache.original_api_commits).length===31&&cache.entries.filter(e=>e.content_kind!=="utf8").length===27);
 T("unique original cache addresses",new Set(cache.entries.map(e=>e.original_commit+":"+e.original_path)).size===254);
 for(const [sha,record] of Object.entries(cache.original_api_commits)){
  const actual=I.origin_commits[sha];
  T("original API commit identity "+sha,actual?.sha===sha&&actual.tree.sha===record.tree.sha&&same(actual.parents.map(x=>x.sha),record.parents.map(x=>x.sha)));
 }
 for(const e of cache.entries){
  const leaf=leaves.get(e.cache_path),expect=e.expected;
  T("opaque-preserving exact cache leaf "+e.original_commit+":"+e.original_path,leaf?.sha===(expect.git_blob??expect.git_blob_sha1)&&leaf?.size===expect.bytes&&leaf.mode==="100644"&&e.original_leaf.sha===leaf.sha);
 }
 const p4=J("EXTRA_EXISTING_GIT4_PLAN.json"),p6=J("EXTRA_RECEIVED_GIT6_PLAN.json");
 T("two exact data-only installer boundaries",p4.provider_count_before===94&&p4.provider_count_after===98&&p6.provider_count_before===98&&p6.provider_count_after===104);
 for(const [tag,P] of [["existing4",p4],["received6",p6]]){
  T("no original or proof work in "+tag,["original_endpoint_requests","accepted_proof_replays","native_processes","canonical_keys_created","trace_files_created","ref_mutations"].every(k=>P[k]===0));
  T("fixed installer limits "+tag,P.limits.max_object_bytes===4194304&&P.limits.max_metadata_bytes===1048576&&P.limits.max_total_bytes===(tag==="existing4"?8388608:16777216));
 }
 T("four distinct existing modules",same(p4.module_order,u98.order.slice(94))&&p4.providers.length===4);
 for(const p of p4.providers){
  T("complete existing accepted types and modes "+p.module,p.accepted_key===null&&p.accepted_record.status==="STANDALONE_ACCEPTED_MODULE"&&same(p.accepted_record.endpoints,p.full_type.endpoints)&&same(p.full_type.full_public_types,p.full_type.full_expanded_types));
  T("ten exact existing member roles "+p.module,Object.keys(p.members).length===10);
  for(const dep of p.imports)T("existing original/current direct pair "+p.module+" "+dep,["source","object"].every(role=>p.dependency_context.dependencies[dep][role].sha256===by104.get(dep)[role].sha256&&p.dependency_context.dependencies[dep][role].bytes===by104.get(dep)[role].bytes));
  T("three original PASS records retained "+p.module,p.saved_stage_records.length===3&&p.saved_stage_records.every(s=>s.status==="PASS"&&s.returncode===0&&s.failure===null&&s.warning_seen===false));
 }
 let members=0;for(const g of p6.groups){
  const c=J(g.case_file);members+=g.selected_member_count;
  T("literal received CASE "+g.case_id,pin(I.files[g.case_file],g.case_pin)&&canonical(c.original)===canonical(g.original)&&same(c.original_partition,g.original_partition)&&c.original_old_module_count===g.historical_context_provider_count);
  T("exact received context and members "+g.case_id,g.selected_member_count===3+7*g.module_order.length&&same(c.providers.map(p=>p.module),g.module_order));
  for(const p of c.providers)for(const dep of p.imports)T("received original/current direct pair "+p.module+" "+dep,["source","object"].every(role=>p.direct_dependency_pins[dep][role].sha256===by104.get(dep)[role].sha256&&p.direct_dependency_pins[dep][role].bytes===by104.get(dep)[role].bytes));
 }
 T("six received providers51 members",p6.module_order.length===6&&members===51);
 T("literal accepted-member validator",H(I.files["validate_received_originals.py"]).sha256==="782317c559491a5fa97397cc79f037e96d630809b496661c2a4e5eef309a8eeb");
 for(const name of ["restore_existing_git4.py","restore_received_git6.py"]){
  const source=I.files[name];T("no process network or ref operation "+name,!/^(?:import|from) .*(?:subprocess|urllib|requests|socket)/m.test(source)&&!/\b(?:subprocess|os\.system|Popen)\b/.test(source.replace(/"""[\s\S]*?"""/g,"")));
  T("whole source/object pin and overwrite guards "+name,source.includes('pins(data)')&&source.includes('path.open("xb")')&&source.includes("not path.is_symlink()"));
 }
 const wf=current.workflow;
 T("read-only workflow with preserved failure artifacts",wf.includes("contents: read")&&wf.includes("actions: read")&&wf.includes("cancel-in-progress: false")&&(wf.match(/if: always\(\)/g)||[]).length===4);
 T("workflow exact resource restrictions",wf.includes("ulimit -v 8388608")&&wf.includes("ulimit -t 1200")&&wf.includes('taskset -c "$R95_CPU" timeout --signal=TERM --kill-after=10s 1200')&&wf.includes('LEAN_NUM_THREADS: "1"'));
 const parser=J("PARSER_STATIC_INPUTS.json");
 T("parser exact104 object dictionary",Object.keys(parser.expectedOldObjects).length===104&&u104.providers.every(p=>same(parser.expectedOldObjects[p.module],{bytes:p.object.bytes,sha256:p.object.sha256})));
 T("parser exact eight full public types",parser.fullTypes.new_module_count===5&&parser.fullTypes.new_endpoint_count===8&&Object.keys(parser.fullTypes.modules).length===5);
 const failed=checks.filter(x=>!x.pass);
 return {schema:"p196-five104-root-independent-checks-v1",checks_passed:checks.length-failed.length,checks_failed:failed.length,checks,qualification:"Independent current-source and immutable-data checks in JavaScript. No Python, Lean, original-evidence parser, archive fetch, or accepted proof execution."};
}