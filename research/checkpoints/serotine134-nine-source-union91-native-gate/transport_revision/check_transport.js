function checkTransport(input,built,H,R){
 const checks=[],body=x=>typeof x==="string"?x:x.text,same=R.same,prefix=input.prefix;
 const test=(name,pass,detail=null)=>{checks.push({name,pass:!!pass,...(detail===null?{}:{detail})});};
 const old=input.before,now=built.files,m=JSON.parse(input.snapshot.manifest.text),addresses=input.read_addresses;
 const addressMap=new Map(addresses.entries.map(e=>[e.original_commit+"\0"+e.original_path,e]));
 const originalMap=Object.fromEntries(input.original_metadata.commits.map(c=>[c.sha,c]));
 const safe=s=>typeof s==="string"&&s.length>0&&!s.startsWith("/")&&!/[\\:\0\r\n]/.test(s)&&s.split("/").every(p=>p&&p!=="."&&p!==".."&&p!==".git");
 test("DATA snapshot is actual and manifest-origin-bound",input.snapshot.commit.sha===input.snapshot.manifest.commit);
 test("DATA snapshot follows actual linear publication",input.snapshot.commit.parents.length===1&&input.snapshot.commit.parents[0].sha==="216cae12a75c68292401e0ea8ac916cbae1f4aa9");
 test("Exact proposed manifest bytes were preserved",same(H(input.snapshot.manifest.text),{bytes:input.snapshot.manifest.bytes,sha256:input.snapshot.manifest.sha256,git_blob:input.snapshot.manifest.git_blob}));
 test("153 exact addresses, 28 original records",m.entries.length===153&&Object.keys(m.original_api_commits).length===28&&addressMap.size===153);
 test("Original source core is the reviewed c822",input.baseline_source_core==="c82286b6b691a2093f6d7350ce3b211e57945fd2"&&input.original_metadata.source_core===input.baseline_source_core);
 test("Actual data snapshot leaves self commit external",m.snapshot_commit===null&&built.binding.snapshot_commit===input.snapshot.commit.sha);
 for(const [sha,rec] of Object.entries(m.original_api_commits)){
  test("Whole original API commit "+sha,same(rec,originalMap[sha])&&rec.sha===sha);
 }
 for(const e of m.entries){
  const key=e.original_commit+"\0"+e.original_path,a=addressMap.get(key);
  test("Exact address and caller pins "+key,!!a&&same(e.expected,Object.fromEntries(["bytes","sha256","git_blob_sha1","mode","type"].map(k=>[k,a[k]])))&&same(e.read_roles,a.read_roles)&&e.content_kind===a.content_kind);
  let t=m.original_api_commits[e.original_commit]?.tree?.sha,ok=t===e.original_root_tree&&safe(e.original_path)&&e.original_path_chain.length===e.original_path.split("/").length;
  e.original_path_chain.forEach((p,i)=>{
   ok=ok&&p.parent_tree_sha===t&&p.path===e.original_path.split("/")[i]&&p.mode===(i+1===e.original_path_chain.length?"100644":"040000")&&p.type===(i+1===e.original_path_chain.length?"blob":"tree");
   t=p.sha;
  });
  ok=ok&&t===e.expected.git_blob_sha1&&e.original_leaf.size===e.expected.bytes&&e.original_leaf.sha===t&&e.cache_path===m.cache_prefix+"/"+e.original_commit+"/"+e.original_path;
  test("Complete original path and exact cache map "+key,ok);
 }
 test("14 opaque entries remain metadata-only",m.entries.filter(e=>e.content_kind==="opaque_binary").length===14&&m.preservation.binary_payload_reads===0&&m.preservation.log_payload_reads===0);
 test("No extra original API metadata",same(Object.keys(m.original_api_commits).sort(),addresses.origin_commits));
 const fileNames=["prepare_nine_union91_gate.py","restore_original_members.py","restore_union91.py"];
 const expectedChanged={
  "prepare_nine_union91_gate.py":["review_bytes","bind_control_review","preflight","union_module","prepare"],
  "restore_original_members.py":["bound_origin"],
  "restore_union91.py":["git_member","restore_received"]
 };
 const removed={"prepare_nine_union91_gate.py":[],"restore_original_members.py":["fetch_commit"],"restore_union91.py":["ensure_commit"]};
 const added={"prepare_nine_union91_gate.py":["origin_cache"],"restore_original_members.py":["verify_origin_commit"],"restore_union91.py":["verify_origin_commit"]};
 for(const file of fileNames){
  let restored=now[file];
  for(const frame of built.frames.filter(x=>x.file===file).slice().reverse()){
   const count=restored.split(frame.after).length-1;
   test("Inverse frame "+file+" "+frame.label,frame.after.length>0&&count===frame.count);
   if(frame.after.length&&count===frame.count)restored=restored.split(frame.after).join(frame.before);
  }
  test("Complete whole-file inverse "+file,restored===body(old[file]));
  const ob=R.blocks(body(old[file])).list,nb=R.blocks(now[file]).list,om=new Map(ob.map(x=>[x.name,x.body])),nm=new Map(nb.map(x=>[x.name,x.body]));
  test("Exact renamed/new callable set "+file,same(ob.filter(x=>!nm.has(x.name)).map(x=>x.name),removed[file])&&same(nb.filter(x=>!om.has(x.name)).map(x=>x.name),added[file]));
  const changed=ob.filter(x=>nm.has(x.name)&&nm.get(x.name)!==x.body).map(x=>x.name);
  test("Exact changed old callable set "+file,same(changed,expectedChanged[file]));
  for(const b of ob.filter(x=>nm.has(x.name)&&!expectedChanged[file].includes(x.name)))test("Unchanged whole callable "+file+" "+b.name,b.body===nm.get(b.name));
 }
 const ctl=now["prepare_nine_union91_gate.py"],legacy=now["restore_original_members.py"],union=now["restore_union91.py"],adapter=now["git_origin_cache.py"];
 const find=(file,name)=>R.blocks(file).list.find(x=>x.name===name)?.body;
 test("Entire native stage class unchanged",find(ctl,"NativeGate")===find(body(old["prepare_nine_union91_gate.py"]),"NativeGate"));
 test("Repaired self-manifest restoration unchanged",find(union,"restore_carrier")===find(body(old["restore_union91.py"]),"restore_carrier"));
 test("Foundation restoration unchanged",find(ctl,"restore_original_imports")===find(body(old["prepare_nine_union91_gate.py"]),"restore_original_imports"));
 test("Original provider loader unchanged",find(ctl,"provider_module")===find(body(old["prepare_nine_union91_gate.py"]),"provider_module"));
 for(const name of ["FLAGS","CAP","BUDGET","BRANCH","WORKFLOW","TARGET_DESCRIPTOR_SHA"]){
  const re=new RegExp("^"+name+"=.*$","m");test("Unchanged native constant "+name,ctl.match(re)?.[0]===body(old["prepare_nine_union91_gate.py"]).match(re)?.[0]);
 }
 test("No historical source/review commits in fetch set",!ctl.includes('commits.update(t[role+"_origin_commit"]')&&!ctl.includes('commits.update(pin["commit"] for pin in reviews)'));
 test("Current source, activation and control commits remain Git-bound",ctl.includes('commits={scope["source_commit"],scope["activation_base"]}')&&ctl.includes('commits.update(pin["commit"] for _,pin in control_reviews)'));
 test("Historical review mode is explicit",ctl.includes('review_bytes(target["original_source_review"],historical=True)')&&find(ctl,"bind_control_review").includes("raw=review_bytes(pin)"));
 test("Source and audit retain full byte comparison",ctl.includes('assert cache.read(origin,target[role+"_bytes"])==path.read_bytes()'));
 test("Legacy local file equality retained",find(legacy,"bound_origin").includes("assert data==path.read_bytes()")&&find(legacy,"bound_origin").includes('check(path,binding["sha256"],binding["bytes"])'));
 test("Receiver tree still equals original authoritative tree",find(union,"restore_received").includes('require(tree == carrier["tree"], "Original receiver API data tree differs")'));
 test("Union member cap and complete original pins retained",find(union,"git_member").includes('0 <= origin["bytes"] <= maximum')&&find(union,"git_member").includes('ORIGIN_CACHE.read(origin, maximum, reads)')&&find(union,"git_member").includes('pins(data) == {k: origin[k]'));
 test("No network fetch in historical restorers or reader",![legacy,union,adapter].some(s=>s.includes('"fetch"')));
 test("Cache supplied explicitly to both restorers",find(ctl,"prepare").includes("adapter.ORIGIN_CACHE=origin_cache()")&&find(ctl,"union_module").includes("module.ORIGIN_CACHE=origin_cache()"));
 for(const literal of [
  'Duplicate JSON key in origin-cache evidence','Duplicate original read address','Unmapped historical read address',
  'Caller pins differ from the exact mapped original leaf','Pinned historical member exceeds its unchanged caller cap',
  'Complete cached bytes differ from the original pins','Published cache address set differs',
  'Original API path chain is disconnected','Original API leaf differs','Published cache tree path is disconnected',
  'Current published cache tree differs from the actual snapshot','Current cache Git leaf differs from the original API leaf',
  'snapshot_metadata["sha"] == self.snapshot_commit','item["parent_tree_sha"] == tree',
  'target = "HEAD:" + entry["cache_path"]','historical_local_git_existence_claimed": False'
 ])test("Reader guard "+literal,adapter.includes(literal));
 test("Generic reader leaves parsing to existing consumers",!find(adapter,"ApiOriginCache").includes('data.decode("utf-8")'));
 const oldScope=JSON.parse(body(old["scope.json"])),drop=s=>Object.fromEntries(Object.entries(s).filter(([k])=>!["status","source_commit","activation_base","root_control_review","independent_control_review"].includes(k)));
 test("Scope outside five freeze fields unchanged",same(drop(oldScope),drop(built.scope)));
 test("Inactive scope and null execution bindings",built.scope.status==="PREPARED_INACTIVE"&&["source_commit","activation_base","root_control_review","independent_control_review"].every(k=>built.scope[k]===null));
 test("Nine target records and complete original identities unchanged",same(built.scope.targets,oldScope.targets)&&built.scope.targets.length===9);
 test("9/9/91/27 and old6/111 preserved",built.scope.new_module_count===9&&built.scope.new_endpoint_count===9&&built.scope.old_module_count===91&&built.scope.new_native_stages===27&&built.scope.legacy_module_count===6&&built.scope.legacy_graft_count===111);
 test("No target or workflow file written",!Object.keys(now).some(p=>p.startsWith("sources/")||p.startsWith("reviews/")||p.endsWith(".yml")||p.endsWith(".yml.txt")));
 const roles=built.contract.roles,baseRoles=input.contract.roles;
 test("Exactly 20 current roles",Object.keys(roles).length===20);
 for(const [role,p] of Object.entries(roles)){
  const name=p.path.slice(prefix.length+1),text=Object.hasOwn(now,name)?now[name]:body(old[name]);
  test("Current role complete pin "+role,p.path.startsWith(prefix+"/")&&same(H(text),{bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob}));
  if(!["controller","additional_original_restorer","union_restorer","origin_cache_adapter","origin_cache_binding","origin_cache_manifest"].includes(role))test("Unchanged historical role "+role,same(p,baseRoles[role]));
 }
 test("Fresh distinct controls required",built.contract.controls_required.join(",")==="root,independent"&&built.contract.distinct_reviewer_strings_required===true&&built.contract.current_approval===false&&built.contract.reviewed_commit===null);
 test("Source and runtime authors excluded from independent role",built.contract.review_requirements.some(x=>x.includes("DATA author R134 and runtime author Incoming")));
 test("20-role pin map matches controller",Object.values(roles).every(p=>ctl.includes('"'+p.path.slice(prefix.length+1)+'"')));
 const ipp=JSON.parse(/^INPUT_PINS=(\{[\s\S]*?\n\})\nCONTROL_PATHS=/m.exec(ctl)[1]);
 for(const name of ["restore_original_members.py","restore_union91.py","git_origin_cache.py","ORIGIN_CACHE_BINDING.json","GIT_ORIGIN_CACHE_MANIFEST.json"]){
  const p=H(now[name]);test("Embedded exact executable input "+name,ipp[name].bytes===p.bytes&&ipp[name].sha256===p.sha256&&(!ipp[name].git_blob||ipp[name].git_blob===p.git_blob));
 }
 test("Actual immutable manifest copy unchanged",now["GIT_ORIGIN_CACHE_MANIFEST.json"]===input.snapshot.manifest.text);
 test("No original endpoint or proof process",input.operations.original_endpoint_requests===0&&input.operations.binary_payload_reads===0&&input.operations.log_payload_reads===0&&input.operations.native_processes===0&&input.operations.ref_mutations===0);
 const errors=checks.filter(x=>!x.pass);
 return{schema:"p196-origin-cache-runtime-author-checks-v1",status:errors.length?"BLOCKED":"STATIC_PASS_NATIVE_PENDING",
  checks_passed:checks.length-errors.length,checks_failed:errors.length,blockers:errors.map(x=>x.name),checks,
  execution:{javascript_reproduction:true,python_runtime:false,lean:false,original_endpoint_requests:0,binary_payload_reads:0,log_payload_reads:0,ref_actions:0},
  qualification:"Static author construction checks only. Actual DATA publication is bound; independent current runtime controls and native execution remain pending."};
}
