
function reviewCurrent(input,H) {
 const checks=[];
 const check=(name,ok,detail)=>checks.push({name,passed:!!ok,...(detail===undefined?{}:{detail})});
 const equal=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const parse=s=>JSON.parse(s);
 const canonical=v=>JSON.stringify((function sort(x){if(Array.isArray(x))return x.map(sort);if(x&&typeof x==="object")return Object.fromEntries(Object.keys(x).sort().map(k=>[k,sort(x[k])]));return x;})(v)).replace(/[\u007f-\uffff]/g,c=>"\\u"+c.charCodeAt(0).toString(16).padStart(4,"0"));
 const once=(s,a,b)=>{if(s.split(a).length!==2)throw Error("Expected one complete replacement frame");return s.replace(a,b);};
 const old=input.baseline_runtime, now=input.current_runtime;
 const oldScope=parse(input.baseline_scope), scope=parse(input.current_scope), contract=parse(now["CONTROL_REVIEW_CONTRACT.json"]);
 const oldManifest=parse(old["GIT_ORIGIN_CACHE_MANIFEST.json"]), manifest=parse(now["GIT_ORIGIN_CACHE_MANIFEST.json"]), binding=parse(now["ORIGIN_CACHE_BINDING.json"]);
 const oldReport=parse(input.baseline_control_report);
 check("actual core is the sole child of actual DATA snapshot",input.core.parents.length===1&&input.core.parents[0].sha===input.data.sha);
 check("actual DATA is sole child of four-source genuine final",input.data.parents.length===1&&input.data.parents[0].sha===input.genuine_final.sha);
 check("new scope equals independently derived four-source update",equal(scope,input.expected_scope));
 check("all inactive identity freezes remain null",scope.status==="PREPARED_INACTIVE"&&["source_commit","activation_base","root_control_review","independent_control_review"].every(k=>scope[k]===null));
 check("scope retains fixed nine modules, nine endpoints, 91 old providers and 27 stages",scope.targets.length===9&&scope.new_module_count===9&&scope.new_endpoint_count===9&&scope.old_module_count===91&&scope.new_native_stages===27);
 const oldDescriptor=H(canonical(oldScope.targets)).sha256,newDescriptor=H(canonical(scope.targets)).sha256;
 check("old descriptor reproduced from complete old scope",oldDescriptor===oldReport.target_descriptor_sha256);
 check("current descriptor reproduced independently",newDescriptor===input.expected_descriptor&&newDescriptor===contract.target_descriptor_sha256);
 const pinFrame=s=>{const m=s.match(/INPUT_PINS=(\{[\s\S]*?\n\})\n/);if(!m)throw Error("No complete INPUT_PINS frame");return m[1];};
 const a=pinFrame(old["prepare_nine_union91_gate.py"]),b=pinFrame(now["prepare_nine_union91_gate.py"]),pins=parse(a),newPins=parse(b);
 const wanted=JSON.parse(JSON.stringify(pins));
 for(const n of ["git_origin_cache.py","ORIGIN_CACHE_BINDING.json","GIT_ORIGIN_CACHE_MANIFEST.json"])wanted[n]=H(now[n]);
 check("exact three cache pin rows update",equal(wanted,newPins));
 let expectedController=once(old["prepare_nine_union91_gate.py"],'TARGET_DESCRIPTOR_SHA="'+oldDescriptor+'"','TARGET_DESCRIPTOR_SHA="'+newDescriptor+'"');
 expectedController=once(expectedController,"INPUT_PINS="+a+"\n","INPUT_PINS="+b+"\n");
 check("entire controller is unchanged outside two complete global frames",expectedController===now["prepare_nine_union91_gate.py"]);
 const expectedReader=once(old["git_origin_cache.py"],"ADDRESS_COUNT, ORIGIN_COUNT, OPAQUE_COUNT = 153, 28, 14","ADDRESS_COUNT, ORIGIN_COUNT, OPAQUE_COUNT = 153, 26, 14");
 check("entire cache reader changes only API-origin count 28 to 26",expectedReader===now["git_origin_cache.py"]);
 for(const n of ["restore_original_members.py","restore_union91.py"])check("entire unchanged restoration file "+n,now[n]===old[n]);
 const changedRoleNames=new Set(["controller","origin_cache_adapter","origin_cache_binding","origin_cache_manifest"]);
 check("contract retains all 20 role names",Object.keys(contract.roles).length===20&&Object.keys(contract.roles).every(k=>oldReport[k]));
 for(const [name,pin] of Object.entries(contract.roles)){
   const observed=input.role_actual.find(x=>x.role===name)?.actual;
   check("actual core role "+name,observed?.sha===pin.git_blob&&observed?.size===pin.bytes&&observed?.mode==="100644"&&observed?.type==="blob");
   if(!changedRoleNames.has(name))check("previously reviewed complete role preserved "+name,equal(pin,oldReport[name]));
 }
 const roleNames={"prepare_nine_union91_gate.py":"controller","git_origin_cache.py":"origin_cache_adapter","ORIGIN_CACHE_BINDING.json":"origin_cache_binding","GIT_ORIGIN_CACHE_MANIFEST.json":"origin_cache_manifest"};
 for(const [file,role] of Object.entries(roleNames)){const pin=H(now[file]),q=contract.roles[role];check("complete current changed role text "+role,pin.bytes===q.bytes&&pin.sha256===q.sha256&&pin.git_blob===q.git_blob);}
 const changedIndexes=new Set([0,1,3,4]),oldKeys=new Set();
 for(let i=0;i<scope.targets.length;i++){
   const t=scope.targets[i],p=oldScope.targets[i];
   const auditFields=Object.keys(p).filter(k=>k.startsWith("audit"));
   check("literal original audit authority and guards "+t.module,auditFields.every(k=>equal(p[k],t[k])));
   if(!changedIndexes.has(i))check("entire unchanged source and genuine packet "+t.module,equal(p,t));
   else{
     oldKeys.add(p.source_origin_commit+":"+p.source_origin_path);
     oldKeys.add(p.original_source_review.commit+":"+p.original_source_review.path);
     const edit=input.repairs.find(x=>x.index===i), r=input.reviews[t.module.split(".").at(-1)],sp=H(edit.after),rp=H(r);
     check("exact one-underscore private binder delta "+t.module,edit.after===once(edit.before,edit.private_block,edit.private_block_after)&&edit.private_block_after===once(edit.private_block,"(ha : a ≤ 1)","(_ha : a ≤ 1)"));
     check("complete revised source pin "+t.module,sp.bytes===t.source_bytes&&sp.sha256===t.source_sha256&&sp.git_blob===t.source_git_blob);
     check("complete genuine report pin "+t.module,rp.bytes===t.original_source_review.bytes&&rp.sha256===t.original_source_review.sha256&&rp.git_blob===t.original_source_review.git_blob);
     const review=parse(r);
     check("current genuine source identity and source-only status "+t.module,review.reviewed_commit===input.source.sha&&review.source.git_blob===sp.git_blob&&review.checks_failed===0&&review.blockers.length===0&&review.native_acceptance===false);
     check("repaired source remains the exact approved source origin "+t.module,t.source_origin_commit===input.source.sha&&t.original_source_review.commit===input.genuine.sha);
   }
 }
 for(const row of input.target_actual){const p=row.actual;check("actual current "+row.kind+" "+row.module,p?.sha===row.expected.sha&&p?.size===row.expected.bytes&&p?.mode==="100644"&&p?.type==="blob");}
 const key=e=>e.original_commit+":"+e.original_path;
 const before=new Map(oldManifest.entries.map(e=>[key(e),e])),after=new Map(manifest.entries.map(e=>[key(e),e]));
 check("exact address counts and uniqueness",before.size===153&&after.size===153&&manifest.entries.length===153);
 const removed=[...before.keys()].filter(k=>!after.has(k)),added=[...after.keys()].filter(k=>!before.has(k));
 check("only eight exact superseded source/review addresses removed",removed.length===8&&removed.every(k=>oldKeys.has(k)));
 const retained=[...before.keys()].filter(k=>after.has(k));
 check("145 complete prior address records remain literal",retained.length===145&&retained.every(k=>equal(before.get(k),after.get(k))));
 const wantedNew=scope.targets.filter((_,i)=>changedIndexes.has(i)).flatMap(t=>[
  {commit:t.source_origin_commit,path:t.source_origin_path,bytes:t.source_bytes,sha256:t.source_sha256,git_blob:t.source_git_blob},
  {commit:t.original_source_review.commit,path:t.original_source_review.path,bytes:t.original_source_review.bytes,sha256:t.original_source_review.sha256,git_blob:t.original_source_review.git_blob}]);
 check("exact eight approved additions and pins",added.length===8&&wantedNew.every(p=>{const e=after.get(p.commit+":"+p.path);return e&&e.expected.bytes===p.bytes&&e.expected.sha256===p.sha256&&e.expected.git_blob_sha1===p.git_blob;}));
 check("all 14 opaque addresses remain unchanged",manifest.entries.filter(e=>e.content_kind!=="utf8").length===14&&manifest.entries.filter(e=>e.content_kind!=="utf8").every(e=>equal(e,before.get(key(e)))));
 const currentOrigins=Object.keys(manifest.original_api_commits),retainedOrigins=currentOrigins.filter(k=>oldManifest.original_api_commits[k]);
 check("26 actual API origins with exact 24 retained records",currentOrigins.length===26&&retainedOrigins.length===24&&retainedOrigins.every(k=>equal(manifest.original_api_commits[k],oldManifest.original_api_commits[k])));
 check("two current actual API records authenticate source and genuine commits",equal(manifest.original_api_commits[input.source.sha],input.source)&&equal(manifest.original_api_commits[input.genuine.sha],input.genuine));
 check("DATA manifest byte-for-byte matches runtime manifest",input.data_manifest===now["GIT_ORIGIN_CACHE_MANIFEST.json"]);
 check("actual DATA snapshot and runtime cache subtrees match",input.data_cache.leaf.sha===binding.snapshot_cache_tree&&input.core_cache.leaf.sha===binding.snapshot_cache_tree&&binding.snapshot_commit===input.data.sha&&binding.snapshot_tree===input.data.tree.sha);
 check("153 actual cache leaves supplied exactly once",input.cache_actual.length===153&&new Set(input.cache_actual.map(x=>x.cache_path)).size===153);
 for(const row of input.cache_actual){const e=after.get(row.original_commit+":"+row.original_path),p=row.actual.leaf;check("actual cache leaf "+row.original_commit+":"+row.original_path,!!e&&e.cache_path===row.cache_path&&p.sha===e.expected.git_blob_sha1&&p.size===e.expected.bytes&&p.mode===e.expected.mode&&p.type===e.expected.type);}
 check("manifest identity and exact read-only limits",binding.original_address_count===153&&binding.original_api_commit_count===26&&binding.historical_git_fetches===0&&binding.original_endpoint_requests===0&&binding.opaque_payloads_read_during_preparation===0);
 check("strict compile, official replay, audit, guards and resources retained by complete controller equality",expectedController===now["prepare_nine_union91_gate.py"]);
 check("earlier native failure remains zero accepted modules",input.prior_outcome.accepted_modules===0&&input.prior_outcome.original_and_parser_closed===true);
 check("root source authorship is disclosed; current runtime reviewer is independent of runtime author",input.disclosure.root_authored_four_private_binder_edits===true&&input.disclosure.runtime_author==="Incoming"&&input.disclosure.source_reviewer==="R134"&&input.disclosure.current_root_control_is_source_only===true);
 return {schema:"p196-nine-current-binder-root-delta-checks-v1",checks_passed:checks.filter(x=>x.passed).length,checks_failed:checks.filter(x=>!x.passed).length,checks,historical_control_checks_not_reexecuted:oldReport.checks_passed,current_native_execution:false,original_terminal_requests:0,original_parser_invocations:0,opaque_payload_reads:0};
}
