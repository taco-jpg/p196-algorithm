function checkNextEightData(input,out,H,validateReview){
 const checks=[],add=(id,ok)=>checks.push({id,pass:!!ok}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),canon=x=>Array.isArray(x)?x.map(canon):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])])):x,same=(a,b)=>eq(canon(a),canon(b)),files=out.files,scope=out.scope;
 add("fixed eight module order",eq(scope.targets.map(t=>t.module),input.targets.map(t=>t.module)));
 add("fixed 8 / 11 / 24 / 114 / 122",scope.new_module_count===8&&scope.new_endpoint_count===11&&scope.new_native_stages===24&&scope.old_module_count===114&&out.project.project_order.length===122);
 add("scope inactive",scope.status==="PREPARED_INACTIVE"&&["source_commit","activation_base","root_control_review","independent_control_review"].every(k=>scope[k]===null));
 add("original and proof operations zero",["old_builds","old_replays","new_tool_builds","new_trace_files","new_ledger_entries","receiver_original_requests_in_this_gate"].every(k=>scope[k]===0));
 for(const[n,r]of Object.entries(input.baseline_copies))add("literal baseline "+n,files[n]===r.text);
 for(const[n,r]of Object.entries(input.literal_git1))add("literal received174 "+n,files[n]===r.text);
 const base=JSON.parse(input.baseline_copies["PROVIDER_UNION104.json"].text),current=JSON.parse(files["PROVIDER_UNION114.json"]);
 add("old104 complete row prefix",same(current.providers.slice(0,104),base.providers));
 add("old104 order prefix",eq(current.order.slice(0,104),base.order));
 add("exact additional ten",current.providers.length===114&&current.providers.slice(104).length===10);
 const declared=new Set(),order=[...out.project.old_modules,...out.project.new_modules];
 for(const row of order){add("DAG prior direct imports "+row.module,row.imports.filter(x=>x.startsWith("P196.")).every(x=>declared.has(x)));declared.add(row.module);}
 for(const t of input.targets){add("current genuine local bytes "+t.module,H(files[t.original_source_review.local_file]).sha256===t.original_source_review.sha256);for(const role of ["source","audit"]){const p=t[role+"_path"].slice(input.prefix.length+1),h=H(files[p]);add("exact "+role+" "+t.module,h.bytes===t[role+"_bytes"]&&h.sha256===t[role+"_sha256"]&&h.git_blob===t[role+"_git_blob"]);}add("no accepted target replay "+t.module,!current.order.includes(t.module));}
 const m=out.cache.manifest,baseM=JSON.parse(input.cache_input.baseline_manifest.text),by=new Map(m.entries.map(e=>[e.original_commit+":"+e.original_path,e]));
 add("complete current cache cardinalities",m.entries.length===346&&Object.keys(m.original_api_commits).length===57&&m.scope.opaque_binary_entries===36&&m.scope.unread_saved_log_entries===16);
 for(const e of baseM.entries){const n=by.get(e.original_commit+":"+e.original_path);add("retain original cache authority "+e.original_commit+":"+e.original_path,!!n&&same(n.expected,e.expected)&&same(n.original_path_chain,e.original_path_chain)&&same(n.original_leaf,e.original_leaf)&&n.original_root_tree===e.original_root_tree);}
 for(const e of m.entries){add("exact current cache path "+e.original_commit+":"+e.original_path,e.cache_path===input.cache_input.cache_prefix+"/"+e.original_commit+"/"+e.original_path);}
 add("no duplicate address",by.size===346);
 add("8 current positive source contracts",out.review_results.length===8&&out.review_results.every(x=>x.native_acceptance===false));
 const clone=x=>JSON.parse(JSON.stringify(x));
 for(const t of input.targets){const r=JSON.parse(files[t.original_source_review.local_file]),body=files[t.source_path.slice(input.prefix.length+1)],audit=files[t.audit_path.slice(input.prefix.length+1)];
 for(const[label,mutate]of[
 ["wrong origin alias",x=>x.source_origin_commit="0".repeat(40)],
 ["conflicting Git alias",x=>x.source.git_blob_sha1="1".repeat(40)],
 ["wrong full count",x=>x.full_type_count=t.endpoints.length+1],
 ["wrong caller count",x=>x.explicit_argument_counts=t.endpoints.map(()=>0)],
 ["extra endpoint",x=>x.endpoints=[...x.endpoints,"P196.Unselected"]],
 ["native acceptance assertion",x=>x.native_acceptance=true]]){const bad=clone(r);mutate(bad);let rejected=false;try{validateReview(bad,t,body,audit,input.schemas);}catch{rejected=true;}add("reject "+label+" "+t.module,rejected);}}
 add("literal source inventory wrapper",files["FULL_TYPE_INVENTORY.json"]===input.full_types.text);
 add("current v0 report exact",input.targets[4].original_source_review.commit==="90d67bee0311e366ac8c2a05b267cb0fd75195e4"&&input.targets[4].source_origin_commit==="81fc0ce40ebdbf4450a8ea74998ed9d75c5dde3b"&&input.targets[4].audit_origin_commit==="eddb3b8dfcc7004a0b9c8c253ab1491905cf2479");
 return {schema:"p196-next-eight-data-author-checks-v1",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,output_count:Object.keys(files).length,operations:{python:0,lean:0,original_requests:0,original_parser_invocations:0,opaque_body_reads:0,accepted_proof_replays:0,ref_mutations:0},qualification:"Pure JavaScript data/source-boundary checks only. Current native control review and runtime execution remain pending."};
}