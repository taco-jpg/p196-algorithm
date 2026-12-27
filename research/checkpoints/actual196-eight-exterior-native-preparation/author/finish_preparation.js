function finishEightPreparation(input,built,H) {
 const json=x=>JSON.stringify(x,null,2)+"\n",files={...built.files},eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),rows=[];
 const check=(name,ok)=>{rows.push({name,passed:!!ok});if(!ok)throw Error(name);};
 const before=JSON.parse(input.base_runtime.files["GIT_ORIGIN_CACHE_MANIFEST.json"]),after=JSON.parse(files["GIT_ORIGIN_CACHE_MANIFEST.json"]);
 const oldmap=new Map(before.entries.map(e=>[e.original_commit+"\0"+e.original_path,e]));
 check("197 exact cache addresses",after.entries.length===197&&new Set(after.entries.map(e=>e.original_commit+"\0"+e.original_path)).size===197);
 check("46 original API records",Object.keys(after.original_api_commits).length===46);
 check("16 opaque blobs with no body read",after.entries.filter(e=>e.content_kind==="opaque_binary").length===16&&after.entries.filter(e=>e.content_kind==="opaque_binary").every(e=>e.snapshot_author_payload_reads===0));
 for(const e of after.entries){const key=e.original_commit+"\0"+e.original_path,old=oldmap.get(key);if(old){const oldCopy={...old,cache_path:e.cache_path};check("unchanged prior cache authority "+key,eq(oldCopy,e));}check("current exact cache mapping "+key,e.cache_path===input.prefix+"/origin-cache/"+e.original_commit+"/"+e.original_path&&e.original_leaf.sha===e.expected.git_blob_sha1&&e.original_leaf.size===e.expected.bytes&&e.original_leaf.mode==="100644"&&e.original_leaf.type==="blob");}
 for(const [sha,m]of Object.entries(before.original_api_commits))check("unchanged original API record "+sha,eq(after.original_api_commits[sha],m));
 const oldReader=input.base_runtime.files["git_origin_cache.py"],newReader=files["git_origin_cache.py"];
 const frames=[
 {name:"separate cache prefix",before:'CACHE_PREFIX = "research/checkpoints/nine-source-git-transport-recovery/cache"',after:'CACHE_PREFIX = '+JSON.stringify(input.prefix+"/origin-cache")},
 {name:"exact expanded address counts",before:"ADDRESS_COUNT, ORIGIN_COUNT, OPAQUE_COUNT = 153, 28, 14",after:"ADDRESS_COUNT, ORIGIN_COUNT, OPAQUE_COUNT = 197, 46, 16"},
 {name:"separate manifest origin guard",before:'str(relative(origin["path"])).startswith("research/checkpoints/nine-source-git-transport-recovery/")',after:'str(relative(origin["path"])).startswith('+JSON.stringify(input.prefix+"/")+')'}
 ];
 let restored=newReader;
 for(const f of frames){check("reader unique inverse "+f.name,restored.split(f.after).length===2);restored=restored.replace(f.after,f.before);}
 check("reader whole-file inverse exact",restored===oldReader);
 files["ADAPTER_DELTA.json"]=json({schema:"p196-eight-cache-reader-constants-delta-v1",before:H(oldReader),after:H(newReader),frames,complete_inverse_restores_baseline:true,all_other_function_bodies_unchanged:true,changed_callable:"ApiOriginCache.__init__ (one exact manifest-origin prefix literal)",qualification:"Current exact source preparation only. A later actual snapshot binding and fresh full gate control are required."});
 const restorer=files["restore_existing_git2.py"];
 check("restorer exact plan pin",restorer.includes("PLAN_PIN = "+JSON.stringify(H(files["EXTRA_PROVIDER_RESTORATION_PLAN.json"]))));
 check("restorer exact union pin",restorer.includes("UNION_PIN = "+JSON.stringify(H(files["PROVIDER_UNION93.json"]))));
 check("restorer no process/network/original CLI",!/\b(?:subprocess|urllib|requests|http|socket|tarfile|zipfile|os\.system)\b/.test(restorer)&&!restorer.includes('__name__'));
 check("restorer opaque and aggregate caps",restorer.includes("MAX_OBJECT_BYTES = 2097152")&&restorer.includes("MAX_METADATA_BYTES = 1048576")&&restorer.includes("MAX_TOTAL_BYTES = 8388608"));
 check("restorer exact mapped cache only",restorer.includes("data = cache.read(origin, cap)")&&restorer.includes('require(origin["commit"] == p["carrier_commit"]'));
 check("restorer refuses overwrites",restorer.includes('with path.open("xb")')&&restorer.includes('not path.exists() and not path.is_symlink()'));
 check("restorer exact allowed two modules",restorer.includes('"P196.Actual196NongrowthAdjacency.SevenSixElevenAffineIncomingProfile"')&&restorer.includes('"P196.Actual196NongrowthAdjacency.TwelveSevenNineAffineIncomingProfile"'));
 check("restorer preserves original dependency identity",restorer.includes('dependency["dependencies"][dep][role] == base[dep][role]')&&restorer.includes('stage["direct_dependency_bindings"][dep] == base[dep]["object"]'));
 check("restorer preserves replay and full endpoints",restorer.includes('record["explicit_imported_types"] == len(record["endpoints"]) == 2')&&restorer.includes('stage["object_hashes_before"] == stage["object_hashes_after"]'));
 const scope=JSON.parse(files["scope.json"]);
 check("inactive source and activation/control fields",scope.status==="PREPARED_INACTIVE"&&["source_commit","activation_base","root_control_review","independent_control_review"].every(k=>scope[k]===null));
 check("fixed8/full8/24 old93 old6/111",scope.new_module_count===8&&scope.new_endpoint_count===8&&scope.new_native_stages===24&&scope.provider_union_count===93&&scope.legacy_module_count===6&&scope.legacy_graft_count===111);
 const union=JSON.parse(files["PROVIDER_UNION93.json"]),base=JSON.parse(input.union91.text);
 check("all91 provider row values preserved",eq(union.providers.slice(0,91),base.providers)&&eq(union.order.slice(0,91),base.order));
 check("source-body unchanged across all16 files",input.targets.every((target,i)=>files["sources/"+target.module.split(".").pop()+".lean.txt"]===input.target_origins[target.module.split(".").pop()+":source"].text&&files["sources/ImportedAudit"+(i+1)+".lean.txt"]===input.target_origins[target.module.split(".").pop()+":audit"].text));
 check("all8 genuine report bodies unchanged",input.targets.every(t=>files[t.original_source_review.local_file]===input.target_origins[t.module.split(".").pop()+":review"].text));
 check("no active workflow in preparation",Object.keys(files).every(n=>!n.startsWith(".github/")&&!n.endsWith(".yml")));
 const checkResult={schema:"p196-eight-preparation-boundary-checks-v1",checks_passed:rows.length,checks_failed:0,checks:rows,python_invoked:false,native_invoked:false,object_payload_reads:0};
 files["PREPARATION_BOUNDARY_CHECKS.json"]=json(checkResult);
 files["SOURCE_FILE_PINS.json"]=json({schema:"p196-eight-source-preparation-file-pins-v1",files:Object.fromEntries(Object.entries(files).map(([n,s])=>[n,H(s)])),cache_links:built.links,qualification:"Author input/checker/helper files and this pin manifest are separately listed in the publication inventory."});
 return {files,links:built.links,checks_passed:built.checks.checks_passed+rows.length,checks_failed:0,source_checks:built.checks.checks_passed,boundary_checks:rows.length,counts:built.counts};
}
