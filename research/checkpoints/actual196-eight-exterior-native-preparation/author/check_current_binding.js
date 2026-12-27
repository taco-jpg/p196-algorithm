function checkCurrentBinding(files,H) {
 const checks=[],check=(name,ok)=>{checks.push({name,passed:!!ok});if(!ok)throw Error(name);},same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const binding=JSON.parse(files["ORIGIN_CACHE_BINDING.json"]),core=JSON.parse(files["SOURCE_CORE_BINDING.json"]),ready=JSON.parse(files["READINESS.json"]),manifest=JSON.parse(files["GIT_ORIGIN_CACHE_MANIFEST.json"]),scope=JSON.parse(files["scope.json"]),receipt=JSON.parse(files["CORE_READBACK_RECEIPT.json"]);
 check("actual current preparation successor",core.actual_core.sha==="bde7822f89ad64e00d8677932fb2f2753599e5e2"&&core.actual_core.parents.length===1&&core.actual_core.parents[0].sha===binding.snapshot_commit);
 check("actual original data snapshot",binding.snapshot_commit==="7fac19008c12d71a4e44c85c90a2a4a8f1074b16"&&binding.snapshot_actual_metadata.sha===binding.snapshot_commit&&binding.snapshot_actual_metadata.tree.sha===binding.snapshot_tree);
 check("strict generic binding status",binding.status==="ACTUAL_DATA_SNAPSHOT_BOUND_RUNTIME_PENDING");
 check("exact published manifest identity",binding.manifest_origin.commit===binding.snapshot_commit&&binding.manifest_origin.path==="research/checkpoints/actual196-eight-exterior-native-preparation/GIT_ORIGIN_CACHE_MANIFEST.json"&&same(H(files["GIT_ORIGIN_CACHE_MANIFEST.json"]),{bytes:binding.manifest_origin.bytes,sha256:binding.manifest_origin.sha256,git_blob:binding.manifest_origin.git_blob}));
 let tree=binding.snapshot_tree;const parts=binding.cache_prefix.split("/");
 check("complete snapshot cache path",parts.length===binding.snapshot_cache_path_chain.length);
 binding.snapshot_cache_path_chain.forEach((x,i)=>{check("snapshot path "+i,x.tree===tree&&x.path===parts[i]&&x.type==="tree"&&x.mode==="040000");tree=x.sha;});
 check("exact cache subtree",tree===binding.snapshot_cache_tree&&tree==="76b1baf4b026875506c41e878287587f2f87e1f3");
 check("exact map197/46/16",manifest.entries.length===197&&Object.keys(manifest.original_api_commits).length===46&&manifest.entries.filter(e=>e.content_kind==="opaque_binary").length===16);
 check("reader cache prefix constant",files["git_origin_cache.py"].includes('CACHE_PREFIX = "research/checkpoints/actual196-eight-exterior-native-preparation/origin-cache"'));
 check("reader manifest origin guard",files["git_origin_cache.py"].includes('str(relative(origin["path"])).startswith("research/checkpoints/actual196-eight-exterior-native-preparation/")'));
 check("reader binding status matches",files["git_origin_cache.py"].includes('self.binding["status"] == "'+binding.status+'"'));
 check("current exact reader pin",same(H(files["git_origin_cache.py"]),core.current_reader));
 check("current exact extra restorer pin",same(H(files["restore_existing_git2.py"]),core.current_extra_restorer));
 check("current1149 source reproduction",ready.checks_passed===1149&&receipt.returned_reproduction[0].checks_passed===1149&&receipt.returned_reproduction[0].checks_failed===0);
 check("initial1148 preserved separately",receipt.historical_initial_reproduction[0].checks_passed===1148);
 check("current126 complete source files",Object.keys(receipt.current_text_versions).length===126);
 check("fixed inactive8/full8/24/93",scope.status==="PREPARED_INACTIVE"&&scope.new_module_count===8&&scope.new_endpoint_count===8&&scope.new_native_stages===24&&scope.provider_union_count===93);
 check("freeze identities remain null",["source_commit","activation_base","root_control_review","independent_control_review"].every(k=>scope[k]===null));
 check("future native result remains null",ready.actual_nine_outcome===null&&ready.actual_future_retirement===null&&ready.activation_base===null&&ready.activation_allowed===false);
 check("no current full controller claim",ready.native_gate_controller_prepared===false&&ready.extra_provider_restorer_source_prepared===true);
 return {schema:"p196-eight-current-source-binding-checks-v1",checks_passed:checks.length,checks_failed:0,checks,native:false,python:false,originals:0,object_payloads:0,refs:0};
}
