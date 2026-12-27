function checkRootRuntime(input,H){
 const checks=[];const ck=(name,pass)=>checks.push({name,pass:!!pass});
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const canon=o=>o===null||typeof o!=="object"?o:Array.isArray(o)?o.map(canon):Object.fromEntries(Object.keys(o).sort().map(k=>[k,canon(o[k])]));
 const canonical=o=>JSON.stringify(canon(o)).replace(/[\u007f-\uffff]/g,c=>"\\u"+c.charCodeAt(0).toString(16).padStart(4,"0"));
 const files=input.files,read=n=>files[n],j=n=>JSON.parse(read(n));
 const contract=j("CONTROL_REVIEW_CONTRACT.json"),scope=j("scope.json"),baseScope=j("baseline_scope"),delta=j("CONTROL_DELTA.json"),bindings=j("FUNCTION_BINDINGS.json");
 ck("actual source-bound contract",contract.reviewed_commit===input.api.core.sha&&contract.source_identity_binding_pending===false&&input.api.authorFinal.parents.length===1&&input.api.authorFinal.parents[0].sha===input.api.core.sha);
 ck("actual inactive source-bound readiness",j("READINESS.json").reviewed_source_commit===input.api.core.sha&&j("READINESS.json").source_identity_binding_pending===false&&j("READINESS.json").activation_base===null&&j("READINESS.json").root_control_review===null&&j("READINESS.json").independent_control_review===null);
 const span=(s,n)=>{const m=[...s.matchAll(/^(?:def|class) ([A-Za-z_]\w*)/gm)],i=m.findIndex(x=>x[1]===n);if(i<0)throw Error(n);return[m[i].index,i+1<m.length?m[i+1].index:s.length];};
 const block=(s,n)=>{const[a,b]=span(s,n);return s.slice(a,b);};
 const current={controller:read("prepare_five_union95_gate.py"),reader:read("git_origin_cache.py"),workflow:read("research-serotine95-five-source-union95.yml.txt")};
 const baseline={controller:read("baseline_controller"),reader:read("baseline_reader"),workflow:read("baseline_workflow")};
 const work={...baseline};
 for(const[i,f]of delta.frames.entries()){const[a,b]=f.callable?span(work[f.file],f.callable):[0,work[f.file].length];const s=work[f.file].slice(a,b),n=s.split(f.before).length-1;ck("unique forward frame "+i,n===1);if(n===1)work[f.file]=work[f.file].slice(0,a)+s.replace(f.before,f.after)+work[f.file].slice(b);}
 for(const k of Object.keys(work))ck("complete generated "+k,work[k]===current[k]);
 const inv={...current};for(const[i,f]of [...delta.frames.entries()].reverse()){const[a,b]=f.callable?span(inv[f.file],f.callable):[0,inv[f.file].length];const s=inv[f.file].slice(a,b),n=s.split(f.after).length-1;ck("unique inverse frame "+i,n===1);if(n===1)inv[f.file]=inv[f.file].slice(0,a)+s.replace(f.after,f.before)+inv[f.file].slice(b);}for(const k of Object.keys(inv))ck("complete inverse "+k,inv[k]===baseline[k]);
 for(const r of bindings.top_level_blocks){const b=block(baseline.controller,r.name),a=block(current.controller,r.name);ck("top level "+r.name,same(H(b),r.before)&&same(H(a),r.after)&&(r.changed?b!==a:b===a));}
 const methods=s=>{const b=block(s,"NativeGate"),m=[...b.matchAll(/^    def ([A-Za-z_]\w*)/gm)];return Object.fromEntries(m.map((x,i)=>[x[1],b.slice(x.index,i+1<m.length?m[i+1].index:b.length)]));};const om=methods(baseline.controller),nm=methods(current.controller);
 for(const r of bindings.native_methods)ck("native method "+r.name,same(H(om[r.name]),r.before)&&same(H(nm[r.name]),r.after)&&(r.changed?om[r.name]!==nm[r.name]:om[r.name]===nm[r.name]));
 ck("strict native stage literal",om.stage===nm.stage&&H(nm.stage).sha256==="70080dd2d6620a526914134aa1823674e0bb9be56857b2817c4f62e409ff6edc");
 ck("fixed5/full5/15/95",scope.new_module_count===5&&scope.new_endpoint_count===5&&scope.new_native_stages===15&&scope.old_module_count===95&&scope.provider_union_count===95&&scope.targets.length===5);
 ck("target descriptor",H(canonical(scope.targets)).sha256===contract.target_descriptor_sha256);
 ck("inactive fail closed",scope.status==="PREPARED_INACTIVE"&&scope.source_commit===null&&scope.activation_base===null&&scope.root_control_review===null&&scope.independent_control_review===null);
 for(const[role,r]of Object.entries(contract.roles)){const name=r.path.split("/").pop(),p=H(read(name));ck("complete role "+role,["bytes","sha256","git_blob"].every(k=>p[k]===r[k]));}
 const inputPins=JSON.parse(current.controller.slice(current.controller.indexOf("INPUT_PINS=")+11,current.controller.indexOf("\nCONTROL_PATHS=")));
 for(const[n,p]of Object.entries(inputPins))ck("controller input pin "+n,same(H(read(n)),p));
 const oldPins=JSON.parse(baseline.controller.slice(baseline.controller.indexOf("INPUT_PINS=")+11,baseline.controller.indexOf("\nCONTROL_PATHS=")));
 for(const name of ["ORIGINAL_GIT_BINDINGS.json","INTAKE.json","ADDITIONAL_ORIGINAL_IMPORTS.json","restore_original_members.py","restore_union91.py","PROVIDER_UNION.json","CARRIER85_MANIFEST.json","CARRIER85_INVENTORY.json","CARRIER85_NATIVE_ACCEPTANCES.json","RECEIVING_BINDING.json","RECEIVED_1912.json","RECEIVER_EXPECTED_PLAN.json","NATIVE_1912_EXPECTED.json","PROVIDER_UNION94.json","restore_received_git3.py","EXTRA_PROVIDER_RESTORATION_PLAN.json"])ck("literal old94 input "+name,Object.keys(oldPins[name]).every(k=>inputPins[name][k]===oldPins[name][k]));
 const u91=j("PROVIDER_UNION.json"),u94=j("PROVIDER_UNION94.json"),u95=j("PROVIDER_UNION95.json"),project=j("PROJECT_CLOSURE.json");
 ck("literal accepted94 input",read("PROVIDER_UNION94.json")===read("baseline_union94"));
 ck("literal base91 and94 rows",u94.providers.length===94&&u91.providers.length===91&&same(u94.providers.slice(0,91),u91.providers)&&same(u95.providers.slice(0,94),u94.providers)&&u95.providers.length===95&&u95.source_object_files===190);
 const accepted="P196.Actual196NongrowthAdjacency.TenSeventeenFourIncomingProfile";
 ck("accepted174 reuse only",u95.order[94]===accepted&&!scope.targets.some(t=>t.module===accepted)&&same(baseScope.targets.slice(2).map(t=>t.module),scope.targets.slice(1).map(t=>t.module)));
 ck("same four unattempted source/audit/reviews",scope.targets.slice(1).every((t,i)=>{const o=baseScope.targets[i+2];return["source_origin_commit","source_origin_path","source_bytes","source_sha256","source_git_blob","audit_origin_commit","audit_origin_path","audit_bytes","audit_sha256","audit_git_blob","endpoints","imports","original_source_review"].every(k=>same(t[k],o[k]));}));
 ck("measured repaired source",scope.targets[0].source_origin_commit==="4f1ee91de3bb22a46a749b4150014070105bb94b"&&scope.targets[0].source_git_blob==="e8df1c39241dd78c446562fae866c72d4686d0f4"&&scope.targets[0].audit_git_blob===baseScope.targets[1].audit_git_blob);
 const projection=r=>Object.fromEntries(["module","imports","source","object","restoration","accepted_key","acceptance_kind"].map(k=>[k,r[k]]));
 ck("exact old and new project",same(project.old_modules,u95.providers.map(projection))&&same(project.new_modules,scope.targets.map(t=>Object.fromEntries(["module","imports","endpoints"].map(k=>[k,t[k]]))))&&same(project.project_order,[...u95.order,...scope.targets.map(t=>t.module)]));
 const seen=new Set();let dag=true;for(const n of [...project.old_modules,...project.new_modules]){const deps=n.imports.filter(x=>x.startsWith("P196."));dag=dag&&same(project.project_edges[n.module],deps)&&deps.every(x=>seen.has(x))&&!seen.has(n.module);seen.add(n.module);}ck("closed100-node ordered DAG",dag&&seen.size===100&&project.unselected_dependencies.length===0);
 for(const t of scope.targets){const source=input.targets[t.module].source,audit=input.targets[t.module].audit,reviewRaw=input.targets[t.module].review,review=JSON.parse(reviewRaw);
  for(const role of ["source","audit"]){const p=H(input.targets[t.module][role]);ck(t.module+" "+role+" identity",p.bytes===t[role+"_bytes"]&&p.sha256===t[role+"_sha256"]&&p.git_blob===t[role+"_git_blob"]);}
  ck(t.module+" genuine identity",["bytes","sha256","git_blob"].every(k=>H(reviewRaw)[k]===t.original_source_review[k])&&review.reviewed_commit===t.source_origin_commit&&review.status==="SOURCE_API_PASS_NATIVE_PENDING"&&review.checks_failed===0&&review.blockers.length===0);
  const full={};for(const m of source.matchAll(/^theorem ([A-Za-z0-9_]+)\b/gm))full[t.module+"."+m[1]]=source.slice(m.index+m[0].length,source.indexOf(":=",m.index+m[0].length)).trim();
  const ex=[...audit.matchAll(/^example\b/gm)],expanded=Object.fromEntries(ex.map((m,i)=>[t.endpoints[i],audit.slice(m.index+m[0].length,audit.indexOf(":=",m.index+m[0].length)).trim()]));
  ck(t.module+" full public and imported types",same(full,expanded)&&same(full,review.full_public_types)&&same(expanded,review.full_expanded_types)&&ex.length===t.endpoints.length);
  ck(t.module+" imports and axiom commands",same([...source.matchAll(/^import (.+)$/gm)].map(m=>m[1]),t.imports)&&same([...audit.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),t.endpoints)&&!/^\s*(?:axiom|unsafe axiom)\b/m.test(source));
 }
 const manifest=j("GIT_ORIGIN_CACHE_MANIFEST.json"),oldManifest=j("baseline_cache"),binding=j("ORIGIN_CACHE_BINDING.json"),listing=input.api.cacheRecursive;
 ck("actual DATA and core cache roots",input.api.dataCommit.sha===binding.snapshot_commit&&input.api.dataCommit.tree.sha===binding.snapshot_tree&&input.api.cachePaths.every(p=>p.leaf.sha===binding.snapshot_cache_tree)&&listing.sha===binding.snapshot_cache_tree&&listing.truncated===false);
 ck("exact193/34/18 cache",manifest.entries.length===193&&Object.keys(manifest.original_api_commits).length===34&&manifest.entries.filter(e=>e.content_kind==="opaque_binary").length===18&&listing.tree.filter(e=>e.type==="blob").length===193);
 const map=new Map(listing.tree.filter(e=>e.type==="blob").map(e=>[e.path,e]));
 for(const e of manifest.entries){const p=e.cache_path.slice(binding.cache_prefix.length+1),a=map.get(p),x=e.expected;ck("cache leaf "+e.original_commit+":"+e.original_path,a&&a.mode==="100644"&&a.type==="blob"&&a.sha===x.git_blob_sha1&&a.size===x.bytes&&e.cache_path===binding.cache_prefix+"/"+e.original_commit+"/"+e.original_path);}
 const normalize=e=>{const r=JSON.parse(JSON.stringify(e));r.cache_path=r.cache_path.replace(oldManifest.cache_prefix,manifest.cache_prefix);return r;};
 ck("all180 inherited cache rows literal",oldManifest.entries.length===180&&oldManifest.entries.every((e,i)=>same(normalize(e),manifest.entries[i])));
 ck("all30 inherited API commit records literal",Object.entries(oldManifest.original_api_commits).every(([k,v])=>same(v,manifest.original_api_commits[k])));
 for(const c of input.api.extraCommits)ck("actual added API commit "+c.sha,same(c,manifest.original_api_commits[c.sha]));
 for(const p of input.api.extraPaths){const e=manifest.entries.find(x=>x.original_commit===p.origin_commit&&x.original_path===p.origin_path);ck("actual added original path "+p.origin_path,p.leaf.mode==="100644"&&p.leaf.type==="blob"&&p.leaf.sha===e.expected.git_blob_sha1&&p.leaf.size===e.expected.bytes&&p.chain[0].tree===e.original_root_tree);}
 const plan=j("EXTRA_RECEIVED_GIT1_PLAN.json"),case174=j("RECEIVED174_ORIGINAL_CASE.json"),desc=JSON.parse(input.received174);
 ck("literal received validator",H(read("validate_received_originals.py")).git_blob==="a8167954ca8451bdab4cc1f75341918e0f822349");
 ck("actual174 descriptor and carrier",same(plan.descriptor_origin,scope.received_one_descriptor_origin)&&same(plan.carrier,desc.carrier)&&canonical(desc.original)===canonical(case174.original)&&canonical(desc.accepted_records)===canonical(case174.providers.map(x=>x.accepted_record)));
 ck("git1 PLAN_PIN actual",read("restore_received_git1.py").includes("PLAN_PIN = "+JSON.stringify(H(read("EXTRA_RECEIVED_GIT1_PLAN.json")))));
 ck("old94 and one provider limits",plan.provider_count_before===94&&plan.provider_count_after===95&&plan.source_object_files_before===188&&plan.source_object_files_after===190&&plan.limits.max_object_bytes===4194304&&plan.limits.max_total_bytes===8388608);
 ck("git1 has no native or network launch",!/(?:import subprocess|subprocess\.|urllib|requests\.|os\.system|exec\()/m.test(read("restore_received_git1.py")));
 ck("controller preserves resource and axiom policy",current.controller.includes('ALLOWED={"propext","Classical.choice","Quot.sound"}')&&current.controller.includes('FLAGS=["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"]')&&current.controller.includes("CAP=8*1024**3")&&current.controller.includes("BUDGET=1200"));
 ck("two fresh controls mandatory",current.controller.includes('assert len(reviewers)==len(set(reviewers))==2')&&current.controller.includes('assert review["reviewed_commit"]==scope["source_commit"]')&&current.controller.includes('assert scope["status"]=="FROZEN"'));
 ck("workflow read-only and failure retention",current.workflow.includes("permissions:\n  contents: read\n  actions: read")&&current.workflow.includes("cancel-in-progress: false")&&(current.workflow.match(/if: always\(\)/g)||[]).length===4);
 return {schema:"p196-root-five95-runtime-checks-v1",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,native_processes:0,original_requests:0,opaque_payload_reads:0,qualification:"Source/data control checks in the orchestration JavaScript runtime. No Python or Lean execution is claimed."};
}
