function reviewExistingPoolFirstCompile(I, H) {
 const checks=[]; const B=s=>unescape(encodeURIComponent(s)).length;
 const canon=x=>Array.isArray(x)?x.map(canon):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])])):x;
 const eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b));
 const ck=(name,ok)=>{checks.push({name,pass:!!ok});if(!ok)throw Error(name);};
 const json=p=>JSON.parse(I.raw[p]), bytes=(s,r,n)=>{ck(n+" SHA256",H(s)===r.sha256);ck(n+" bytes",B(s)===r.bytes);};
 const plan=json("plan.json"), req=json("requirements.json"), base=json("reference/accepted_numeric_first_official_requirements.json"), manifest=I.manifest;
 const inv=json("compile_source/harness/import_inventory.json"), orig=json("reference/accepted_numeric_import_inventory.json"), accepted=json("reference/accepted_dependency_inventory.json"), inputs=json("compile_source/harness/execution_inputs.json");
 const end=json("compile_source/harness/endpoint_plan.json"), sourceReview=json("compile_source/independent_source_API_review.json"), contract=json("compile_source/first_compile_contract.json");
 ck("Immutable reviewed source commit",I.commit.sha==="386f2757be9cd18c0b05f8772ab06dd42e9f6e6d");
 ck("Immutable source tree",I.commit.commit.tree.sha==="2ba4ea4df67f05c64a1ee85d9dbf77dd772a9ab9");
 ck("Sole source parent",eq(I.commit.parents.map(x=>x.sha),["fd90ae3122ae4628585a0c441b355e3285819c72"]));
 ck("132 exact packet paths",I.commit.files.length===132 && manifest.files.length===131);
 ck("Unique manifest paths",new Set(manifest.files.map(r=>r.path)).size===131);
 const commitPaths=Object.fromEntries(I.commit.files.map(x=>[x.filename,x]));
 for(const row of manifest.files){
   const f=commitPaths[plan.package+"/"+row.path];ck("Commit path "+row.path,!!f&&f.sha===row.git_blob&&f.status==="added");
   if(I.raw[row.path]!==undefined)bytes(I.raw[row.path],row,"Retained "+row.path);
 }
 ck("Manifest path identity",commitPaths[plan.package+"/source_manifest.json"].sha===I.manifestGitBlob);
 ck("No source outside reviewed package",I.commit.files.every(f=>f.filename.startsWith(plan.package+"/")));
 const deriv=json("derivations/summary.json");let operations=0,replacements=0;
 for(const row of deriv.programs){
   const d=json("derivations/"+row.path.replaceAll("/","__")+".json");
   let s=I.parents[row.path];bytes(s,d.parent,"Parent "+row.path);
   ck("Derivative summary pins "+row.path,eq(d.parent,row.parent)&&eq(d.derived,row.derived));
   const inverse=[];
   for(const op of d.operations){
     ck("Nonempty derivative search "+row.path+":"+op.label,typeof op.before==="string"&&op.before.length>0);
     const parts=s.split(op.before);const positions=[];let pos=0;
     for(let k=0;k<parts.length-1;k++){pos+=parts[k].length;positions.push(pos);pos+=op.before.length;}
     ck("Exact derivative count "+row.path+":"+op.label,positions.length===op.replacements);
     ck("Exact derivative offsets "+row.path+":"+op.label,eq(positions,op.offsets_before));
     const result=parts.join(op.after), newer=positions.map((v,k)=>v+k*(op.after.length-op.before.length));
     let restored=result;for(let k=newer.length-1;k>=0;k--){const j=newer[k];ck("Inverse replacement body "+row.path+":"+op.label+":"+k,restored.slice(j,j+op.after.length)===op.after);restored=restored.slice(0,j)+op.before+restored.slice(j+op.after.length);}
     ck("Each operation exactly reversible "+row.path+":"+op.label,restored===s);
     inverse.push({op,positions:newer});s=result;operations++;replacements+=positions.length;
   }
   ck("Whole derivative exact "+row.path,s===I.raw[row.path]);bytes(s,d.derived,"Derived "+row.path);
   let reverse=s;for(let k=inverse.length-1;k>=0;k--){const {op,positions}=inverse[k];for(let j=positions.length-1;j>=0;j--){const at=positions[j];ck("Whole inverse body "+row.path+":"+k+":"+j,reverse.slice(at,at+op.after.length)===op.after);reverse=reverse.slice(0,at)+op.before+reverse.slice(at+op.after.length);}}
   ck("Whole inverse parent exact "+row.path,reverse===I.parents[row.path]);
 }
 ck("Seven exact derivatives, 88 operations, 133 substitutions",deriv.programs.length===7&&operations===88&&replacements===133);
 const blocks=json("derivations/unchanged_source_blocks.json").blocks;ck("34 unchanged lexical blocks",blocks.length===34);
 for(const b of blocks){const re=new RegExp("^(?:def|class) "+b.name+"\\b","m"),a=I.raw[b.path],p=I.parents[b.path],i=a.search(re),j=p.search(re);ck("Block starts "+b.path+":"+b.name,i>=0&&j>=0);const s=a.slice(i,i+b.bytes);ck("Block equal "+b.path+":"+b.name,s===p.slice(j,j+b.bytes));bytes(s,b,"Block "+b.path+":"+b.name);}
 const fields=I.request.expected_consumer_fields;
 const fileFields={source_sha256:"compile_source/ProfileExistingPoolKeyBridge.lean.txt",source_review_sha256:"compile_source/independent_source_API_review.json",inventory_sha256:"compile_source/harness/import_inventory.json",endpoint_plan_sha256:"compile_source/harness/endpoint_plan.json",plan_sha256:"plan.json",coordinator_sha256:"run_first_compile.py",restorer_sha256:"restore_inputs.py",installer_sha256:"install_new_source.py",requirements_sha256:"requirements.json",harness_sha256:"compile_source/harness/compile_new_module.py",execution_inputs_sha256:"compile_source/harness/execution_inputs.json",workflow_sha256:"workflow.yml.draft",dependency_guard_sha256:"require_actual_dependencies.py",dependency_binding_sha256:"dependency_binding.json",compile_contract_sha256:"compile_source/first_compile_contract.json",acceptance_contracts_sha256:"acceptance_contracts.json"};
 for(const [key,path]of Object.entries(fileFields)){ck("Review exact named file "+key,H(I.raw[path])===fields[key]);if(plan[key]!==undefined)ck("Plan exact named file "+key,plan[key]===fields[key]);}
 ck("Module and source count",plan.module===fields.module&&fields.module_count===1&&fields.endpoint_count===3&&fields.source_bytes===11932);
 ck("Source independent review accepted",sourceReview.status==="PASS_PROFILE_EXISTING_POOL_KEY_BRIDGE_SOURCE_API"&&sourceReview.reviewed_commit==="b2a614d75b61fa67b56475cfe3a83199a12b04cb"&&sourceReview.source_sha256===fields.source_sha256);
 ck("All endpoint consumers exact",eq(plan.endpoints,end.endpoints)&&eq(plan.endpoints,contract.endpoints)&&eq(plan.endpoints,sourceReview.qualified_endpoints)&&eq(plan.endpoints,I.request.adopted_source.endpoints));
 ck("Three distinct endpoint names",plan.endpoints.length===3&&new Set(plan.endpoints).size===3);
 ck("Source endpoint declarations",["existing_pool_map","physical_clause_is_numeric","physical_clause_valid"].every(n=>new RegExp("(?:theorem|def) "+n+"\\b").test(I.raw["compile_source/ProfileExistingPoolKeyBridge.lean.txt"])));
 ck("No proof bypass token",!/\b(?:sorry|admit|axiom|native_decide)\b/.test(I.raw["compile_source/ProfileExistingPoolKeyBridge.lean.txt"].replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"")));
 for(const row of plan.compile_source_files){bytes(I.raw["compile_source/"+row.path],row,"Compile source "+row.path);}
 ck("Actual Numeric FULL dependency",json("actual_dependency_evidence/numeric/independent_review.json").status==="PASS_PROFILE_COMPACT_NUMERIC_CLAUSE_ORIGINAL_FULL_ACCEPTANCE");
 ck("86 dependency rows",inv.modules.length===86&&new Set(inv.modules.map(r=>r.module)).size===86&&inv.accepted_dependency_modules===86&&inv.prospective_total_module_closure===87);
 ck("85 original rows exact",orig.modules.length===85&&eq(inv.modules.slice(0,85),orig.modules));
 ck("All source-reviewed import rows exact",eq(inv.modules,accepted.modules));
 ck("Only Numeric direct import",eq(inv.direct_p196_imports,["P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileCompactNumericClause"]));
 ck("Pending modules absent",inv.modules.every(r=>!/ProfileFactoredNumericCorrespondence|ProfileCompactNativeWitness|NativeEncodingCompleteness\.ClauseSemantics/.test(r.module)));
 const add=json("restoration_additions.json"), dest=Object.fromEntries(req.destinations.map(r=>[r.path,r])), old=Object.fromEntries(base.destinations.map(r=>[r.path,r]));
 ck("Exact base restoration cardinalities",base.destinations.length===2340&&Object.keys(base.contents).length===1372);
 ck("Unique restoration destinations",req.destinations.length===2350&&Object.keys(dest).length===2350);
 for(const [path,row]of Object.entries(old))ck("Preserved original destination "+path,eq(dest[path],row));
 for(const [sha,row]of Object.entries(base.contents))ck("Preserved original locator "+sha,eq(req.contents[sha],row));
 ck("Exact original artifact and runtime descriptors",eq(req.artifacts,base.artifacts)&&eq(req.runtime,base.runtime));
 ck("Ten additions only",add.added.length===10&&eq(Object.keys(dest).filter(p=>!old[p]).sort(),add.added.map(r=>r.path).sort()));
 for(const row of add.added){ck("Exact added destination "+row.path,eq(dest[row.path],{path:row.path,sha256:row.sha256,bytes:row.bytes,content_key:row.content_key}));const m=manifest.files.find(r=>r.path===row.packet_path);ck("Added packet body "+row.path,!!m&&m.sha256===row.sha256&&m.bytes===row.bytes);}
 ck("1379 exact distinct payloads",Object.keys(req.contents).length===1379&&req.distinct_payloads===1379&&plan.distinct_payloads===1379);
 for(const row of req.destinations){const r=req.contents[row.content_key];ck("Restoration content pair "+row.path,!!r&&row.content_key===row.sha256&&r.sha256===row.sha256&&r.bytes===row.bytes);}
 ck("Protected input map exact",eq(inputs.protected_files,req.destinations.map(({path,sha256,bytes})=>({path,sha256,bytes}))));
 const protectedMap=Object.fromEntries(inputs.protected_files.map(r=>[r.path,r]));
 for(const row of inv.modules)for(const kind of ["source","object"]){const p="/workspace/scratch/41adaf5a294f/"+row[kind],r=protectedMap[p];ck("Accepted "+kind+" protected "+row.module,!!r&&r.sha256===row[kind+"_sha256"]&&r.bytes===row[kind+"_bytes"]);}
 const target="/workspace/scratch/41adaf5a294f/anchored_successor_normalization/native/lean/"+plan.module.replaceAll(".","/")+".olean";
 ck("New object absent from restored inputs",!protectedMap[target]&&req.new_target_object_in_inputs===false);
 ck("Strict source is sole extra protection",plan.prospective_compile_protection_entries===2351&&plan.protected_paths===2350);
 const sourceInventory=json("history/parent_source_inventory.json");ck("Original 34-file source inventory",sourceInventory.commit===sourceReview.reviewed_commit&&sourceInventory.prefix===plan.parent_source_prefix&&sourceInventory.files.length===34&&new Set(sourceInventory.files.map(r=>r.path)).size===34);
 ck("Parent source inventory hash",H(I.raw["history/parent_source_inventory.json"])===plan.parent_source_inventory_sha256);
 ck("Resource limits unchanged",plan.first_timeout_seconds===60&&plan.address_space_limit_bytes===8589934592&&plan.lean_threads===1&&plan.stack_kib===262144&&plan.hosted_target_compile_limit===1);
 const coord=I.raw["run_first_compile.py"],h=I.raw["compile_source/harness/compile_new_module.py"],wf=I.raw["workflow.yml.draft"];
 ck("Fresh first-compile roots",wf.includes("research/41ada-profile-existing-pool-key-bridge-first-compile")&&h.includes("/tmp/p196_profile_existing_pool_key_bridge_first_compile_staging")&&coord.includes("profile_existing_pool_key_bridge/first_compile"));
 ck("Single-parent independently reviewed dispatch",coord.includes("dispatch['expected_parent'] == review['reviewed_commit']")&&coord.includes("[row['sha'] for row in commit['parents']] == [dispatch['expected_parent']]")&&coord.includes("FIRST_NEW_TARGET_COMPILE_ONLY"));
 ck("Both source size guards",coord.split(", plan['source_sha256'], 11932)").length-1===2);
 ck("Three endpoint guards",coord.includes("review['endpoint_count'] == 3")&&coord.includes("plan['endpoint_count'] == 3"));
 ck("One target compiler command with warnings as errors",h.includes('"-DwarningAsError=true"')&&h.includes('"-j1"')&&h.includes("resource.RLIMIT_AS,(8*1024**3,8*1024**3)")&&h.split("subprocess.run(cmd").length-1===1);
 ck("Always retain original evidence",wf.includes("if: always()")&&wf.includes("actions/upload-artifact@v4")&&wf.includes("print_retained_diagnostics.py"));
 const diag=json("diagnostic_contract.json");ck("23 fixed diagnostics",diag.roles.length===23&&new Set(diag.roles.map(r=>r.role)).size===23&&diag.maximum_file_bytes===2097152&&diag.maximum_total_bytes===8388608&&diag.chunk_bytes===3072);
 ck("Diagnostic producer exact",H(I.raw["print_retained_diagnostics.py"])===diag.producer.sha256&&diag.producer.sha256===plan.stdout_diagnostic.sha256);
 ck("No original intake or pending actual outcome",diag.original_log_acquisitions===0&&diag.decoder_invocations===0&&diag.run_id===null&&plan.first_compile_run_id===null&&plan.actual_object===null);
 ck("No old compile or proof replay",plan.old_import_compiles===0&&plan.old_proof_replays===0&&plan.official_replays===0&&plan.fresh_imported_axiom_audits===0);
 ck("Compile-only truthful boundary",plan.success_status==="COMPILED_ONLY_OFFICIAL_PENDING"&&plan.full_kernel_acceptance===false&&plan.native_enablement_bound===false&&plan.native_pool_binding===null);
 return {checks,summary:{programs:7,derivative_operations:operations,substitutions:replacements,unchanged_blocks:34,paths:2350,payloads:1379,imports:86,closure:87,endpoints:3,strict_protections:2351,subject_calls:0,original_intake_calls:0,AST_calls:0,all_checks_pass:true}};
}