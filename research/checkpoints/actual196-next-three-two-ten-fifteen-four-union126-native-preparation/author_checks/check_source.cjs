"use strict";
const {H}=require("./hash_runtime.cjs");
const U=require("./runtime_utils.cjs");
const D=require("./delta_utils.cjs");
module.exports=function check(input){
 const T=input.texts,C=input.constants,checks=[],hashCache=new Map();
 const pin=s=>{if(!hashCache.has(s))hashCache.set(s,H(s));return hashCache.get(s);};
 const ck=(name,pass,details)=>checks.push({name,passed:!!pass,...(details===undefined?{}:{details})});
 const eq=(a,b)=>U.canon(a)===U.canon(b);
 const text=k=>{if(typeof T[k]!=="string")throw Error("Missing complete input "+k);return T[k];};
 const j=k=>JSON.parse(text(k));
 const source=text("current:prepare_next_history_gate.py"),baseline=text("baseline:prepare_next_history_gate.py");
 const scope=j("current:scope.json"),targets=scope.targets,contract=j("bound:CONTROL_REVIEW_CONTRACT.json");
 const bind=j("bound:binding/ACTUAL_SOURCE_BINDING.json"),evidence=j("bound:binding/ACTUAL_GIT_EVIDENCE.json");
 const currentTree=evidence.actual_preparation_tree,by=new Map(currentTree.tree.map(x=>[x.path,x]));
 const oldTree=j("metadata:baseline-tree"),oldBy=new Map(oldTree.tree.map(x=>[x.path,x]));
 const inputPins=U.literal(source,"INPUT_PINS").value,oldPins=U.literal(baseline,"INPUT_PINS").value;
 const modules=U.literal(source,"EXPECTED_MODULES").value,endpoints=U.literal(source,"EXPECTED_ENDPOINTS").value;
 const inventory=j("current:FULL_TYPE_INVENTORY.json"),project=j("current:PROJECT_CLOSURE.json"),union=j("retained:PROVIDER_UNION126.json");
 const schemas=j("current:SOURCE_REVIEW_SCHEMA_ALLOWLIST.json"),manifest=j("current:GIT_ORIGIN_CACHE_MANIFEST.json"),oldManifest=j("baseline:GIT_ORIGIN_CACHE_MANIFEST.json");
 const cacheBinding=j("current:ORIGIN_CACHE_BINDING.json"),cacheEvidence=j("current:ACTUAL_CACHE_TREE.json");
 ck("fixed current counts",scope.new_module_count===3&&scope.new_endpoint_count===7&&scope.new_native_stages===9&&scope.old_module_count===126);
 ck("exact current target order",eq(modules,targets.map(x=>x.module))&&eq(endpoints,targets.flatMap(x=>x.endpoints))&&modules.length===3&&endpoints.length===7);
 ck("current target descriptor",source.includes('TARGET_DESCRIPTOR_SHA="'+pin(U.canon(targets)).sha256+'"')&&contract.target_descriptor_sha256===pin(U.canon(targets)).sha256);
 ck("current source packet path",source.includes('SOURCE_PACKET="'+C.prefix+'"'));
 ck("current unarmed scope",scope.status==="PREPARED_CURRENT_CONTROLS_PENDING"&&["source_commit","activation_base","root_control_review","independent_control_review"].every(k=>scope[k]===null));
 ck("exact five freeze fields",eq(contract.freeze_fields,["status","source_commit","activation_base","root_control_review","independent_control_review"]));
 ck("bound current identity",contract.reviewed_commit===C.source&&bind.source_commit===C.source&&bind.source_tree===C.source_tree&&bind.source_subtree===C.source_subtree&&!contract.source_identity_binding_pending);
 ck("current contract counts",contract.new_module_count===3&&contract.new_endpoint_count===7&&contract.new_native_stages===9&&contract.old_module_count===126);
 ck("no self approval",contract.current_approval===false&&bind.independent_approval===false&&bind.activation_ready===false&&bind.controls_pending===true);
 ck("distinct current controls required",eq(contract.controls_required,["root","independent"])&&contract.distinct_reviewer_strings_required===true);
 ck("scope remains admitted126",scope.provider_union_count===126&&scope.portable_provider_ready_count===126&&scope.selected_retained_provider_subset===126&&scope.prospective_selected_provider_count===129);
 ck("excluded accepted targets",scope.task33_selected_or_imported===false&&scope.task42_selected_or_imported===false&&scope.excluded_accepted_clock_repair_modules.every(x=>!modules.includes(x)));
 ck("current data identity",scope.actual_data_snapshot===C.data&&scope.actual_data_binding.snapshot_commit===C.data&&cacheBinding.snapshot_commit===C.data&&bind.actual_data_commit===C.data);
 ck("current exact input key set",eq(Object.keys(inputPins),Object.keys(oldPins))&&Object.keys(inputPins).length===74);
 ck("only seven input pin changes",eq(Object.keys(inputPins).filter(k=>!eq(inputPins[k],oldPins[k])),["PROJECT_CLOSURE.json","FULL_TYPE_INVENTORY.json","git_origin_cache.py","ORIGIN_CACHE_BINDING.json","GIT_ORIGIN_CACHE_MANIFEST.json","SOURCE_REVIEW_SCHEMA_ALLOWLIST.json","source_review_contract.py"]));
 const expectedRoles=U.literal(U.blocks(source).bind_control_review,"expected").value;
 ck("exact77 current control roles",Object.keys(contract.roles).length===77&&eq(Object.keys(expectedRoles),Object.keys(contract.roles)));
 for(const [role,p] of Object.entries(contract.roles)){
  const rel=p.path.slice(C.prefix.length+1),leaf=by.get(rel);
  ck("role actual "+role,p.path===C.prefix+"/"+expectedRoles[role]&&leaf?.type==="blob"&&leaf.mode==="100644"&&leaf.sha===p.git_blob&&leaf.size===p.bytes);
 }
 for(const [path,p] of Object.entries(inputPins)){
  const leaf=by.get(path);ck("input actual "+path,leaf?.type==="blob"&&leaf.mode==="100644"&&leaf.sha===p.git_blob&&leaf.size===p.bytes);
 }
 for(const name of ["CONTROL_FILES","EXECUTABLE_INPUT_FILES"]){
  const values=U.literal(source,name).value;
  ck("current unique "+name,values.length===new Set(values).size&&values.length===(name==="CONTROL_FILES"?92:83));
  for(const path of values)ck("current destination "+name+"/"+path,by.get(path)?.type==="blob");
 }
 ck("current author output file",by.get("AUTHOR_CHECKS.json")?.sha===pin(text("current:AUTHOR_CHECKS.json")).git_blob);
 const correction=j("current:AUTHOR_OUTPUT_COPY_CORRECTION.json");
 ck("initial copy omission disclosed",eq(correction.original_missing_paths,["AUTHOR_CHECKS.json"])&&correction.initial_source===C.initial_source&&correction.initial_controls_not_approved===true&&correction.native_attempts===0);
 ck("exact correction metadata",eq(evidence.exact_correction,{added:["AUTHOR_CHECKS.json","AUTHOR_OUTPUT_COPY_CORRECTION.json"],modified:["CORE_MANIFEST.json"],deleted:[]}));
 const initialBy=new Map(evidence.initial_preparation_tree.tree.filter(x=>x.type==="blob").map(x=>[x.path,x]));
 for(const [path,leaf] of initialBy)if(path!=="CORE_MANIFEST.json")ck("correction retained "+path,by.get(path)?.sha===leaf.sha&&by.get(path)?.size===leaf.size);


 ck("literal current provider union",by.get("PROVIDER_UNION126.json")?.sha===pin(text("retained:PROVIDER_UNION126.json")).git_blob&&union.provider_count===126&&union.source_object_files===252&&union.providers.length===126);
 const projection=union.providers.map(x=>Object.fromEntries(["module","imports","source","object","restoration","accepted_key","acceptance_kind"].map(k=>[k,x[k]])));
 ck("complete exact126 projection",eq(project.old_modules,projection));
 for(let i=0;i<126;i++)ck("provider row "+i,eq(project.old_modules[i],projection[i]));
 const nodes=[...project.old_modules,...project.new_modules],order=nodes.map(x=>x.module),index=Object.fromEntries(order.map((x,i)=>[x,i]));
 ck("current129 node order",nodes.length===129&&new Set(order).size===129&&eq(project.project_order,order)&&eq(project.new_modules,targets.map(x=>({module:x.module,imports:x.imports,endpoints:x.endpoints}))));
 ck("exact248 internal edges",Object.values(project.project_edges).reduce((n,x)=>n+x.length,0)===248);
 for(const row of nodes)ck("P196-only adjacency "+row.module,eq(project.project_edges[row.module],row.imports.filter(x=>x.startsWith("P196.")))&&project.project_edges[row.module].every(x=>index[x]<index[row.module]));
 ck("no hidden imported targets",modules.every(x=>!union.order.includes(x))&&project.unselected_dependencies.length===0&&project.native_reexecution_of_old===0);
 ck("literal legacy intake",by.get("INTAKE.json")?.sha===pin(text("retained:INTAKE.json")).git_blob&&by.get("minimal-dependency-closure.json")?.sha===pin(text("retained:minimal-dependency-closure.json")).git_blob);
 const grafts=j("retained:ORIGINAL_GIT_BINDINGS.json").grafts;
 ck("literal111 physical manifest",grafts.length===111&&by.get("ORIGINAL_GIT_BINDINGS.json")?.sha===pin(text("retained:ORIGINAL_GIT_BINDINGS.json")).git_blob);
 for(const g of grafts){const x=by.get(g.path);ck("physical "+g.path,x?.type==="blob"&&x.mode==="100644"&&x.sha===g.git_blob&&x.size===g.bytes);}
 ck("literal original-members tree",by.get("original-members")?.sha===oldBy.get("original-members")?.sha);
 ck("literal original92 archive leaf",by.get("original92-actual-evidence.tar.gz")?.sha===oldBy.get("original92-actual-evidence.tar.gz")?.sha);
 const helpers=oldTree.tree.filter(x=>x.type==="blob"&&!x.path.includes("/")&&(x.path.startsWith("restore_")||["original_provider.py","validate_received_originals.py"].includes(x.path)));
 ck("seventeen restored mechanisms",helpers.length===17);
 for(const x of helpers)ck("literal restoration mechanism "+x.path,by.get(x.path)?.sha===x.sha&&by.get(x.path)?.size===x.size);
 ck("current cache schema/status",manifest.schema==="p196-git-origin-cache-v1"&&manifest.status==="PREPARED_EXACT_ORIGIN_CACHE"&&cacheBinding.schema==="p196-git-origin-cache-binding-v1"&&cacheBinding.status==="ACTUAL_DATA_SNAPSHOT_BOUND");
 ck("current cache cardinalities",manifest.entries.length===540&&Object.keys(manifest.original_api_commits).length===132&&manifest.scope.addresses===540&&manifest.scope.original_commits===132&&manifest.scope.opaque_binary_entries===48&&cacheBinding.address_count===540&&cacheBinding.original_api_commit_count===132&&cacheBinding.opaque_member_count===48);
 ck("exact cache reader constants",text("current:git_origin_cache.py").includes("ADDRESS_COUNT, ORIGIN_COUNT, OPAQUE_COUNT = 540, 132, 48")&&text("current:git_origin_cache.py").includes('CACHE_PREFIX = "'+C.prefix+'/origin-cache"'));
 ck("current cache prefix coupling",manifest.cache_prefix===cacheBinding.cache_prefix&&cacheBinding.cache_prefix===C.prefix+"/origin-cache"&&cacheBinding.snapshot_cache_tree===cacheEvidence.cache_tree&&by.get("origin-cache")?.sha===cacheBinding.snapshot_cache_tree);
 ck("actual DATA metadata",cacheBinding.snapshot_actual_metadata.sha===C.data&&cacheBinding.snapshot_actual_metadata.tree.sha===cacheBinding.snapshot_tree&&cacheEvidence.data_commit===C.data);
 ck("actual manifest binding",eq(Object.fromEntries(["bytes","sha256","git_blob"].map(k=>[k,cacheBinding.manifest_origin[k]])),pin(text("current:GIT_ORIGIN_CACHE_MANIFEST.json")))&&cacheBinding.manifest_origin.path===C.prefix+"/GIT_ORIGIN_CACHE_MANIFEST.json"&&cacheBinding.manifest_origin.commit===C.data);
 ck("opaque entries preserved",manifest.entries.filter(x=>x.content_kind==="opaque_binary").length===48&&manifest.entries.filter(x=>x.content_kind==="utf8").length===492);
 ck("exact540 unique addresses",new Set(manifest.entries.map(x=>x.original_commit+":"+x.original_path)).size===540);
 for(let i=0;i<531;i++){const before=oldManifest.entries[i],expected={...before,cache_path:before.cache_path.replace(C.baseline_prefix,C.prefix)};ck("retained cache authority "+i,eq(manifest.entries[i],expected));}
 for(const [sha,record] of Object.entries(oldManifest.original_api_commits))ck("retained original commit "+sha,eq(manifest.original_api_commits[sha],record));
 const cacheBy=new Map(cacheEvidence.actual_tree.tree.filter(x=>x.type==="blob").map(x=>[x.path,x]));
 ck("actual cache metadata complete",cacheBy.size===540&&cacheEvidence.actual_tree.truncated===false);
 for(const e of manifest.entries){const rel=e.original_commit+"/"+e.original_path,leaf=cacheBy.get(rel),physical=by.get("origin-cache/"+rel);ck("actual cache leaf "+rel,leaf?.sha===e.expected.git_blob_sha1&&leaf.size===e.expected.bytes&&leaf.mode===e.expected.mode&&leaf.type===e.expected.type&&physical?.sha===leaf.sha&&physical.size===leaf.size);}
 const additions=manifest.entries.slice(531),newOrigins=evidence.actual_new_origin_paths;
 ck("exact nine new ordinary origins",additions.length===9&&newOrigins.length===9&&additions.every(x=>x.content_kind==="utf8")&&new Set(additions.map(x=>x.original_commit)).size===7);
 for(const e of additions){const origin=newOrigins.find(x=>x.commit===e.original_commit&&x.path===e.original_path),raw=text("origin:"+e.original_commit+":"+e.original_path),p=pin(raw);ck("new ordinary whole identity "+e.original_path,p.bytes===e.expected.bytes&&p.sha256===e.expected.sha256&&p.git_blob===e.expected.git_blob_sha1&&origin?.git_blob===p.git_blob);let root=manifest.original_api_commits[e.original_commit].tree.sha,parts=[];let okay=root===e.original_root_tree;for(const a of e.original_path_chain){okay=okay&&a.parent_tree_sha===root;parts.push(a.path);root=a.sha;}const leaf=e.original_path_chain.at(-1);ck("new actual original path "+e.original_path,okay&&parts.join("/")===e.original_path&&root===p.git_blob&&leaf.type==="blob"&&leaf.mode==="100644"&&leaf.size===p.bytes&&eq(e.original_path_chain,origin.chain));}


 ck("current source allowlist",schemas.schema==="p196-next-three-source-review-schema-allowlist-v1"&&eq(schemas.allowed,["p196-independent-source-api-review-v1"])&&source.includes('"'+schemas.schema+'"')&&text("current:source_review_contract.py").includes('"'+schemas.schema+'"'));
 ck("complete seven-type inventory",inventory.new_module_count===3&&inventory.new_endpoint_count===7&&eq(inventory.modules.map(x=>x.module),modules));
 for(let i=0;i<targets.length;i++){
  const t=targets[i],body=text("current:"+t.source_path.slice(C.prefix.length+1)),audit=text("current:"+t.audit_path.slice(C.prefix.length+1)),review=j("current:"+t.original_source_review.local_file),inv=inventory.modules[i];
  ck("target authority source "+t.module,eq(pin(body),{bytes:t.source_bytes,sha256:t.source_sha256,git_blob:t.source_git_blob})&&body===text("origin:"+t.source_origin_commit+":"+t.source_origin_path));
  ck("target authority audit "+t.module,eq(pin(audit),{bytes:t.audit_bytes,sha256:t.audit_sha256,git_blob:t.audit_git_blob})&&audit===text("origin:"+t.audit_origin_commit+":"+t.audit_origin_path));
  ck("target authority genuine "+t.module,eq(pin(text("current:"+t.original_source_review.local_file)),Object.fromEntries(["bytes","sha256","git_blob"].map(k=>[k,t.original_source_review[k]])))&&text("current:"+t.original_source_review.local_file)===text("origin:"+t.original_source_review.commit+":"+t.original_source_review.path));
  ck("genuine standard current status "+t.module,review.schema==="p196-independent-source-api-review-v1"&&review.status==="SOURCE_API_PASS_NATIVE_PENDING"&&review.native_acceptance===false&&review.checks_failed===0&&eq(review.blockers,[])&&review.full_expanded_audit_matches_public_type_byte_for_byte===true);
  ck("genuine selected snapshot "+t.module,review.module===t.module&&eq(review.endpoints,t.endpoints)&&review.reviewed_commit===t.review_snapshot_commit&&t.review_snapshot_commit===t.source_origin_commit&&eq(t.review_snapshot_files,{}));
  ck("source-review representations "+t.module,schemas.per_module[t.module]===review.schema&&schemas.representation_per_module[t.module]==="standard-endpoint-maps-trimmed"&&t.source_review_representation===schemas.representation_per_module[t.module]&&schemas.reviewed_snapshot_commit_per_module[t.module]===t.source_origin_commit&&schemas.explicit_imported_types_representation_per_module[t.module]==="exact-count");
  for(const role of ["source","audit"]){const entry=review[role],aliases=role==="source"?["source_origin_commit","source_snapshot","source_origin"]:["audit_origin_commit","audit_snapshot","audit_origin"];const values=aliases.filter(k=>k in review).map(k=>review[k]);if("commit" in entry)values.push(entry.commit);const blobs=["git_blob","git_blob_sha1"].filter(k=>k in entry).map(k=>entry[k]);ck("strict source-review origin "+t.module+"/"+role,values.length>0&&values.every(x=>x===t[role+"_origin_commit"])&&entry.path===t[role+"_origin_path"]&&entry.bytes===t[role+"_bytes"]&&entry.sha256===t[role+"_sha256"]&&blobs.length>0&&blobs.every(x=>x===t[role+"_git_blob"]));}
  const imports=s=>s.split("\n").filter(x=>x.trim().startsWith("import ")).map(x=>x.trim().slice(7));
  ck("current source imports "+t.module,eq(imports(body),t.imports));
  ck("current audit import "+t.module,eq(imports(audit),[t.module]));
  const prints=s=>[...s.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]);
  ck("exact source and audit prints "+t.module,eq(prints(body),t.source_axiom_commands)&&eq(prints(audit),t.audit_axiom_commands)&&eq(t.audit_axiom_commands,t.endpoints));
  ck("exact named namespace "+t.module,eq([...body.matchAll(/^namespace (.+)$/gm)].map(x=>x[1]),[t.module])&&eq([...body.matchAll(/^end (.+)$/gm)].map(x=>x[1]),[t.module]));
  const nsStart=body.indexOf("namespace "+t.module+"\n"),nsEnd=body.lastIndexOf("end "+t.module);
  const resolved=[...body.matchAll(/^#print axioms (.+)$/gm)].map(x=>t.endpoints.includes(x[1])?x[1]:(/^[A-Za-z_][A-Za-z0-9_]*$/.test(x[1])&&x.index>nsStart&&x.index<nsEnd?t.module+"."+x[1]:null));
  ck("exact resolved compile endpoints "+t.module,eq(resolved,t.endpoints)&&eq(resolved,t.source_axiom_resolved_endpoints));
  const pub={},exp={};for(const m of body.matchAll(/^theorem ([A-Za-z0-9_]+)\b/gm)){const end=body.indexOf(":=",m.index+m[0].length);pub[t.module+"."+m[1]]=body.slice(m.index+m[0].length,end);}
  const examples=[...audit.matchAll(/^example\b/gm)];examples.forEach((m,k)=>exp[t.endpoints[k]]=audit.slice(m.index+m[0].length,audit.indexOf(":=",m.index+m[0].length)));
  ck("complete current public and imported set "+t.module,eq(Object.keys(pub),t.endpoints)&&examples.length===t.endpoints.length&&typeof review.explicit_imported_types==="number"&&review.explicit_imported_types===t.endpoints.length&&t.explicit_imported_types===examples.length);
  for(const ep of t.endpoints){ck("full raw public "+ep,review.raw_public_types[ep]===pub[ep]&&inv.raw_public_types[ep]===pub[ep]);ck("full raw imported "+ep,review.raw_expanded_types[ep]===exp[ep]&&inv.raw_expanded_types[ep]===exp[ep]);ck("full trimmed maps "+ep,pub[ep].trim()===exp[ep].trim()&&review.full_public_types[ep]===pub[ep].trim()&&review.full_expanded_types[ep]===exp[ep].trim()&&inv.full_public_types[ep]===pub[ep].trim()&&inv.full_expanded_types[ep]===exp[ep].trim());const order=typeof review.argument_order[ep]==="string"?review.argument_order[ep].trim().split(/\s+/):review.argument_order[ep];ck("exact caller vector "+ep,eq(order,t.argument_order[ep])&&eq(inv.argument_order[ep],order)&&review.explicit_argument_counts[ep]===t.explicit_argument_counts[ep]&&inv.explicit_argument_counts[ep]===t.explicit_argument_counts[ep]&&order.length===t.explicit_argument_counts[ep]);}
 }
 const program=j("current:PROGRAM_DELTA.json");
 ck("exact four changed programs",eq(program.programs.map(x=>x.path).sort(),["git_origin_cache.py","source_review_contract.py","research-serotine95-next-history.yml.txt","prepare_next_history_gate.py"].sort()));
 for(const p of program.programs){let value=text("baseline:"+p.path);ck("program baseline "+p.path,eq(pin(value),p.before));for(const f of p.frames){ck("forward frame "+p.path+"/"+f.label,value.split(f.before).length-1===f.count);value=value.split(f.before).join(f.after);}ck("full forward "+p.path,value===text("current:"+p.path)&&eq(pin(value),p.after));for(const f of [...p.frames].reverse()){ck("reverse frame "+p.path+"/"+f.label,value.split(f.after).length-1===f.count);value=value.split(f.after).join(f.before);}ck("full inverse "+p.path,value===text("baseline:"+p.path));}
 const blocks=U.blocks(source),oldBlocks=U.blocks(baseline),methods=U.methods(source),oldMethods=U.methods(baseline);
 ck("all28 blocks retained",eq(Object.keys(blocks),Object.keys(oldBlocks))&&Object.keys(blocks).length===28);
 ck("exact four changed blocks",eq(Object.keys(blocks).filter(k=>blocks[k]!==oldBlocks[k]),["load_scope","bind_control_review","preflight","NativeGate"]));
 for(const k of Object.keys(blocks).filter(k=>!["load_scope","bind_control_review","preflight","NativeGate"].includes(k)))ck("literal block "+k,blocks[k]===oldBlocks[k]);
 ck("exact seven native methods",eq(Object.keys(methods),Object.keys(oldMethods))&&Object.keys(methods).length===7);
 for(const k of Object.keys(methods).filter(k=>k!=="execute"))ck("literal native method "+k,methods[k]===oldMethods[k]);
 ck("strict5290 stage",pin(methods.stage).bytes===5290&&pin(methods.stage).git_blob==="c42ff67d89c91817eccde743721f1a97c8fcdb7d");
 ck("current native completion totals",methods.execute.includes("len(self.receipts)==9 and len(self.accepted)==3")&&methods.execute.includes('"endpoint_count":7,"explicit_imported_types":7')&&methods.execute.includes('"strict_compilations":3,"official_same_object_replays":3,"native_processes":9'));
 const oldArrays=[...baseline.matchAll(/^(EXPECTED_[A-Z0-9_]+)=\[/gm)].map(x=>x[1]).filter(x=>!["EXPECTED_MODULES","EXPECTED_ENDPOINTS"].includes(x));
 for(const name of oldArrays)ck("literal accepted provider array "+name,U.literal(source,name).raw===U.literal(baseline,name).raw);


 const delta=j("current:CONTROL_DELTA.json");
 ck("delta exact baseline/data",delta.baseline_executable===C.baseline&&delta.data_commit===C.data&&delta.current_prefix===C.prefix&&delta.new_prefix_only===true);
 for(const p of delta.pairs){const before=text("baseline:"+p.path),after=text("current:"+p.path);ck("file delta pins "+p.path,eq(pin(before),p.before)&&eq(pin(after),p.after));let forward,back;
  if(p.encoding==="ordered-literal-frames"){forward=before;for(const f of p.frames)forward=forward.split(f.before).join(f.after);back=after;for(const f of [...p.frames].reverse())back=back.split(f.after).join(f.before);}
  else if(p.encoding==="exact-text-window"){const z=p.frame;ck("exact window operands "+p.path,before.slice(z.start,z.start+z.before.length)===z.before&&after.slice(z.start,z.start+z.after.length)===z.after);forward=before.slice(0,z.start)+z.after+before.slice(z.start+z.before.length);back=after.slice(0,z.start)+z.before+after.slice(z.start+z.after.length);}
  else if(p.encoding==="ordered-json-operations"){forward=U.J(D.applyJson(JSON.parse(before),p.operations));back=U.J(D.applyJson(JSON.parse(after),p.operations,true));}
  else if(p.encoding==="cache-prefix-rebase-then-ordered-json-operations"){let a=JSON.parse(before);a.cache_prefix=p.prefix_rebase.after+"/origin-cache";a.entries=a.entries.map(x=>({...x,cache_path:x.cache_path.replace(p.prefix_rebase.before,p.prefix_rebase.after)}));forward=U.J(D.applyJson(a,p.operations));a=D.applyJson(JSON.parse(after),p.operations,true);a.cache_prefix=p.prefix_rebase.before+"/origin-cache";a.entries=a.entries.map(x=>({...x,cache_path:x.cache_path.replace(p.prefix_rebase.after,p.prefix_rebase.before)}));back=U.J(a);}
  else throw Error("Unknown exact delta encoding");
  ck("whole file forward "+p.path,forward===after);ck("whole file inverse "+p.path,back===before);
 }
 const coreManifest=j("current:CORE_MANIFEST.json");
 for(const [path,p] of Object.entries(coreManifest.files)){const raw=text("current:"+path);ck("manifest current text "+path,eq(pin(raw),p));}
 for(const link of coreManifest.inherited_top_links){const actual=by.get(link.path);ck("literal inherited top link "+link.path,actual?.sha===link.sha&&actual.mode===link.mode&&actual.type===link.type&&(link.size===undefined||actual.size===link.size));}
 const workflow=text("current:research-serotine95-next-history.yml.txt"),oldWorkflow=text("baseline:research-serotine95-next-history.yml.txt");
 ck("all current workflow invocations",!workflow.includes(C.baseline_prefix)&&workflow.split(C.prefix).length-1===oldWorkflow.split(C.baseline_prefix).length-1);
 ck("strict workflow resources",workflow.includes("ulimit -v 8388608")&&workflow.includes("ulimit -s 65536")&&workflow.includes("ulimit -t 1200")&&workflow.includes('timeout --signal=TERM --kill-after=10s 1200'));
 ck("complete current contract schema",contract.required_report_schema==="p196-next-three-two-ten-fifteen-four-control-review-v1"&&source.includes('"'+contract.required_report_schema+'"'));
 ck("current project and scope schemas",source.includes('"'+project.schema+'"')&&source.includes('"'+scope.schema+'"'));
 ck("source identity actual ancestry",evidence.commit_metadata.sha===C.source&&evidence.commit_metadata.tree.sha===C.source_tree&&evidence.commit_metadata.parents.length===1&&evidence.commit_metadata.parents[0].sha===C.initial_source&&evidence.initial_source_metadata.parents[0].sha===C.data);
 ck("no original or native activity",["original_requests","archive_requests","opaque_body_reads","native_processes","ref_mutations"].every(k=>bind[k]===0));
 const failed=checks.filter(x=>!x.passed);
 return {schema:"p196-next-three-union126-author-current-checks-v1",status:failed.length?"FAIL":"PASS",source_commit:C.source,binding_commit:C.binding,checks_passed:checks.length-failed.length,checks_failed:failed.length,checks,scope:{modules:3,endpoints:7,stages:9,selected_providers:126},qualification:"Fresh static current-source,exact-delta,metadata,API and custody checks only. No historical suite,scalar enumeration,original transcript,archive,opaque body,Lean or native process is executed.",original_requests:0,archive_requests:0,native_processes:0,ref_mutations:0};
};
