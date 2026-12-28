"use strict";
module.exports = function checkCurrent(I,H) {
const results=[], memo=new Map();
const canon=x=>JSON.stringify((function s(v){if(Array.isArray(v))return v.map(s);if(v&&typeof v==="object")return Object.fromEntries(Object.keys(v).sort().map(k=>[k,s(v[k])]));return v;})(x));
const eq=(a,b)=>canon(a)===canon(b);
const check=(id,ok,detail)=>{results.push({id,pass:!!ok,...(detail===undefined?{}:{detail})});return !!ok;};
const pin=t=>{if(!memo.has(t))memo.set(t,H(t));return memo.get(t);};
const body=id=>I.bodies[I.references[id].body_id];
const text=p=>body(I.maps.current[p]);
const base=p=>body(I.maps.baseline[p]);
const json=p=>JSON.parse(text(p));
const prior=p=>JSON.parse(base(p));
const ref=id=>I.references[id];
const pick=(x,ks)=>Object.fromEntries(ks.map(k=>[k,x[k]]));
const P=["bytes","sha256","git_blob"];
function literal(s,name){const m=new RegExp("^"+name+"\\s*=\\s*","m").exec(s);if(!m)throw Error("Missing literal "+name);let i=m.index+m[0].length,start=i,quote=null,escape=false,depth=0;for(;i<s.length;i++){const c=s[i];if(quote){if(escape)escape=false;else if(c==="\\")escape=true;else if(c===quote)quote=null;continue;}if(c==='"'||c==="'"){quote=c;continue;}if(c==="["||c==="{")depth++;else if(c==="]"||c==="}"){depth--;if(depth===0)return JSON.parse(s.slice(start,i+1));}}throw Error("Unclosed literal "+name);}
const C=text("prepare_next_history_gate.py"), B=base("prepare_next_history_gate.py");
const scope=json("scope.json"), union=json("PROVIDER_UNION133.json"), old=prior("PROVIDER_UNION132.json");
const contract=JSON.parse(body(I.maps.extra.bound_contract)), binding=JSON.parse(body(I.maps.extra.bound_binding));
const tree=Object.fromEntries(I.metadata.current_tree.tree.map(x=>[x.path,x]));
const prefix=I.config.prefix, leaf=p=>tree[p], roles=contract.roles;
for(const [id,r]of Object.entries(I.references))check("whole-reference:"+id,eq(pin(body(id)),r.pin));
check("actual-executable-commit",I.metadata.current_commit.sha===I.config.source_core&&I.metadata.current_commit.tree.sha===I.config.source_tree);
check("actual-binding-parent",I.metadata.binding_commit.sha===I.config.binding&&I.metadata.binding_commit.parents.length===1&&I.metadata.binding_commit.parents[0].sha===I.config.source_core);
check("author-final-identity",I.metadata.author_commit.sha===I.config.author_final&&I.metadata.author_commit.tree.sha===I.config.author_tree);
check("current-tree-complete",I.metadata.current_tree.sha===I.config.source_subtree&&I.metadata.current_tree.truncated===false);
for(const [p,f]of Object.entries(json("CORE_MANIFEST.json").files)){const l=leaf(p);check("actual-core-leaf:"+p,!!l&&l.type==="blob"&&l.mode==="100644"&&l.size===f.bytes&&l.sha===f.git_blob);}
const inputs=literal(C,"INPUT_PINS");
check("exact-current-input-count",Object.keys(inputs).length===86);
check("exact-current-role-count",Object.keys(roles).length===89);
for(const [p,f]of Object.entries(inputs)){check("input-body-pin:"+p,eq(pin(text(p)),f));const l=leaf(p);check("input-actual-leaf:"+p,!!l&&l.sha===f.git_blob&&l.size===f.bytes&&l.mode==="100644");}
for(const [role,r]of Object.entries(roles)){const p=r.path.startsWith(prefix+"/")?r.path.slice(prefix.length+1):r.path;check("role-body:"+role,eq(pin(text(p)),pick(r,P)));const l=leaf(p);check("role-actual-leaf:"+role,!!l&&l.sha===r.git_blob&&l.size===r.bytes&&l.mode==="100644"&&l.type==="blob");check("role-binding:"+role,eq(binding.roles[role],r));}
check("binding-input-map",eq(binding.input_pins,inputs));
for(const name of ["CONTROL_FILES","EXECUTABLE_INPUT_FILES"]){const paths=literal(C,name);check(name+":unique",new Set(paths).size===paths.length);for(const p of paths)check(name+":"+p,!!I.maps.current[p]&&!!leaf(p)&&leaf(p).sha===pin(text(p)).git_blob);}


const delta=json("PROGRAM_DELTA.json"), frameCounts=[49,38,2,2,6];
for(let n=0;n<delta.pairs.length;n++){const p=delta.pairs[n],before=base(p.baseline_path),after=text(p.path);check("program-baseline-pin:"+p.path,eq(pin(before),pick(p.baseline,P)));check("program-current-pin:"+p.path,eq(pin(after),p.current_pin));check("frame-count:"+p.path,p.frames.length===frameCounts[n]);let s=before,history=[];for(const [i,f]of p.frames.entries()){const positions=[];for(let at=0;(at=s.indexOf(f.before,at))>=0;at+=f.before.length)positions.push(at);check("frame-occurrences:"+p.path+":"+i,positions.length===f.count);const post=positions.map((at,j)=>at+j*(f.after.length-f.before.length));for(let j=positions.length-1;j>=0;j--)s=s.slice(0,positions[j])+f.after+s.slice(positions[j]+f.before.length);history.push({f,post});}check("complete-forward:"+p.path,s===after);for(let i=history.length-1;i>=0;i--){const {f,post}=history[i];for(let j=post.length-1;j>=0;j--){check("inverse-window:"+p.path+":"+i+":"+j,s.slice(post[j],post[j]+f.after.length)===f.after);s=s.slice(0,post[j])+f.before+s.slice(post[j]+f.after.length);}}check("complete-position-aware-inverse:"+p.path,s===before);}
function blocks(s,regex){const ms=[...s.matchAll(regex)];return ms.map((m,i)=>({declaration:m[0],text:s.slice(m.index,ms[i+1]?.index??s.length)}));}
const bc=blocks(B,/^(?:def|class) [^\n]+/gm),cc=blocks(C,/^(?:def|class) [^\n]+/gm),fn=json("FUNCTION_BINDINGS.json");
check("controller-block-count",bc.length===28&&cc.length===28&&fn.blocks.length===28);
let literalBlocks=0;for(let i=0;i<bc.length;i++){const x=bc[i],y=cc[i],r=fn.blocks[i];check("controller-declaration:"+i,x.declaration===y.declaration&&x.declaration.startsWith(r.declaration));check("controller-block-pins:"+i,eq(pin(x.text),r.before)&&eq(pin(y.text),r.after));check("controller-block-literal-flag:"+i,r.literal===(x.text===y.text));if(x.text===y.text)literalBlocks++;}
check("controller-literal-blocks",literalBlocks===23&&fn.literal_blocks===23);
const bg=bc.find(x=>x.declaration==="class NativeGate:"),cg=cc.find(x=>x.declaration==="class NativeGate:");
const bm=blocks(bg.text,/^    def [^\n]+/gm),cm=blocks(cg.text,/^    def [^\n]+/gm);bm[bm.length-1].text=bm.at(-1).text.trimEnd()+"\n";cm[cm.length-1].text=cm.at(-1).text.trimEnd()+"\n";check("native-method-count",bm.length===7&&cm.length===7);
let lm=0;for(let i=0;i<bm.length;i++){const r=fn.native_methods[i];check("native-method:"+i,bm[i].declaration===cm[i].declaration&&eq(pin(bm[i].text),r.before)&&eq(pin(cm[i].text),r.after)&&r.literal===(bm[i].text===cm[i].text));if(bm[i].text===cm[i].text)lm++;}
check("native-five-literal-methods",lm===5);
const stage=C.slice(C.indexOf("    def stage("),C.indexOf("    def execute(",C.indexOf("    def stage(")));
check("strict-stage-full5290",eq(pin(stage),{bytes:5290,sha256:"70080dd2d6620a526914134aa1823674e0bb9be56857b2817c4f62e409ff6edc",git_blob:"c42ff67d89c91817eccde743721f1a97c8fcdb7d"}));
check("literal-validator14690",text("validate_received_originals.py")===base("validate_received_originals.py")&&pin(text("validate_received_originals.py")).bytes===14690);
const rest=json("RESTORATION_DELTA.json");check("seventeen-inherited-restorers",rest.inherited_restorers.length===17);
for(const p of rest.inherited_restorers){const name=typeof p==="string"?p:p.path;check("inherited-restorer:"+name,text(name)===base(name));}
const md=json("METADATA_DELTA.json");
for(const p of md.pairs){check("complete-metadata-before:"+p.path,eq(prior(p.path),p.before)&&eq(pin(base(p.path)),p.before_pin));check("complete-metadata-after:"+p.path,eq(json(p.path),p.after)&&eq(pin(text(p.path)),p.after_pin));check("metadata-inverse:"+p.path,eq(JSON.parse(JSON.stringify(p.before)),prior(p.path)));}
check("complete-scope-before",eq(md.scope_before,prior("scope.json")));
check("complete-scope-after",eq(md.scope_after,scope));


const expectedModules=literal(C,"EXPECTED_MODULES"),expectedEndpoints=literal(C,"EXPECTED_ENDPOINTS");
check("fixed-seven-scope",scope.new_module_count===7&&scope.new_endpoint_count===16&&scope.new_native_stages===21&&scope.old_module_count===133&&scope.provider_union_count===133&&scope.portable_provider_ready_count===133);
check("fixed-seven-order",eq(expectedModules,scope.targets.map(t=>t.module))&&eq(expectedEndpoints,scope.targets.flatMap(t=>t.endpoints))&&expectedEndpoints.length===16);
check("target-descriptor",pin(canon(scope.targets)).sha256===contract.target_descriptor_sha256&&C.includes('TARGET_DESCRIPTOR_SHA="'+contract.target_descriptor_sha256+'"'));
check("current-contract-schema",contract.required_report_schema==="p196-next-seven-return-frontier-control-review-v1"&&contract.required_status==="CONTROL_SOURCE_PASS_NATIVE_PENDING"&&contract.reviewed_commit===I.config.source_core);
check("current-contract-counts",contract.old_module_count===133&&contract.new_module_count===7&&contract.new_endpoint_count===16&&contract.new_native_stages===21);
check("unarmed-source",scope.status==="PREPARED_CURRENT_CONTROLS_PENDING"&&["source_commit","activation_base","root_control_review","independent_control_review"].every(k=>scope[k]===null));
check("scope-receiving-ready",scope.received_zero_arm_incoming_restoration_binding_pending===false&&scope.origin_cache_snapshot_binding_pending===false&&eq(scope.pending133_dependencies,[]));
check("union133-counts",union.provider_count===133&&union.ready_provider_count===133&&union.providers.length===133&&union.source_object_files===266&&union.ready_source_object_files===266);
check("union132-prefix",eq(union.providers.slice(0,132),old.providers)&&eq(union.order.slice(0,132),old.order));
check("union133-unique",new Set(union.order).size===133&&eq(union.order,union.providers.map(r=>r.module)));
const added=union.providers[132],acceptedName="P196.Actual196NongrowthAdjacency.ZeroArmIncomingObstructions";
check("accepted-import-only",added.module===acceptedName&&added.accepted_proof_replay_allowed===false&&!expectedModules.includes(acceptedName)&&scope.old_builds===0&&scope.old_replays===0);
const project=json("PROJECT_CLOSURE.json"),projection=union.providers.map(r=>pick(r,["module","imports","source","object","restoration","accepted_key","acceptance_kind"]));
check("all133-seven-field-projection",eq(project.old_modules,projection));
check("project-counts",project.old_module_count===133&&project.new_module_count===7&&project.new_endpoint_count===16&&project.new_native_stages===21);
const allRows=[...union.providers,...scope.targets],order=allRows.map(r=>r.module),edges=Object.fromEntries(allRows.map(r=>[r.module,r.imports.filter(d=>d.startsWith("P196."))]));
check("project-exact140-order",order.length===140&&new Set(order).size===140&&eq(project.project_order,order));
check("project-exact274-P196-edges",Object.values(edges).reduce((n,a)=>n+a.length,0)===274&&eq(project.project_edges,edges));
const at=Object.fromEntries(order.map((m,i)=>[m,i]));for(const r of allRows)for(const d of r.imports.filter(d=>d.startsWith("P196.")))check("dependency:"+r.module+"<-"+d,at[d]!==undefined&&at[d]<at[r.module]);
check("new-project-rows",eq(project.new_modules,scope.targets.map(t=>pick(t,["module","imports","endpoints"]))));
const inv=json("FULL_TYPE_INVENTORY.json"),oldInv=prior("FULL_TYPE_INVENTORY.json"),allow=json("SOURCE_REVIEW_SCHEMA_ALLOWLIST.json");
check("inventory-counts",inv.new_module_count===7&&inv.new_endpoint_count===16&&inv.modules.length===7);
check("all-source-adapter-labels",allow.schema==="p196-next-seven-source-review-schema-allowlist-v1"&&C.includes(allow.schema)&&text("source_review_contract.py").includes(allow.schema));
for(const [i,t]of scope.targets.entries()){
 const name=t.module.split(".").pop(),local=p=>p.slice(prefix.length+1),src=text(local(t.source_path)),aud=text(local(t.audit_path)),rv=json(t.original_source_review.local_file),api=json("source-api/"+name+"/API_BINDINGS.json"),iv=inv.modules[i],oldT=prior("scope.json").targets.find(x=>x.module===t.module),oldIv=oldInv.modules.find(x=>x.module===t.module);
 check("source-pin:"+name,eq(pin(src),{bytes:t.source_bytes,sha256:t.source_sha256,git_blob:t.source_git_blob}));
 check("audit-pin:"+name,eq(pin(aud),{bytes:t.audit_bytes,sha256:t.audit_sha256,git_blob:t.audit_git_blob}));
 check("genuine-pin:"+name,eq(pin(text(t.original_source_review.local_file)),pick(t.original_source_review,P)));
 check("current-source-imports:"+name,eq([...src.matchAll(/^import (\S+)$/gm)].map(m=>m[1]),t.imports));
 check("source-status:"+name,rv.schema==="p196-independent-source-api-review-v1"&&rv.status==="SOURCE_API_PASS_NATIVE_PENDING"&&rv.native_acceptance===false&&rv.checks_failed===0&&eq(rv.blockers,[])&&rv.reviewed_commit===t.source_origin_commit);
 for(const role of ["source","audit"]){const aliases=role==="source"?["source_origin_commit","source_snapshot","source_origin"]:["audit_origin_commit","audit_snapshot","audit_origin"];const values=aliases.filter(k=>k in rv).map(k=>rv[k]);if(rv[role].commit!==undefined)values.push(rv[role].commit);check("strict-origin-alias:"+name+":"+role,values.length>0&&values.every(v=>typeof v==="string"&&v===t[role+"_origin_commit"])&&rv[role].path===t[role+"_origin_path"]&&rv[role].bytes===t[role+"_bytes"]&&rv[role].sha256===t[role+"_sha256"]);const blobs=["git_blob","git_blob_sha1"].filter(k=>k in rv[role]).map(k=>rv[role][k]);check("strict-git-alias:"+name+":"+role,blobs.length>0&&blobs.every(v=>v===t[role+"_git_blob"]));}
 const publics=[...src.matchAll(/^theorem ([A-Za-z0-9_]+)\b/gm)],ex=[...aud.matchAll(/^example\b/gm)];
 check("complete-public-set:"+name,eq(publics.map(m=>t.module+"."+m[1]),t.endpoints)&&ex.length===t.endpoints.length);
 check("numeric-import-count:"+name,Number.isInteger(rv.explicit_imported_types)&&rv.explicit_imported_types===t.endpoints.length&&allow.explicit_imported_types_representation_per_module[t.module]==="exact-count");
 for(let j=0;j<t.endpoints.length;j++){const ep=t.endpoints[j],pm=publics[j],am=ex[j],raw=src.slice(pm.index+pm[0].length,src.indexOf(":=",pm.index+pm[0].length)),araw=aud.slice(am.index+am[0].length,aud.indexOf(":=",am.index+am[0].length));
 for(const [map,wanted]of [["raw_public_types",raw],["raw_expanded_types",araw],["full_public_types",raw.trim()],["full_expanded_types",araw.trim()]])check("full-map:"+ep+":"+map,iv[map][ep]===wanted&&rv[map][ep]===wanted&&api[map][ep]===wanted&&oldIv[map][ep]===wanted);
 check("source-audit-type:"+ep,raw.trim()===araw.trim());
 check("caller-map:"+ep,eq(iv.argument_order[ep],t.argument_order[ep])&&eq(rv.argument_order[ep],t.argument_order[ep])&&eq(api.argument_order[ep],t.argument_order[ep])&&iv.explicit_argument_counts[ep]===t.argument_order[ep].length&&rv.explicit_argument_counts[ep]===t.argument_order[ep].length);
 }
 check("literal-original-audit:"+name,t.audit_origin_commit===oldT.audit_origin_commit&&t.audit_origin_path===oldT.audit_origin_path&&t.audit_sha256===oldT.audit_sha256&&t.audit_git_blob===oldT.audit_git_blob);
 if(i>0)check("six-unchanged-authorities:"+name,["source_origin_commit","source_origin_path","source_bytes","source_sha256","source_git_blob"].every(k=>t[k]===oldT[k])&&eq(t.original_source_review,oldT.original_source_review));
 check("source-and-audit-axiom-prints:"+name,eq([...src.matchAll(/^#print axioms (\S+)$/gm)].map(m=>m[1]),t.source_axiom_commands)&&eq([...aud.matchAll(/^#print axioms (\S+)$/gm)].map(m=>m[1]),t.audit_axiom_commands));
}
check("current-task14-only",scope.targets[0].source_origin_commit==="709d12001c07c661abdf2c8de66489ba1fd8daaa"&&scope.targets[0].original_source_review.commit==="faea681581de936cfc85cade3644642cbabc26fc");


const cache=json("GIT_ORIGIN_CACHE_MANIFEST.json"),oldCache=prior("GIT_ORIGIN_CACHE_MANIFEST.json"),cb=json("ORIGIN_CACHE_BINDING.json"),cacheBy=Object.fromEntries(cache.entries.map(e=>[e.original_commit+":"+e.original_path,e]));
check("cache-fixed-counts",cache.entries.length===641&&Object.keys(cache.original_api_commits).length===164&&cache.entries.filter(e=>e.content_kind==="opaque_binary").length===55&&Object.keys(cacheBy).length===641);
check("cache-reader-count-labels",text("git_origin_cache.py").includes("ADDRESS_COUNT, ORIGIN_COUNT, OPAQUE_COUNT = 641, 164, 55")&&text("git_origin_cache.py").includes('CACHE_PREFIX = "'+prefix+'/origin-cache"'));
check("cache-binding-status",cb.schema==="p196-git-origin-cache-binding-v1"&&cb.status==="ACTUAL_DATA_SNAPSHOT_BOUND"&&text("git_origin_cache.py").includes('"ACTUAL_DATA_SNAPSHOT_BOUND"'));
check("cache-binding-manifest",eq(pick(cb.manifest_origin,P),pin(text("GIT_ORIGIN_CACHE_MANIFEST.json")))&&cb.manifest_origin.commit===cb.snapshot_commit&&cb.cache_prefix===prefix+"/origin-cache");
check("actual-DATA-commit",I.metadata.data.commits[cb.snapshot_commit].tree.sha===cb.snapshot_tree&&I.metadata.data.commits[cb.snapshot_commit].parents[0].sha==="22daacd25e2bfab3be809e9a74044ddb56905c51");
let dt=cb.snapshot_tree;for(const [i,e]of cb.snapshot_cache_path_chain.entries()){const actual=I.metadata.data.trees[e.tree].tree.find(x=>x.path===e.path);check("actual-DATA-path:"+i,e.tree===dt&&actual&&actual.sha===e.sha&&actual.mode==="040000"&&actual.type==="tree");dt=e.sha;}check("actual-DATA-cache-tree",dt===cb.snapshot_cache_tree&&leaf("origin-cache").sha===dt);
for(const e of oldCache.entries){const current=cacheBy[e.original_commit+":"+e.original_path];check("literal-inherited-cache:"+e.original_commit+":"+e.original_path,eq(current,{...e,cache_path:prefix+"/origin-cache/"+e.original_commit+"/"+e.original_path}));}
for(const [id,record]of Object.entries(oldCache.original_api_commits))check("literal-inherited-origin:"+id,eq(cache.original_api_commits[id],record));
const oldCacheKeys=new Set(oldCache.entries.map(e=>e.original_commit+":"+e.original_path)),newEntries=cache.entries.filter(e=>!oldCacheKeys.has(e.original_commit+":"+e.original_path));
check("cache-exact-fourteen-additions",newEntries.length===14&&eq(newEntries,json("METADATA_DELTA.json").cache_delta.actual_additions));
for(const [i,e]of cache.entries.entries()){const expected=e.expected,l=leaf(e.cache_path.slice(prefix.length+1)),root=cache.original_api_commits[e.original_commit].tree.sha;check("cache-actual-leaf:"+i,l&&l.type==="blob"&&l.mode==="100644"&&l.sha===expected.git_blob_sha1&&l.size===expected.bytes);check("cache-path-address:"+i,e.cache_path===prefix+"/origin-cache/"+e.original_commit+"/"+e.original_path&&e.original_root_tree===root);let treeSha=root;for(const [j,n]of e.original_path_chain.entries()){check("cache-origin-chain:"+i+":"+j,n.parent_tree_sha===treeSha&&n.path===e.original_path.split("/")[j]&&(j===e.original_path_chain.length-1?n.mode==="100644"&&n.type==="blob"&&n.sha===expected.git_blob_sha1&&n.size===expected.bytes:n.mode==="040000"&&n.type==="tree"));treeSha=n.sha;}check("cache-origin-leaf:"+i,eq(pick(e.original_leaf,["path","mode","type","sha","size"]),pick(e.original_path_chain.at(-1),["path","mode","type","sha","size"])));}
for(const e of newEntries){const actualCommit=I.metadata.origins.commits[e.original_commit];check("fresh-origin-commit:"+e.original_commit+":"+e.original_path,actualCommit.sha===e.original_commit&&actualCommit.tree.sha===e.original_root_tree);for(const [j,n]of e.original_path_chain.entries()){const actual=I.metadata.origins.trees[n.parent_tree_sha].tree.find(x=>x.path===n.path);check("fresh-origin-path:"+e.original_path+":"+j,actual&&eq(pick(actual,["path","mode","type","sha","size"]),pick(n,["path","mode","type","sha","size"])));}if(e.content_kind==="utf8"){const id=I.maps.origins[e.original_commit+":"+e.original_path];check("new-ordinary-whole-body:"+e.original_path,eq(pin(body(id)),{bytes:e.expected.bytes,sha256:e.expected.sha256,git_blob:e.expected.git_blob_sha1}));}else check("new-opaque-unread",e.original_path.endsWith("ZeroArmIncomingObstructions.olean")&&!I.maps.origins[e.original_commit+":"+e.original_path]);}
const physical=json("ORIGINAL_GIT_BINDINGS.json").grafts;check("physical-exact111",physical.length===111&&eq(json("ORIGINAL_GIT_BINDINGS.json"),prior("ORIGINAL_GIT_BINDINGS.json")));
for(const r of physical){const l=leaf(r.path);check("physical-current-leaf:"+r.path,l&&l.sha===r.git_blob&&l.size===r.bytes&&l.mode==="100644"&&l.type==="blob");}
for(const t of scope.targets){for(const role of ["source","audit"]){const e=cacheBy[t[role+"_origin_commit"]+":"+t[role+"_origin_path"]];check("target-cache:"+t.module+":"+role,e&&eq(pick(e.expected,["bytes","sha256"]),{bytes:t[role+"_bytes"],sha256:t[role+"_sha256"]})&&e.expected.git_blob_sha1===t[role+"_git_blob"]);}const r=t.original_source_review,e=cacheBy[r.commit+":"+r.path];check("genuine-cache:"+t.module,e&&e.expected.git_blob_sha1===r.git_blob&&e.expected.bytes===r.bytes&&e.expected.sha256===r.sha256);}


const plan=json("EXTRA_RECEIVED_ZERO_ARM_INCOMING_PLAN.json"),K=json("received-zero-arm-incoming-groups/run-52385031878/CASE.json"),provider=K.providers[0],g=plan.groups[0],R=text("restore_received_zero_arm_incoming.py");
const originText=o=>body(I.maps.origins[o.commit+":"+o.path]),descriptor=JSON.parse(originText(g.descriptor_origin)),admission=JSON.parse(body(I.maps.extra.admission));
check("actual133-Root-admission",admission.status==="ROOT_ADMITTED_RECEIVED_PROVIDER133"&&admission.retained_provider_count===133&&admission.previous_provider_count===132&&admission.new_provider_count===1&&admission.checks_failed===0);
check("admission-selected-object",added.module===admission.admitted_module&&eq(pick(added.object,P),pick(admission.object_origin,P))&&added.object.commit===g.carrier.commit);
check("restoration-plan-current",plan.schema==="p196-next-return-received-zero-arm-incoming-restoration-plan-v1"&&plan.status==="VERIFIED_RECEIVED_MEMBERS"&&eq(plan.module_order,[acceptedName])&&plan.groups.length===1);
check("restoration-exact-boundary",plan.provider_count_before===132&&plan.provider_count_after===133&&plan.extra_provider_count===1&&plan.source_object_files_before===264&&plan.source_object_files_added===2&&plan.source_object_files_after===266);
for(const k of ["original_endpoint_requests","accepted_proof_replays","native_processes","canonical_keys_created","trace_files_created","ref_mutations"])check("restore-zero-operation:"+k,plan[k]===0);
check("plan-caps",eq(plan.limits,{max_object_bytes:1370544,max_metadata_bytes:1048576,max_total_bytes:16777216})&&plan.measured_largest_object_bytes===1370544&&plan.measured_selected_and_descriptor_bytes<=16777216);
for(const [name,p]of [["PLAN_PIN","EXTRA_RECEIVED_ZERO_ARM_INCOMING_PLAN.json"],["BASE_UNION_PIN","PROVIDER_UNION132.json"],["COMPLETE_UNION_PIN","PROVIDER_UNION133.json"],["VALIDATOR_PIN","validate_received_originals.py"]])check("restorer-literal-pin:"+name,eq(literal(R,name),pin(text(p))));
check("plan-all-pins",eq(plan.base_union_pin,pin(text("PROVIDER_UNION132.json")))&&eq(plan.complete_union_pin,pin(text("PROVIDER_UNION133.json")))&&eq(plan.validator_pin,pin(text("validate_received_originals.py"))));
check("one-fixed-case",g.case_id==="run-52385031878"&&g.case_file==="received-zero-arm-incoming-groups/run-52385031878/CASE.json"&&eq(g.case_pin,pin(text(g.case_file)))&&K.providers.length===1&&provider.module===acceptedName&&K.selected_member_count===10&&g.selected_member_count===10);
check("case-historical132",K.original_old_module_count===132&&g.historical_context_provider_count===132&&eq(K.expected_old_objects,Object.fromEntries(old.providers.map(r=>[r.module,pick(r.object,["bytes","sha256"])]))));
check("descriptor-current-identity",descriptor.schema==="p196-verified-original-modules-receiving-v2"&&descriptor.status==="VERIFIED"&&descriptor.case_id===K.case_id&&eq(descriptor.module_order,[acceptedName])&&eq(descriptor.receiver,g.receiver_identity));
check("descriptor-complete-original",eq(descriptor.original,K.original)&&eq(g.original,K.original)&&eq(descriptor.original_partition,K.original_partition)&&eq(g.original_partition,K.original_partition)&&descriptor.original_source_packet_commit===K.original_source_packet_commit);
check("descriptor-full-acceptance",eq(descriptor.accepted_records,K.providers.map(p=>p.accepted_record))&&eq(descriptor.full_public_types,{[acceptedName]:provider.full_type}));
check("descriptor-old-context",descriptor.historical_context_provider_count===132&&descriptor.dependency_context_sha256===K.dependency_context_sha256&&eq(descriptor.expected_old_objects,K.expected_old_objects));
check("descriptor-carrier",eq(descriptor.carrier,g.carrier)&&g.carrier.commit==="98d5bbc1ffe0a8383d61bb6000081af51f866a2d"&&g.carrier.tree==="f2843f6a87fc30e940227fd19609cf47cd295792");
check("descriptor-original-three-receipts",descriptor.selected_member_count===10&&descriptor.original_stage_receipts===3&&descriptor.received_original_requests===1&&descriptor.accepted_proof_processes===0&&descriptor.native_processes===0&&descriptor.ref_mutations===0&&eq(descriptor.canonical_keys,{[acceptedName]:null}));
check("scope-descriptor",eq(scope.received_zero_arm_incoming_descriptor,g.descriptor_origin));
const expectedMembers={...K.shared_member_paths,...Object.fromEntries(Object.entries(provider.member_paths).map(([role,path])=>[acceptedName+"/"+role,path]))};
check("exact-ten-member-role-set",Object.keys(expectedMembers).length===10&&eq(Object.keys(g.carrier.members).sort(),Object.keys(expectedMembers).sort()));
let total=pin(originText(g.descriptor_origin)).bytes;
for(const [role,o]of Object.entries(g.carrier.members)){check("carrier-member-origin:"+role,o.commit===g.carrier.commit&&o.original_member===expectedMembers[role]&&o.path===K.output_prefix+"/members/"+expectedMembers[role]);const e=cacheBy[o.commit+":"+o.path];check("carrier-member-cache:"+role,e&&e.expected.bytes===o.bytes&&e.expected.sha256===o.sha256&&e.expected.git_blob_sha1===o.git_blob);check("carrier-member-cap:"+role,o.bytes>0&&o.bytes<=(role.endsWith("/object")?plan.limits.max_object_bytes:plan.limits.max_metadata_bytes));total+=o.bytes;}
check("exact-aggregate-restoration-bytes",total===plan.measured_selected_and_descriptor_bytes&&total<=plan.limits.max_total_bytes);
check("same-standalone-authority",provider.accepted_key===null&&provider.acceptance_kind==="ORIGINAL_STANDALONE_ACCEPTANCE_RECEIVED_GIT"&&added.accepted_key===null&&added.acceptance_kind===provider.acceptance_kind&&added.restoration==="received_zero_arm_incoming");
check("same-accepted-source-object",eq(provider.object,provider.accepted_record.object)&&eq(provider.object,pick(added.object,["bytes","sha256"]))&&eq(provider.source,pick(added.source,["bytes","sha256","git_blob"])));
check("accepted-five-full-endpoints",provider.endpoints.length===5&&eq(provider.endpoints,provider.accepted_record.endpoints)&&provider.accepted_record.explicit_imported_types===5);
for(const dep of provider.imports){const r=old.providers.find(x=>x.module===dep);check("received-direct-import:"+dep,!!r&&eq(provider.direct_dependency_pins[dep],{source:pick(r.source,["bytes","sha256"]),object:pick(r.object,["bytes","sha256"])}));}
const ctxOrigin=g.carrier.members.dependency_context,ctx=JSON.parse(originText(ctxOrigin));check("original-context-complete",pin(originText(ctxOrigin)).sha256===K.dependency_context_sha256&&ctx.old_module_count===132&&ctx.provider_union_count===132&&ctx.source_object_files===264&&Object.keys(ctx.dependencies).length===132);
for(const [module,row]of Object.entries(ctx.dependencies)){const r=old.providers.find(x=>x.module===module);check("historical-context-object:"+module,r&&eq(row.object,pick(r.object,["bytes","sha256"]))&&eq(row.source,pick(r.source,["bytes","sha256"]))&&row.object_relative_path===module.replaceAll(".","/")+".olean"&&row.source_relative_path===module.replaceAll(".","/")+".lean");}
const sorted=x=>JSON.parse(canon(x));for(let i=0;i<3;i++){const kind=["compile","replay","audit"][i],o=g.carrier.members[acceptedName+"/"+kind+"_receipt"],raw=originText(o),record=JSON.parse(raw),saved=provider.saved_stage_records[i],accept=provider.accepted_record.stage_receipts[i];check("receipt-whole-pin:"+kind,eq(pin(raw),pick(o,P))&&pin(raw).sha256===accept.sha256);check("receipt-saved-record:"+kind,eq(record,saved)&&record.module===acceptedName&&record.kind===kind&&record.status==="PASS"&&record.returncode===0&&record.failure===null&&!record.warning_seen&&!record.timed_out&&!record.interrupted);check("receipt-exact-serialization:"+kind,JSON.stringify(sorted(saved),null,2)+"\n"===raw);check("receipt-context:"+kind,record.dependency_context_sha256===K.dependency_context_sha256&&eq(record.source_hashes_before,record.source_hashes_after));check("receipt-object:"+kind,eq(record.object_hashes_after[acceptedName],provider.object)&&(kind==="compile"?record.object_hashes_before[acceptedName]===null:eq(record.object_hashes_before,record.object_hashes_after)));check("receipt-stage-order:"+kind,accept.name==="01-"+kind&&accept.status==="PASS");}
check("strict-current-axiom-guard",C.includes('assert all(set(v)<=ALLOWED for v in result.values()), "unapproved axiom"')&&C.includes('assert audit_axioms==compile_axioms')&&C.includes('assert set(compile_axioms)==set(target["endpoints"])'));
check("three-stages-before-acceptance",C.indexOf('compiled=self.stage(index,"compile",target)')<C.indexOf('self.stage(index,"replay",target)')&&C.indexOf('self.stage(index,"replay",target)')<C.indexOf('audited=self.stage(index,"audit",target)')&&C.indexOf('audited=self.stage(index,"audit",target)')<C.indexOf('accepted={"status":"STANDALONE_ACCEPTED_MODULE"'));
check("current-final-counts",C.includes("len(self.receipts)==21 and len(self.accepted)==7")&&C.includes('"endpoint_count":16,"explicit_imported_types":16')&&C.includes('"old_source_object_files_unchanged":266'));


const baselineInputs=literal(B,"INPUT_PINS"),newInputs=Object.keys(inputs).filter(k=>!(k in baselineInputs)),changedInputs=Object.keys(baselineInputs).filter(k=>!eq(inputs[k],baselineInputs[k]));
check("exact-four-input-additions",eq(newInputs,["PROVIDER_UNION133.json","restore_received_zero_arm_incoming.py","EXTRA_RECEIVED_ZERO_ARM_INCOMING_PLAN.json","received-zero-arm-incoming-groups/run-52385031878/CASE.json"]));
check("exact-seven-pin-updates",eq(changedInputs,["PROJECT_CLOSURE.json","FULL_TYPE_INVENTORY.json","git_origin_cache.py","ORIGIN_CACHE_BINDING.json","GIT_ORIGIN_CACHE_MANIFEST.json","SOURCE_REVIEW_SCHEMA_ALLOWLIST.json","source_review_contract.py"]));
check("all75-other-input-pins-literal",Object.keys(baselineInputs).filter(k=>eq(inputs[k],baselineInputs[k])).length===75);
const arrays={};for(const m of C.matchAll(/^(EXPECTED_\w+)\s*=([^\n]*)/gm)){if(m[2].trim().startsWith("["))arrays[m[1]]=literal(C,m[1]);else if(/^[A-Z0-9_+ ]+$/.test(m[2]))arrays[m[1]]=m[2].split("+").flatMap(n=>{if(!arrays[n.trim()])throw Error("Unknown array "+n);return arrays[n.trim()];});}
check("complete133-controller-provider-order",eq(arrays.EXPECTED_OLD_MODULES,union.order)&&eq(arrays.EXPECTED_UNION132_MODULES,old.order));
for(const n of [104,110,111,114,117,118,119,122,123,124,126,129,132]){const key=n===104?"EXPECTED_BASE104_MODULES":"EXPECTED_UNION"+n+"_MODULES",u=json("PROVIDER_UNION"+n+".json");check("historical-provider-boundary:"+n,u.providers.length===n&&eq(u.order,arrays[key]));}
for(const [key,value]of Object.entries(scope)){if(key.endsWith("_restoration_binding_pending")||key==="origin_cache_snapshot_binding_pending")check("scope-ready-latch:"+key,value===false);if(/^pending\d+_dependencies$/.test(key))check("scope-empty-pending:"+key,eq(value,[]));}
const receiverStatus="VERIFIED_RECEIVED_ZERO_ARM_INCOMING_DATA_ONLY";
check("same-restoration-status-producer-consumers",R.includes('"status": "'+receiverStatus+'"')&&C.split('["status"]=="'+receiverStatus+'"').length-1===2);
check("no-receiver-network-native-in-new-restorer",!/(?:import requests|import urllib|subprocess|urlopen|urlretrieve|https?:\/\/)/.test(R.replace(/No original endpoint, subprocess, proof replay[^\n]*/,"")));
check("restorer-exact-context-no-overwrite",R.includes('require(not path.exists() and not path.is_symlink(), "Refuse overwrite")')&&R.includes('with path.open("xb")')&&R.includes('require(not any(parent.is_symlink() for parent in path.parents)')&&R.includes('path.chmod(0o444)'));
check("old132-snapshot-preserved",C.includes('old132_snapshot=canonical_json(old)')&&C.includes('canonical_json({m:old[m] for m in EXPECTED_UNION132_MODULES})==old132_snapshot'));
check("no-accepted-target-overlap",C.includes('assert module not in old and module not in EXPECTED_MODULES')&&new Set([...union.order,...expectedModules]).size===140);
check("two-distinct-controls",contract.controls_required.join(",")==="root,independent"&&contract.distinct_reviewer_strings_required===true&&contract.excluded_runtime_author_agent==="/root/verification_access"&&C.includes('root_control_review')&&C.includes('independent_control_review'));
check("binding-only-five-documentary-files",I.metadata.binding_compare.files.length===5&&I.metadata.binding_compare.files.filter(x=>x.status==="modified").length===2&&I.metadata.binding_compare.files.filter(x=>x.status==="added").length===3&&I.metadata.binding_compare.files.every(x=>!x.filename.endsWith(".py")&&!x.filename.endsWith(".yml.txt")&&!x.filename.includes("/sources/")));
const readiness=JSON.parse(body(I.maps.extra["READINESS.json"]));check("bound-current-readiness",readiness.source_commit===I.config.source_core&&readiness.status==="ACTUAL133_CURRENT_CONTROLS_PENDING"&&readiness.source_identity_binding_pending===false&&readiness.activation_allowed===false&&readiness.scope_frozen===false&&readiness.root_control_pending===true&&readiness.independent_control_pending===true);
check("historical-intake-prose-is-not-runtime-input",!C.includes("SOURCE_INTAKE.json")&&!Object.values(roles).some(r=>r.path.endsWith("/SOURCE_INTAKE.json"))&&json("INHERITANCE.json").old_controls_current_approval===false);
check("resource-flags-literal",C.includes('"-j1"')&&C.includes('"-DautoImplicit=false"')&&C.includes('"-DElab.async=false"')&&C.includes('"-DwarningAsError=true"')&&text("restore_union91.py").includes("4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9")&&C.includes('self.checker=self.bound["toolchain"]["checker"]["path"]'));
const wf=text("research-serotine95-next-history.yml.txt");check("all-workflow-paths-current",!wf.includes("actual196-next-eight-return-frontier-union132-native-preparation")&&wf.includes(prefix+"/restore_received_zero_arm_incoming.py")&&wf.includes(prefix+"/prepare_next_history_gate.py"));
check("prepared-scope-five-only-freeze",eq(contract.freeze_fields,["status","source_commit","activation_base","root_control_review","independent_control_review"]));


const failed=results.filter(r=>!r.pass);return {schema:"p196-native117-current-seven-operational-checks-v1",reviewed_commit:I.config.source_core,checks_passed:results.length-failed.length,checks_failed:failed.length,failed,checks:results,action_boundary:{candidate_execution:0,native_processes:0,parser_invocations:0,original_requests:0,archive_requests:0,opaque_body_reads:0,ref_mutations:0}};};
