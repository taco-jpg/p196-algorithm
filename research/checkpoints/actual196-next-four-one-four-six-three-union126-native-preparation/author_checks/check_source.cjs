"use strict";
function checkData(c){
 const {I,H,ok,eq,get,J,B}=c,scope=J("scope.json"),contract=J("CONTROL_REVIEW_CONTRACT.json"),project=J("PROJECT_CLOSURE.json"),union=J("PROVIDER_UNION126.json"),inventory=J("FULL_TYPE_INVENTORY.json"),manifest=J("GIT_ORIGIN_CACHE_MANIFEST.json"),oldManifest=JSON.parse(B("GIT_ORIGIN_CACHE_MANIFEST.json")),binding=J("ORIGIN_CACHE_BINDING.json"),body=get("prepare_next_history_gate.py"),oldBody=B("prepare_next_history_gate.py");
 const names=["NineFourteenTenTwelveReturnFrontier","OneFourSixThreeIncoming","TenThreeTwelveZeroObstruction","OneFourSixThreeDiagonalSelection"].map(x=>"P196.Actual196NongrowthAdjacency."+x);
 const canonical=v=>v===null||typeof v!=="object"?JSON.stringify(v):Array.isArray(v)?"["+v.map(canonical).join(",")+"]":"{"+Object.keys(v).sort().map(k=>JSON.stringify(k)+":"+canonical(v[k])).join(",")+"}";
 ok("four fixed modules in topological order",eq(scope.targets.map(t=>t.module),names));
 ok("scope4/9/12/126",scope.new_module_count===4&&scope.new_endpoint_count===9&&scope.new_native_stages===12&&scope.old_module_count===126&&scope.provider_union_count===126);
 ok("unarmed scope",scope.status==="PREPARED_CURRENT_CONTROLS_PENDING"&&["source_commit","activation_base","root_control_review","independent_control_review"].every(k=>scope[k]===null));
 ok("Task33/42 outside subset",scope.task33_selected_or_imported===false&&scope.task42_selected_or_imported===false&&scope.task42_acceptance_separate===true&&scope.provider_append_required===false);
 ok("nine endpoints2/3/3/1",eq(scope.targets.map(t=>t.endpoints.length),[2,3,3,1])&&scope.prospective_selected_provider_count===130);
 const sha=H(canonical(scope.targets)).sha256;ok("current target descriptor",body.includes('TARGET_DESCRIPTOR_SHA="'+sha+'"')&&contract.target_descriptor_sha256===sha);
 const pins=JSON.parse(body.match(/^INPUT_PINS=(\{[\s\S]*?^\})/m)[1]),oldPins=JSON.parse(oldBody.match(/^INPUT_PINS=(\{[\s\S]*?^\})/m)[1]);
 ok("74 same pin keys",Object.keys(pins).length===74&&eq(Object.keys(pins),Object.keys(oldPins)));
 for(const [n,p]of Object.entries(pins))ok("whole input "+n,eq(H(get(n)),p));
 ok("seven changed input pins",eq(Object.keys(pins).filter(n=>!eq(pins[n],oldPins[n])),["PROJECT_CLOSURE.json","FULL_TYPE_INVENTORY.json","git_origin_cache.py","ORIGIN_CACHE_BINDING.json","GIT_ORIGIN_CACHE_MANIFEST.json","SOURCE_REVIEW_SCHEMA_ALLOWLIST.json","source_review_contract.py"]));
 ok("literal admitted126 union",get("PROVIDER_UNION126.json")===B("PROVIDER_UNION126.json")&&union.provider_count===126&&union.providers.length===126&&union.source_object_files===252);
 const projection=union.providers.map(r=>Object.fromEntries(["module","imports","source","object","restoration","accepted_key","acceptance_kind"].map(k=>[k,r[k]])));
 for(let i=0;i<126;i++)ok("seven-field projection "+i,eq(project.old_modules[i],projection[i]));
 ok("baseline126 projection literal",eq(project.old_modules,JSON.parse(B("PROJECT_CLOSURE.json")).old_modules));
 ok("four exact new graph rows",eq(project.new_modules,scope.targets.map(t=>({module:t.module,imports:t.imports,endpoints:t.endpoints}))));
 ok("130 graph nodes",eq(project.project_order,union.order.concat(names))&&new Set(project.project_order).size===130);
 ok("247 graph edges",Object.values(project.project_edges).reduce((n,a)=>n+a.length,0)===247);
 const seen=new Set();for(const r of union.providers.concat(scope.targets)){ok("P196-only exact edge "+r.module,eq(project.project_edges[r.module],r.imports.filter(x=>x.startsWith("P196."))));ok("ordered edge "+r.module,project.project_edges[r.module].every(d=>seen.has(d)));seen.add(r.module);}
 ok("no unselected import",eq(project.unselected_dependencies,[])&&eq(project.standard_modules,["Std"]));
 ok("project counts and complete union pin",project.old_module_count===126&&project.new_module_count===4&&project.new_endpoint_count===9&&project.new_native_stages===12&&eq(project.provider_union_pin,H(get("PROVIDER_UNION126.json"))));
 ok("current inventory counts",inventory.new_module_count===4&&inventory.new_endpoint_count===9&&eq(inventory.modules.map(x=>x.module),names));
 const schemas=J("SOURCE_REVIEW_SCHEMA_ALLOWLIST.json");ok("exact adapter/controller/allowlist schema",schemas.schema==="p196-next-four-source-review-schema-allowlist-v1"&&body.includes('schemas["schema"]=="'+schemas.schema+'"')&&get("source_review_contract.py").includes('schemas["schema"] == "'+schemas.schema+'"'));
 ok("only standard reports",eq(schemas.allowed,["p196-independent-source-api-review-v1"])&&eq(Object.keys(schemas.per_module),names));
 ok("actual origin-cache status/schema",binding.schema==="p196-git-origin-cache-binding-v1"&&binding.status==="ACTUAL_DATA_SNAPSHOT_BOUND"&&get("git_origin_cache.py").includes('self.binding["status"] == "'+binding.status+'"')&&get("git_origin_cache.py").includes('self.binding["schema"] == "'+binding.schema+'"'));
 ok("actual DATA metadata",binding.snapshot_actual_metadata.sha===binding.snapshot_commit&&binding.snapshot_actual_metadata.tree.sha===binding.snapshot_tree&&scope.actual_data_snapshot===binding.snapshot_commit);
 ok("exact cache529/123/48",manifest.entries.length===529&&Object.keys(manifest.original_api_commits).length===123&&manifest.entries.filter(e=>e.content_kind==="opaque_binary").length===48&&get("git_origin_cache.py").includes("ADDRESS_COUNT, ORIGIN_COUNT, OPAQUE_COUNT = 529, 123, 48"));
 ok("complete manifest pin",eq(Object.fromEntries(["bytes","sha256","git_blob"].map(k=>[k,binding.manifest_origin[k]])),H(get("GIT_ORIGIN_CACHE_MANIFEST.json")))&&binding.manifest_origin.commit===binding.snapshot_commit);
 for(let i=0;i<517;i++)ok("literal inherited address "+i,eq({...manifest.entries[i],cache_path:oldManifest.entries[i].cache_path},oldManifest.entries[i]));
 for(const [k,v]of Object.entries(oldManifest.original_api_commits))ok("literal115 origin "+k,eq(manifest.original_api_commits[k],v));
 const desired=new Set(scope.targets.flatMap(t=>[t.source_origin_commit+"\0"+t.source_origin_path,t.audit_origin_commit+"\0"+t.audit_origin_path,t.original_source_review.commit+"\0"+t.original_source_review.path]));
 ok("twelve precise ordinary additions",desired.size===12&&manifest.entries.slice(517).every(e=>desired.has(e.original_commit+"\0"+e.original_path)&&e.content_kind==="utf8"));
 const cacheTree=J("ACTUAL_CACHE_TREE.json"),leaves=new Map(cacheTree.actual_tree.tree.filter(e=>e.type==="blob").map(e=>[e.path,e]));
 ok("actual cache root and529 leaves",leaves.size===529&&cacheTree.cache_tree===binding.snapshot_cache_tree);
 for(const e of manifest.entries){const l=leaves.get(e.original_commit+"/"+e.original_path);ok("actual cache "+e.original_commit+"/"+e.original_path,!!l&&l.sha===e.expected.git_blob_sha1&&l.size===e.expected.bytes&&l.mode===e.expected.mode&&e.cache_path===binding.cache_prefix+"/"+e.original_commit+"/"+e.original_path);}
 const prefix=binding.cache_prefix.slice(0,-"/origin-cache".length);ok("77 role leaves",Object.keys(contract.roles).length===77);
 for(const [role,p]of Object.entries(contract.roles))ok("current role "+role,p.path.startsWith(prefix+"/")&&eq(H(get(p.path.slice(prefix.length+1))),Object.fromEntries(["bytes","sha256","git_blob"].map(k=>[k,p[k]]))));
 ok("current controls required",contract.current_approval===false&&eq(contract.controls_required,["root","independent"])&&contract.distinct_reviewer_strings_required===true);
}

function checkSources(c){
 const {I,H,ok,eq,get,J}=c,scope=J("scope.json"),inventory=J("FULL_TYPE_INVENTORY.json"),schemas=J("SOURCE_REVIEW_SCHEMA_ALLOWLIST.json"),trim=o=>Object.fromEntries(Object.entries(o).map(([k,v])=>[k,v.trim()]));
 function args(raw){let at=0,n=[];for(;;){while(at<raw.length&&/\s/.test(raw[at]))at++;if(raw[at]!=="(")return n;let end=at+1,d=1;for(;end<raw.length&&d;end++){if(raw[end]==="(")d++;if(raw[end]===")")d--;}const g=raw.slice(at+1,end-1);n.push(...g.slice(0,g.indexOf(":")).trim().split(/\s+/));at=end;}}
 for(let i=0;i<scope.targets.length;i++){
 const t=scope.targets[i],row=inventory.modules[i],source=I["target:"+t.module+":source"],audit=I["target:"+t.module+":audit"],reviewText=I["target:"+t.module+":review"],r=JSON.parse(reviewText),api=JSON.parse(I["target:"+t.module+":api"]);
 const selectedApi=api.modules?api.modules.find(a=>a.module===t.module):api;
 ok("whole source "+i,eq(H(source),{bytes:t.source_bytes,sha256:t.source_sha256,git_blob:t.source_git_blob}));ok("whole audit "+i,eq(H(audit),{bytes:t.audit_bytes,sha256:t.audit_sha256,git_blob:t.audit_git_blob}));
 ok("whole genuine "+i,eq(H(reviewText),Object.fromEntries(["bytes","sha256","git_blob"].map(k=>[k,t.original_source_review[k]]))));
 ok("actual source imports "+i,eq([...source.matchAll(/^import\s+(\S+)\s*$/gm)].map(m=>m[1]),t.imports));ok("actual audit import "+i,eq([...audit.matchAll(/^import\s+(\S+)\s*$/gm)].map(m=>m[1]),[t.module]));
 ok("known compatibility and no placeholders "+i,!/\b(?:by_contra|norm_num|native_decide|sorry|admit)\b|\baxiom\s/.test(source+audit));
 ok("exact public namespace "+i,eq([...source.matchAll(/^namespace (.+)$/gm)].map(m=>m[1]),[t.module])&&eq([...source.matchAll(/^end (.+)$/gm)].map(m=>m[1]),[t.module]));
 const raw={},expanded={},ex=[...audit.matchAll(/^example\b/gm)];for(const m of source.matchAll(/^theorem ([A-Za-z0-9_]+)\b/gm))raw[t.module+"."+m[1]]=source.slice(m.index+m[0].length,source.indexOf(":=",m.index+m[0].length));
 ok("all public endpoints "+i,eq(Object.keys(raw),t.endpoints)&&ex.length===t.endpoints.length);ex.forEach((m,j)=>expanded[t.endpoints[j]]=audit.slice(m.index+m[0].length,audit.indexOf(":=",m.index+m[0].length)));
 const maps={raw_public_types:raw,raw_expanded_types:expanded,full_public_types:trim(raw),full_expanded_types:trim(expanded)};ok("full source-audit equality "+i,eq(maps.full_public_types,maps.full_expanded_types));
 for(const [k,v]of Object.entries(maps)){ok("complete current inventory "+i+" "+k,eq(v,row[k]));ok("complete genuine map "+i+" "+k,eq(v,r[k]));if(k in selectedApi)ok("complete author API map "+i+" "+k,eq(v,selectedApi[k]));}
 ok("source-stage print set "+i,eq([...source.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1].includes(".")?m[1]:t.module+"."+m[1]),t.endpoints));
 ok("audit-stage print set "+i,eq([...audit.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),t.endpoints));
 ok("strict genuine status "+i,r.schema==="p196-independent-source-api-review-v1"&&r.status==="SOURCE_API_PASS_NATIVE_PENDING"&&r.checks_failed===0&&r.native_acceptance===false&&eq(r.blockers,[])&&r.full_expanded_audit_matches_public_type_byte_for_byte===true);
 ok("exact reviewed snapshot "+i,r.reviewed_commit===t.review_snapshot_commit&&t.review_snapshot_commit===t.source_origin_commit&&schemas.reviewed_snapshot_commit_per_module[t.module]===t.review_snapshot_commit);
 ok("exact report selection "+i,r.module===t.module&&eq(r.endpoints,t.endpoints)&&schemas.per_module[t.module]===r.schema&&schemas.representation_per_module[t.module]==="standard-endpoint-maps-trimmed");
 ok("numeric imported-type count "+i,typeof r.explicit_imported_types==="number"&&r.explicit_imported_types===t.endpoints.length&&t.explicit_imported_types===t.endpoints.length&&schemas.explicit_imported_types_representation_per_module[t.module]==="exact-count");
 for(const role of ["source","audit"]){const aliases=role==="source"?["source_origin_commit","source_snapshot","source_origin"]:["audit_origin_commit","audit_snapshot","audit_origin"],declared=aliases.filter(k=>k in r),e=r[role];ok("string origin aliases "+i+" "+role,declared.length>0&&declared.every(k=>r[k]===t[role+"_origin_commit"])&&(!("commit"in e)||e.commit===t[role+"_origin_commit"]));ok("complete origin entry "+i+" "+role,e.path===t[role+"_origin_path"]&&e.bytes===t[role+"_bytes"]&&e.sha256===t[role+"_sha256"]&&(e.git_blob||e.git_blob_sha1)===t[role+"_git_blob"]);}
 for(const e of t.endpoints){const a=args(raw[e]);ok("explicit source/audit caller "+e,eq(a,t.argument_order[e])&&eq(a,args(expanded[e]))&&a.length===t.explicit_argument_counts[e]&&eq(a,r.argument_order[e])&&a.length===r.explicit_argument_counts[e]);}
 }
 ok("original audits73a8 retained",scope.targets[2].audit_origin_commit==="73a8bf32ce92db3c55d6422f5129e7f403a3f6b7"&&scope.targets[3].audit_origin_commit===scope.targets[2].audit_origin_commit);
}

function checkPrograms(c){
 const {I,H,ok,eq,get,J,B}=c,program=J("PROGRAM_DELTA.json"),body=get("prepare_next_history_gate.py"),oldBody=B("prepare_next_history_gate.py");
 for(const p of program.pairs){let s=B(p.file);ok("baseline program pin "+p.file,eq(H(s),p.before));for(const f of p.frames){ok("forward frame "+p.file+" "+f.id,s.split(f.before).length-1===f.count);s=s.split(f.before).join(f.after);}ok("whole program forward "+p.file,s===get(p.file)&&eq(H(s),p.after));for(const f of [...p.frames].reverse()){ok("inverse frame "+p.file+" "+f.id,s.split(f.after).length-1===f.count);s=s.split(f.after).join(f.before);}ok("whole program inverse "+p.file,s===B(p.file));}
 function blocks(src){const ms=[...src.matchAll(/^(?:def|class) ([A-Za-z0-9_]+)[^\n]*\n/gm)];return Object.fromEntries(ms.map((m,i)=>[m[1],src.slice(m.index,ms[i+1]?.index??src.length)]));}
 function methods(src){const ms=[...src.matchAll(/^    def ([A-Za-z0-9_]+)[^\n]*\n/gm)];return Object.fromEntries(ms.map((m,i)=>[m[1],src.slice(m.index,ms[i+1]?.index??src.length)]));}
 const ob=blocks(oldBody),nb=blocks(body),om=methods(ob.NativeGate),nm=methods(nb.NativeGate);
 ok("28 exact callable names",Object.keys(nb).length===28&&eq(Object.keys(ob),Object.keys(nb)));
 ok("only four changed controller blocks",eq(Object.keys(ob).filter(n=>ob[n]!==nb[n]),["load_scope","bind_control_review","preflight","NativeGate"]));
 ok("six of seven native methods literal",Object.keys(nm).length===7&&eq(Object.keys(om).filter(n=>om[n]!==nm[n]),["execute"]));
 ok("complete prepare body literal",nb.prepare===ob.prepare);ok("strict5290 stage literal",nm.stage===om.stage&&H(nm.stage).bytes===5290&&H(nm.stage).sha256==="70080dd2d6620a526914134aa1823674e0bb9be56857b2817c4f62e409ff6edc");
 for(const r of J("RESTORATION_DELTA.json").files)ok("literal restoration program "+r.path,get(r.path)===B(r.path)&&eq(H(get(r.path)),Object.fromEntries(["bytes","sha256","git_blob"].map(k=>[k,r[k]]))));
 ok("all17 restoration programs",J("RESTORATION_DELTA.json").files.length===17&&eq(J("RESTORATION_DELTA.json").frames,[]));
 ok("strict resource flags literal",body.includes('FLAGS=["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"]')&&body.includes("CAP=8*1024**3\nBUDGET=1200"));
 ok("12 stage and4 module totals",body.includes("assert len(self.receipts)==12 and len(self.accepted)==4")&&body.includes('"strict_compilations":4,"official_same_object_replays":4,"native_processes":12')&&body.includes('"endpoint_count":9,"explicit_imported_types":9'));
 ok("literal old126/252 boundary",nm.execute.includes('"old_source_object_files_unchanged":252')&&nb.prepare.includes('assert len(old)==126 and len(old)*2==252'));
 const binding=J("ORIGIN_CACHE_BINDING.json"),prefix=binding.cache_prefix.slice(0,-"/origin-cache".length),wf=get("research-serotine95-next-history.yml.txt");
 ok("all workflow calls current prefix",!wf.includes("next-one-one-five-thirteen-nine")&&["preflight","prepare","execute","collect"].every(cmd=>wf.includes(prefix+"/prepare_next_history_gate.py "+cmd)));
 ok("current SOURCE_PACKET",body.includes('SOURCE_PACKET="'+prefix+'"'));
 const actual=JSON.parse(I["binding:actual"]),contract=J("CONTROL_REVIEW_CONTRACT.json");
 ok("actual core source identity",actual.source_metadata.sha===actual.source_commit&&actual.source_metadata.tree.sha===actual.source_tree&&contract.reviewed_commit===actual.source_commit&&contract.source_identity_binding_pending===false);
 ok("actual sole DATA parent",actual.source_metadata.parents.length===1&&actual.source_metadata.parents[0].sha===actual.data_commit&&actual.data_commit===binding.snapshot_commit);
 ok("actual scope binding4/9/12/126",eq(actual.selected_scope,{modules:4,endpoints:9,native_stages:12,providers:126,graph_nodes:130,graph_edges:247,prospective_selected_providers:130}));
 for(const [role,pin]of Object.entries(contract.roles)){const a=actual.actual_roles[role];ok("actual role identity "+role,a.path===pin.path&&a.bytes===pin.bytes&&a.sha256===pin.sha256&&a.git_blob===pin.git_blob&&a.actual_leaf.sha===pin.git_blob&&a.actual_leaf.size===pin.bytes);let tree=actual.source_tree,parts=pin.path.split("/");ok("actual complete path size "+role,a.actual_path_chain.length===parts.length);for(let i=0;i<parts.length;i++){const p=a.actual_path_chain[i];ok("actual role path "+role+" "+i,p.parent_tree_sha===tree&&p.path===parts[i]&&(i+1===parts.length?p.type==="blob"&&p.mode==="100644"&&p.sha===pin.git_blob&&p.size===pin.bytes:p.type==="tree"&&p.mode==="040000"));tree=p.sha;}}
 ok("no actual current approval",actual.current_activation_approved===false&&actual.native_processes===0&&actual.accepted_proof_replays===0&&actual.original_requests===0&&actual.archive_requests===0&&actual.opaque_body_reads===0&&actual.ref_mutations===0);
}

module.exports = function checkCurrent(I,hash){
 const checks=[],memo=new Map(),H=s=>{if(typeof s!=="string")throw Error("Missing complete input");if(!memo.has(s))memo.set(s,hash(s));return memo.get(s);};
 const ok=(name,pass)=>{checks.push({name,pass:!!pass});if(!pass)throw Error(name);},eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),get=n=>I["current:"+n],J=n=>JSON.parse(get(n)),B=n=>I["baseline:"+n],c={I,H,ok,eq,get,J,B};
 checkData(c);checkSources(c);checkPrograms(c);
 return {schema:"p196-next-four-current-author-checks-v1",status:"PASS",checks_passed:checks.length,checks_failed:0,checks,qualification:"Fresh current four-module source/data/program/binding checks. No old arithmetic, control suite, accepted proof, native process or original parser is executed."};
};
