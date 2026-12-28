"use strict";
function same(a,b){return JSON.stringify(a)===JSON.stringify(b);}
function pinEq(a,b){return ["bytes","sha256","git_blob"].every(k=>a[k]===b[k]);}
function declarations(s){
 const d=[...s.matchAll(/^(private )?(theorem|def|abbrev) ([A-Za-z_][A-Za-z0-9_]*)\b/gm)];
 return d.map((m,i)=>{let text=s.slice(m.index,i+1<d.length?d[i+1].index:s.length);
  text=text.split(/^#print axioms/m)[0].split(/^end /m)[0].replace(/\n\/--[\s\S]*?-\/\s*$/,"").trimEnd();
  return {name:m[3],private:!!m[1],kind:m[2],text,index:m.index,line:s.slice(0,m.index).split("\n").length};});
}
function extract(source,audit,module){
 const ds=declarations(source),ps=ds.filter(d=>!d.private),ex=[...audit.matchAll(/^example\b/gm)];
 const r={endpoints:ps.map(d=>module+"."+d.name),full_public_types:{},full_expanded_types:{},raw_public_types:{},raw_expanded_types:{},argument_order:{},explicit_argument_counts:{},calls:{},declarations:ds};
 function args(t){let i=0,ns=[];while(i<t.length){while(/\s/.test(t[i]||"")&&i<t.length)i++;if(t[i]!=="(")break;let st=++i,dep=1,col=-1;
   for(;i<t.length&&dep;i++){if(t[i]==="(")dep++;if(t[i]===")")dep--;if(t[i]===":"&&dep===1&&col<0)col=i;}
   if(dep||col<0)throw Error("Malformed binder");ns.push(...t.slice(st,col).trim().split(/\s+/));}
  if(t[i]!==":")throw Error("Missing result colon");return ns;}
 if(ex.length!==ps.length)throw Error("Imported example count");
 for(let i=0;i<ps.length;i++){const d=ps[i],name=r.endpoints[i],at=d.text.indexOf(d.name)+d.name.length,end=d.text.indexOf(":=",at);
  const es=ex[i].index+ex[i][0].length,ee=audit.indexOf(":=",es),next=i+1<ex.length?ex[i+1].index:audit.length;
  r.raw_public_types[name]=d.text.slice(at,end);r.raw_expanded_types[name]=audit.slice(es,ee);
  r.full_public_types[name]=r.raw_public_types[name].trim();r.full_expanded_types[name]=r.raw_expanded_types[name].trim();
  r.argument_order[name]=args(r.raw_public_types[name]);r.explicit_argument_counts[name]=r.argument_order[name].length;
  const body=audit.slice(ee,next).split(/^#print axioms/m)[0].trim();
  const c=/^:=\s*by\s+exact\s+([A-Za-z0-9_.]+)\s+([\s\S]+)$/.exec(body);
  if(!c)throw Error("Missing exact full imported caller");r.calls[name]={name:c[1],args:c[2].trim().split(/\s+/)};
 }
 return r;
}

function canonical(v){if(Array.isArray(v))return "["+v.map(canonical).join(",")+"]";if(v&&typeof v==="object")return "{"+Object.keys(v).sort().map(k=>JSON.stringify(k)+":"+canonical(v[k])).join(",")+"}";return JSON.stringify(v);}
function eq(a,b){return canonical(a)===canonical(b);}
function ascii(v){return canonical(v).replace(/[\u007f-\uffff]/g,c=>"\\u"+c.charCodeAt(0).toString(16).padStart(4,"0"));}
function assignment(s,name){const m=new RegExp("^"+name+"\\s*=\\s*","m").exec(s);if(!m)throw Error(name);let st=m.index+m[0].length,d=0,q=false,e=false;for(let i=st;i<s.length;i++){const c=s[i];if(q){if(e)e=false;else if(c==="\\")e=true;else if(c==='"')q=false;continue;}if(c==='"'){q=true;continue;}if(c==="["||c==="{")d++;if(c==="]"||c==="}"){d--;if(d===0)return JSON.parse(s.slice(st,i+1));}if(!d&&c==="\n")return JSON.parse(s.slice(st,i));}throw Error("Unterminated "+name);}
function blocks(s,indent=""){const ms=[...s.matchAll(new RegExp("^"+indent+"(?:def|class) ([A-Za-z_][A-Za-z0-9_]*)[(:]","gm"))];return Object.fromEntries(ms.map((m,i)=>[m[1],s.slice(m.index,i+1<ms.length?ms[i+1].index:s.length)]));}
function frames(s,fs,inv=false){for(const f of inv?[...fs].reverse():fs){const a=inv?f.after:f.before,b=inv?f.before:f.after;if(s.split(a).length-1!==f.count)throw Error("Multiplicity "+f.id);s=s.split(a).join(b);}return s;}


function listAssignment(s,name,seen=new Set()){
 if(seen.has(name))throw Error("Cyclic literal array "+name);const next=new Set(seen);next.add(name);
 const m=new RegExp("^"+name+"\\s*=\\s*","m").exec(s);if(!m)throw Error("Missing literal array "+name);
 const tail=s.slice(m.index+m[0].length);
 if(tail.startsWith("["))return assignment(s,name);
 const terms=tail.split("\n")[0].trim().split("+").map(x=>x.trim());
 if(!terms.every(x=>/^[A-Z][A-Z0-9_]*$/.test(x)))throw Error("Unsupported literal array expression "+name);
 return terms.flatMap(t=>listAssignment(s,t,next));
}

function run(I,H){
 const rows=[],check=(name,pass)=>rows.push({name,pass:pass===true});
 const C=I.current,O=I.baseline,U=I.bound,J=p=>JSON.parse(C[p].content),B=JSON.parse(U["binding/ACTUAL_SOURCE_BINDING.json"].content),K=JSON.parse(U["CONTROL_REVIEW_CONTRACT.json"].content);
 const S=C["prepare_next_history_gate.py"].content,OS=O["prepare_next_history_gate.py"].content,parts=blocks(S),oldParts=blocks(OS);
 const prefix=I.prefix+"/",rel=p=>p.startsWith(prefix)?p.slice(prefix.length):p;
 const actual=new Map(I.metadata.coreTree.tree.filter(e=>e.type==="blob").map(e=>[e.path,e]));
 for(const [p,r]of Object.entries(C)){
   const e=actual.get(p);check("complete current text/leaf "+p,r.complete===true&&pinEq(H(r.content),r.hash)&&e?.sha===r.hash.git_blob&&e?.size===r.hash.bytes&&e?.mode==="100644");
 }
 check("actual immutable core",I.metadata.coreCommit.sha===I.core&&I.metadata.coreCommit.tree.sha===B.source_tree&&I.metadata.corePath.leaf.sha===I.metadata.coreTree.sha);
 check("sole DATA parent",eq(I.metadata.coreCommit.parents.map(x=>x.sha),[I.data]));
 check("actual binding child",I.metadata.bindingCommit.sha===I.binding&&eq(I.metadata.bindingCommit.parents.map(x=>x.sha),[I.core]));
 check("bound exact current identity",B.source_commit===I.core&&B.source_prefix===I.prefix&&B.source_prefix_tree===I.metadata.coreTree.sha&&B.source_immutable===true);
 check("bound scope current",eq(B.selected_scope,{modules:4,endpoints:9,native_stages:12,providers:126,graph_nodes:130,graph_edges:247,prospective_selected_providers:130}));
 check("source and binding remain unarmed",B.current_activation_approved===false&&K.current_approval===false&&K.future_activation_base===null);
 const pd=J("PROGRAM_DELTA.json");
 check("exact current/baseline program authority",pd.baseline_source===I.baseline_commit&&pd.baseline_prefix===I.baseline_prefix&&pd.current_prefix===I.prefix&&pd.pairs.length===4);
 for(const p of pd.pairs){check("pair pin "+p.file,pinEq(H(O[p.file].content),p.before)&&pinEq(H(C[p.file].content),p.after));check("whole forward "+p.file,frames(O[p.file].content,p.frames)===C[p.file].content);check("whole inverse "+p.file,frames(C[p.file].content,p.frames,true)===O[p.file].content);}
 const cf=pd.pairs.find(x=>x.file==="prepare_next_history_gate.py").frames;
 check("28 frames 29 occurrences",cf.length===28&&cf.reduce((a,f)=>a+f.count,0)===29);
 check("all28 controller blocks",Object.keys(parts).length===28&&eq(Object.keys(parts),Object.keys(oldParts)));
 check("exact four changed blocks",eq(Object.keys(parts).filter(k=>parts[k]!==oldParts[k]),["load_scope","bind_control_review","preflight","NativeGate"]));
 const nm=blocks(parts.NativeGate,"    "),onm=blocks(oldParts.NativeGate,"    ");
 check("all7 native methods",Object.keys(nm).length===7&&eq(Object.keys(nm),Object.keys(onm)));
 for(const n of Object.keys(nm).filter(n=>n!=="execute"))check("literal native method "+n,nm[n]===onm[n]);
 check("literal full prepare",parts.prepare===oldParts.prepare);
 check("literal strict stage5290",nm.stage===onm.stage&&pinEq(H(nm.stage),pd.stage_pin)&&H(nm.stage).bytes===5290);
 const restorers=J("RESTORATION_CONTRACT.json");check("17 unchanged restoration programs",restorers.unchanged_files.length===17);
 for(const r of restorers.unchanged_files)check("literal restoration "+r.path,C[r.path].content===O[r.path].content&&pinEq(H(C[r.path].content),r));
 check("literal selected126 union",C["PROVIDER_UNION126.json"].content===O["PROVIDER_UNION126.json"].content&&restorers.provider_count===126&&restorers.source_object_files===252);
 const pins=assignment(S,"INPUT_PINS"),opins=assignment(OS,"INPUT_PINS");
 check("74 exact input keys",Object.keys(pins).length===74&&eq(Object.keys(pins),Object.keys(opins))&&eq(pins,B.input_pins));
 const changes=Object.keys(pins).filter(k=>!eq(pins[k],opins[k])).sort();
 check("seven changed input pins",eq(changes,["PROJECT_CLOSURE.json","FULL_TYPE_INVENTORY.json","git_origin_cache.py","ORIGIN_CACHE_BINDING.json","GIT_ORIGIN_CACHE_MANIFEST.json","SOURCE_REVIEW_SCHEMA_ALLOWLIST.json","source_review_contract.py"].sort()));
 for(const [p,v]of Object.entries(pins))check("operative input pin "+p,pinEq(v,C[p].hash));
 check("77 exact role keys",Object.keys(K.roles).length===77&&eq(Object.keys(K.roles),Object.keys(B.actual_roles)));
 for(const [role,v]of Object.entries(K.roles)){
   const p=rel(v.path),r=C[p],e=actual.get(p),b=B.actual_roles[role];
   check("actual role "+role,!!r&&pinEq(v,r.hash)&&v.path===I.prefix+"/"+p&&b.path===v.path&&pinEq(b,v)&&b.actual_leaf.sha===e.sha&&b.actual_leaf.size===e.size);
 }

 const scope=J("scope.json"),targets=scope.targets,inventory=J("FULL_TYPE_INVENTORY.json"),schemas=J("SOURCE_REVIEW_SCHEMA_ALLOWLIST.json"),authority=J("CURRENT_SOURCE_AUTHORITY.json");
 const modules=assignment(S,"EXPECTED_MODULES"),endpoints=assignment(S,"EXPECTED_ENDPOINTS"),targetHash=H(ascii(targets)).sha256;
 check("current exact target arrays",eq(modules,targets.map(t=>t.module))&&eq(endpoints,targets.flatMap(t=>t.endpoints))&&modules.length===4&&endpoints.length===9);
 check("target descriptor every binding",targetHash===assignment(S,"TARGET_DESCRIPTOR_SHA")&&targetHash===B.target_descriptor_sha256&&targetHash===K.target_descriptor_sha256);
 check("scope counts4/9/12/126",scope.new_module_count===4&&scope.new_endpoint_count===9&&scope.new_native_stages===12&&scope.old_module_count===126&&scope.provider_union_count===126&&scope.portable_provider_ready_count===126);
 check("current scope schema/source readiness",scope.schema==="p196-next-four-one-four-six-three-fixed-scope-v1"&&scope.status==="PREPARED_CURRENT_CONTROLS_PENDING"&&S.includes("RECOVERY_INPUTS_READY=True"));
 check("strict mode and no accepted reexecution",scope.mode==="standalone-strict-compile-official-same-object-replay-expanded-type-and-axiom-audit"&&["old_builds","old_replays","new_tool_builds","new_trace_files","new_ledger_entries","receiver_original_requests_in_this_gate"].every(k=>scope[k]===0));
 check("all restoration latches ready",Object.entries(scope).filter(([k])=>k.endsWith("_binding_pending")).every(([,v])=>v===false)&&eq(scope.pending124_dependencies,[])&&eq(scope.pending126_dependencies,[]));
 check("Task33/42 remain outside",scope.task33_selected_or_imported===false&&scope.task42_selected_or_imported===false&&!modules.some(m=>/OneFiveThirteenNineReturnFrontier|OneSixFourteenEightReturnObstruction/.test(m)));
 check("complete source authority targets",eq(authority.targets,targets)&&authority.native_acceptance===false);
 const freeze=["status","source_commit","activation_base","root_control_review","independent_control_review"];
 check("same exact five freeze fields",eq(K.freeze_fields,freeze)&&S.includes('FREEZE_FIELDS={"status","source_commit","activation_base","root_control_review","independent_control_review"}')&&OS.includes('FREEZE_FIELDS={"status","source_commit","activation_base","root_control_review","independent_control_review"}'));
 check("bound current contract",K.reviewed_commit===I.core&&K.source_identity_binding_pending===false&&K.actual_data_core===I.data&&K.actual_installer_core===I.core&&K.new_module_count===4&&K.new_endpoint_count===9&&K.new_native_stages===12&&K.old_module_count===126);
 check("literal distinct current review mechanism",parts.bind_control_review.includes('review["schema"]=="p196-next-four-one-four-six-three-control-review-v1"')&&parts.preflight.includes('assert len(reviewers)==len(set(reviewers))==2'));
 check("type inventory4/9",inventory.new_module_count===4&&inventory.new_endpoint_count===9&&eq(inventory.modules.map(x=>x.module),modules));
 check("current schema coupling",schemas.schema==="p196-next-four-source-review-schema-allowlist-v1"&&C["source_review_contract.py"].content.includes('"p196-next-four-source-review-schema-allowlist-v1"')&&parts.preflight.includes('"p196-next-four-source-review-schema-allowlist-v1"'));
 check("only strict standard current schemas",eq(schemas.allowed,["p196-independent-source-api-review-v1"])&&eq(Object.keys(schemas.per_module),modules));
 const sourceKeys=["frontier","incoming","obstruction","selector"];
 for(let i=0;i<targets.length;i++){
  const t=targets[i],source=C[rel(t.source_path)].content,audit=C[rel(t.audit_path)].content,g=JSON.parse(C[rel(t.original_source_review.local_file)].content),api=extract(source,audit,t.module),inv=inventory.modules[i];
  check("target "+i+" exact endpoint/caller inventory",eq(api.endpoints,t.endpoints)&&eq(api.argument_order,t.argument_order)&&eq(api.explicit_argument_counts,t.explicit_argument_counts));
  check("target "+i+" all numeric imported counts",typeof t.explicit_imported_types==="number"&&t.explicit_imported_types===api.endpoints.length&&g.explicit_imported_types===api.endpoints.length);
  for(const map of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","argument_order","explicit_argument_counts"])
    check("target "+i+" "+map,eq(api[map],inv[map])&&eq(api[map],g[map]));
  for(const ep of api.endpoints)check("target imported exact "+ep,api.calls[ep].name===ep&&eq(api.calls[ep].args,api.argument_order[ep]));
  check("target "+i+" exact imports",eq([...source.matchAll(/^import (.+)$/gm)].map(m=>m[1]),t.imports)&&eq([...audit.matchAll(/^import (.+)$/gm)].map(m=>m[1]),[t.module]));
  const commands=[...source.matchAll(/^#print axioms (.+)$/gm)],auditCommands=[...audit.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]);
  const ns=source.indexOf("namespace "+t.module+"\n"),ne=source.lastIndexOf("end "+t.module);
  const resolved=commands.map(m=>m[1].includes(".")?m[1]:ns<m.index&&m.index<ne?t.module+"."+m[1]:"INVALID");
  check("target "+i+" all source/audit prints",eq(commands.map(m=>m[1]),t.source_axiom_commands)&&eq(auditCommands,t.audit_axiom_commands)&&eq(auditCommands,t.endpoints)&&eq(resolved,t.endpoints)&&eq(resolved,t.source_axiom_resolved_endpoints));
  check("target "+i+" standard genuine current",g.schema===t.source_review_schema&&g.schema===schemas.per_module[t.module]&&g.status==="SOURCE_API_PASS_NATIVE_PENDING"&&g.checks_failed===0&&eq(g.blockers,[])&&g.native_acceptance===false);
  check("target "+i+" reviewed snapshot current",g.reviewed_commit===t.review_snapshot_commit&&schemas.reviewed_snapshot_commit_per_module[t.module]===t.review_snapshot_commit&&eq(t.review_snapshot_files,{}));
  check("target "+i+" representation exact",t.source_review_representation===schemas.representation_per_module[t.module]&&t.source_review_representation==="standard-endpoint-maps-trimmed"&&schemas.explicit_imported_types_representation_per_module[t.module]==="exact-count");
  for(const role of ["source","audit"]){
   const body=role==="source"?source:audit,ref=I.sourceReferences[sourceKeys[i]+"_"+(role==="audit"&&i>=2?"original_audit":role)],pin={bytes:t[role+"_bytes"],sha256:t[role+"_sha256"],git_blob:t[role+"_git_blob"]},entry=g[role];
   check("target "+i+" "+role+" complete original",ref.ref===t[role+"_origin_commit"]&&ref.path===t[role+"_origin_path"]&&ref.content===body&&pinEq(H(body),pin));
   const aliases=(role==="source"?["source_origin_commit","source_snapshot","source_origin"]:["audit_origin_commit","audit_snapshot","audit_origin"]).filter(k=>k in g).map(k=>g[k]);
   if("commit"in entry)aliases.push(entry.commit);
   check("target "+i+" "+role+" all strict origin aliases",aliases.length>0&&aliases.every(x=>x===t[role+"_origin_commit"])&&entry.path===t[role+"_origin_path"]&&pinEq(entry,pin));
  }
 }

 const union=J("PROVIDER_UNION126.json"),project=J("PROJECT_CLOSURE.json"),oldUnion=JSON.parse(O["PROVIDER_UNION126.json"].content),keys=["module","imports","source","object","restoration","accepted_key","acceptance_kind"];
 check("all126 providers byte-literal",eq(union,oldUnion)&&union.provider_count===126&&union.ready_provider_count===126&&union.source_object_files===252);
 check("project exact counts",project.old_module_count===126&&project.new_module_count===4&&project.new_endpoint_count===9&&project.new_native_stages===12);
 const projection=union.providers.map(n=>Object.fromEntries(keys.map(k=>[k,n[k]])));
 check("executed seven-field projection",eq(project.old_modules,projection)&&parts.preflight.includes('for k in ("module","imports","source","object","restoration","accepted_key","acceptance_kind")'));
 for(let i=0;i<projection.length;i++)check("retained provider row "+i,eq(project.old_modules[i],projection[i]));
 check("exact selected new rows",eq(project.new_modules,targets.map(t=>({module:t.module,imports:t.imports,endpoints:t.endpoints}))));
 check("all130 exact ordered nodes",eq(project.project_order,union.order.concat(modules))&&project.project_order.length===130&&new Set(project.project_order).size===130);
 check("P196-only executed filter retained",parts.preflight.includes('deps=[n for n in node["imports"] if n.startswith("P196.")]')&&parts.preflight.includes('assert project["project_edges"][node["module"]]==deps'));
 const seen=new Set();let edgeCount=0;
 for(const node of project.old_modules.concat(project.new_modules)){
  const deps=node.imports.filter(n=>n.startsWith("P196."));edgeCount+=deps.length;
  check("exact ordered adjacency "+node.module,eq(project.project_edges[node.module],deps)&&deps.every(n=>seen.has(n)));seen.add(node.module);
 }
 check("exact247 internal edges",edgeCount===247&&Object.keys(project.project_edges).length===130&&eq(project.unselected_dependencies,[])&&project.native_reexecution_of_old===0);
 check("Std preserved separately",eq(project.standard_modules,["Std"])&&union.providers.filter(p=>eq(p.imports,["Std"])).every(p=>eq(project.project_edges[p.module],[])));
 const M=J("GIT_ORIGIN_CACHE_MANIFEST.json"),OM=JSON.parse(O["GIT_ORIGIN_CACHE_MANIFEST.json"].content),CB=J("ORIGIN_CACHE_BINDING.json"),reader=C["git_origin_cache.py"].content;
 const oldMap=new Map(OM.entries.map(e=>[e.original_commit+":"+e.original_path,e])),cacheLeaves=new Map(I.metadata.cacheTree.tree.filter(e=>e.type==="blob").map(e=>[e.path,e]));
 check("cache529/123/48",M.entries.length===529&&Object.keys(M.original_api_commits).length===123&&M.scope.addresses===529&&M.scope.original_commits===123&&M.scope.opaque_binary_entries===48&&cacheLeaves.size===529);
 check("cache exact identity",CB.snapshot_commit===I.data&&CB.snapshot_tree===I.metadata.dataCommit.tree.sha&&CB.snapshot_cache_tree===I.metadata.cacheTree.sha&&B.cache.tree===I.metadata.cacheTree.sha&&I.metadata.coreTree.tree.find(x=>x.path==="origin-cache").sha===I.metadata.cacheTree.sha);
 check("reader metadata schema/status coupled",M.schema==="p196-git-origin-cache-v1"&&M.status==="PREPARED_EXACT_ORIGIN_CACHE"&&CB.schema==="p196-git-origin-cache-binding-v1"&&CB.status==="ACTUAL_DATA_SNAPSHOT_BOUND");
 check("reader current counts/prefix",reader.includes("ADDRESS_COUNT, ORIGIN_COUNT, OPAQUE_COUNT = 529, 123, 48")&&reader.includes('CACHE_PREFIX = "'+I.prefix+'/origin-cache"')&&M.cache_prefix===I.prefix+"/origin-cache"&&CB.cache_prefix===M.cache_prefix);
 check("cache manifest current pin",CB.manifest_origin.commit===I.data&&CB.manifest_origin.path===I.prefix+"/GIT_ORIGIN_CACHE_MANIFEST.json"&&pinEq(CB.manifest_origin,C["GIT_ORIGIN_CACHE_MANIFEST.json"].hash));
 const additions=[],badInherited=[];
 for(const e of M.entries){
   const path=e.cache_path.slice(M.cache_prefix.length+1),leaf=cacheLeaves.get(path);
   check("actual cached leaf "+path,leaf?.sha===e.expected.git_blob_sha1&&leaf?.size===e.expected.bytes&&leaf?.mode===e.expected.mode&&leaf?.type===e.expected.type);
   const o=oldMap.get(e.original_commit+":"+e.original_path);
   if(o){const mapped={...o,cache_path:M.cache_prefix+o.cache_path.slice(OM.cache_prefix.length)};if(!eq(mapped,e))badInherited.push(path);}
   else additions.push(e);
 }
 check("all517 inherited mappings literal except prefix",oldMap.size===517&&badInherited.length===0&&additions.length===12);
 check("all115 inherited commit records literal",Object.entries(OM.original_api_commits).length===115&&Object.entries(OM.original_api_commits).every(([k,v])=>eq(v,M.original_api_commits[k])));
 check("no new opaque members",additions.every(e=>e.content_kind==="utf8")&&M.scope.opaque_binary_entries===OM.scope.opaque_binary_entries);
 const expectedNew=targets.flatMap(t=>[
  t.source_origin_commit+":"+t.source_origin_path,t.audit_origin_commit+":"+t.audit_origin_path,t.original_source_review.commit+":"+t.original_source_review.path]);
 check("exact twelve new selected origins",eq(additions.map(e=>e.original_commit+":"+e.original_path).sort(),expectedNew.sort()));
 check("eight new immutable commit identities",new Set(additions.map(e=>e.original_commit)).size===8&&I.metadata.newOriginProofs.length===12);
 for(const p of I.metadata.newOriginProofs){
  const e=additions.find(e=>e.original_commit===p.ref&&e.original_path===p.path);
  check("actual original path "+p.ref+":"+p.path,!!e&&eq(p.proof.commit,M.original_api_commits[p.ref])&&p.proof.leaf.sha===e.expected.git_blob_sha1&&p.proof.leaf.size===e.expected.bytes&&p.proof.commit.tree.sha===e.original_root_tree);
 }
 const declaredTree=J("ACTUAL_CACHE_TREE.json");
 check("published cache metadata actual",declaredTree.data_commit===I.data&&declaredTree.cache_tree===I.metadata.cacheTree.sha&&eq(declaredTree.actual_tree,I.metadata.cacheTree)&&declaredTree.all529_leaf_pins_match===true&&declaredTree.opaque_body_reads===0);
 check("historical contexts and cap plans literal",Object.keys(pins).filter(p=>p.includes("PLAN")||p.endsWith("/CASE.json")||p.startsWith("PROVIDER_UNION")).every(p=>C[p].content===O[p].content));
 const ex=J("TASK19_TASK26_TRANSPORT_EXCEPTION.json");
 check("closed combined2 transport preserved",C["TASK19_TASK26_TRANSPORT_EXCEPTION.json"].content===O["TASK19_TASK26_TRANSPORT_EXCEPTION.json"].content&&ex.prior_archive_tool_acquisition.requests===1&&ex.authorized_receiver_transfer.maximum_requests===1&&ex.combined_archive_transfer_limit===2);

 const wf=C["research-serotine95-next-history.yml.txt"].content;
 check("workflow only current packet path",wf.includes(I.prefix+"/prepare_next_history_gate.py")&&!wf.includes(I.baseline_prefix));
 check("workflow counts and strict limits",wf.includes("Four strict compiles, official same-object replays and nine full-type imported audits")&&wf.includes("ulimit -v 8388608")&&wf.includes("ulimit -t 1200")&&wf.includes('taskset -c "$R95_CPU" timeout --signal=TERM --kill-after=10s 1200'));
 check("literal controller resource guards",parts.native_limits===oldParts.native_limits&&parts.child_limits===oldParts.child_limits);
 check("four exact native aggregate counts",nm.execute.includes("assert len(self.receipts)==12 and len(self.accepted)==4")&&nm.execute.includes('"endpoint_count":9,"explicit_imported_types":9')&&nm.execute.includes('"strict_compilations":4,"official_same_object_replays":4,"native_processes":12'));
 check("all126 source/object retention",nm.execute.includes('"old_source_object_files_unchanged":252')&&nm.execute.includes('"old_module_builds":0,"old_module_replays":0')&&eq(listAssignment(S,"EXPECTED_OLD_MODULES"),union.order));
 check("Task42/33 neither retained nor selected",union.order.concat(modules).every(n=>!n.endsWith(".OneFiveThirteenNineReturnFrontier")&&!n.endsWith(".OneSixFourteenEightReturnObstruction")));
 const executable=assignment(S,"EXECUTABLE_INPUT_FILES"),controlFiles=assignment(S,"CONTROL_FILES");
 check("four review copies protected and collected",targets.every(t=>executable.includes(t.original_source_review.local_file)&&controlFiles.includes(t.original_source_review.local_file)));
 check("unchanged source/target protection",parts.preflight.includes('git("show",scope["source_commit"]+":"+SOURCE_PACKET+"/"+name)==path.read_bytes()')&&parts.preflight.includes('git("diff","--exit-code",base,"--","lean","tools")==b""'));
 check("preflight source-pin and reviewer enforcement",parts.preflight.includes('check(HERE/name,pin["sha256"],pin["bytes"])')&&parts.preflight.includes('assert len(reviewers)==len(set(reviewers))==2')&&parts.preflight.includes('assert cache.read(origin,target[role+"_bytes"])==path.read_bytes()'));
 check("actual role mapping executed by controller",eq(assignment(parts.bind_control_review.replace(/^    /gm,""),"expected"),Object.fromEntries(Object.entries(K.roles).map(([r,p])=>[r,rel(p.path)]))));
 check("current contract status and schemas",K.schema==="p196-next-four-one-four-six-three-review-contract-v1"&&K.required_report_schema==="p196-next-four-one-four-six-three-control-review-v1"&&K.required_status==="CONTROL_SOURCE_PASS_NATIVE_PENDING");
 check("baseline control reused without execution",I.baselineControl.ref==="65a0874d5a650e19e451ca461cfa6c32c81edd75"&&JSON.parse(I.baselineControl.content).reviewed_commit===I.baseline_commit&&JSON.parse(I.baselineControl.content).status==="CONTROL_SOURCE_PASS_NATIVE_PENDING");
 check("baseline native/custody guards still operative",parts.prepare===oldParts.prepare&&C["restore_received_task19_task26.py"].content===O["restore_received_task19_task26.py"].content&&C["validate_received_originals.py"].content===O["validate_received_originals.py"].content);
 check("four-target source remains unapproved for activation",JSON.parse(U["READINESS.json"].content).activation_ready===false&&K.controls_required.length===2&&K.distinct_reviewer_strings_required===true);
 return {passed:rows.filter(r=>r.pass).length,failed:rows.filter(r=>!r.pass).length,checks:rows};
}
module.exports={run};
