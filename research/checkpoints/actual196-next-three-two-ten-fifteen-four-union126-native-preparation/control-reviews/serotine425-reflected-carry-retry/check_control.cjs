"use strict";
function canon(v){return Array.isArray(v)?v.map(canon):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,canon(v[k])])):v;}
function same(a,b){return JSON.stringify(canon(a))===JSON.stringify(canon(b));}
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



function pyValue(s,name){
 const m=new RegExp("^"+name+"\\s*=\\s*","m").exec(s);if(!m)throw Error("Missing constant "+name);
 let i=m.index+m[0].length,start=i,depth=0,quote=false,escape=false;
 for(;i<s.length;i++){const c=s[i];if(quote){if(escape)escape=false;else if(c==="\\")escape=true;else if(c==='"')quote=false;continue;}
 if(c==='"'){quote=true;continue;}if(c==="["||c==="{")depth++;if(c==="]"||c==="}"){depth--;if(depth===0)return JSON.parse(s.slice(start,i+1));}}
 throw Error("Unclosed constant "+name);
}
function pyBlocks(s,methods=false){
 const re=methods?/^    def ([A-Za-z_]\w*)\(/gm:/^(?:def|class) ([A-Za-z_]\w*)[(:]/gm,ms=[...s.matchAll(re)],out={};
 for(let i=0;i<ms.length;i++){let end=i+1<ms.length?ms[i+1].index:s.length;out[ms[i][1]]=s.slice(ms[i].index,end);}return out;
}
function frames(text,fs,inverse=false){
 for(const f of inverse?[...fs].reverse():fs){const a=inverse?f.after:f.before,b=inverse?f.before:f.after,n=f.count??1;if(text.split(a).length-1!==n)throw Error("Literal frame count "+(f.label||""));text=text.split(a).join(b);}return text;
}
function jsonOps(value,ops,inverse=false){
 let root=JSON.parse(JSON.stringify(value));
 const at=p=>p.reduce((x,k)=>x[k],root);
 function set(p,v){if(!p.length){root=v;return;}at(p.slice(0,-1))[p.at(-1)]=v;}
 function insert(p,key,value,index){const obj=at(p),es=Object.entries(obj);if(Object.hasOwn(obj,key))throw Error("Duplicate add");es.splice(index??es.length,0,[key,value]);set(p,Object.fromEntries(es));}
 for(const op of inverse?[...ops].reverse():ops){
  const p=op.path;
  if(op.op==="replace"){const a=inverse?op.after:op.before,b=inverse?op.before:op.after;if(!same(at(p),a))throw Error("Replace value "+p.join("."));set(p,b);}
  else if(op.op==="splice"){const a=inverse?op.after:op.before,b=inverse?op.before:op.after,ar=at(p);if(!same(ar.slice(op.index,op.index+a.length),a))throw Error("Splice value");ar.splice(op.index,a.length,...b);}
  else if((op.op==="add"&&!inverse)||(op.op==="remove"&&inverse))insert(p.slice(0,-1),p.at(-1),op.op==="add"?op.after:op.before,op.index);
  else if((op.op==="remove"&&!inverse)||(op.op==="add"&&inverse)){const obj=at(p.slice(0,-1)),v=op.op==="remove"?op.before:op.after;if(!same(obj[p.at(-1)],v))throw Error("Remove value");delete obj[p.at(-1)];}
  else throw Error("Unsupported op");
 }return root;
}
function pairTransform(text,p,inverse=false){
 if(p.frame){const f=p.frame,a=inverse?f.after:f.before,b=inverse?f.before:f.after;if(text.slice(f.start,f.start+a.length)!==a)throw Error("Window value");return text.slice(0,f.start)+b+text.slice(f.start+a.length);}
 if(p.frames)return frames(text,p.frames,inverse);
 let v=JSON.parse(text);
 function rebase(v,a,b){v.cache_prefix=v.cache_prefix.replace(a,b);for(const e of v.entries)e.cache_path=e.cache_path.replace(a,b);}
 if(p.prefix_rebase&&!inverse)rebase(v,p.prefix_rebase.before,p.prefix_rebase.after);
 v=jsonOps(v,p.operations,inverse);
 if(p.prefix_rebase&&inverse)rebase(v,p.prefix_rebase.after,p.prefix_rebase.before);
 return JSON.stringify(v,null,2)+"\n";
}

function run(input,H0){
 const memo=new Map(),H=s=>{if(!memo.has(s))memo.set(s,H0(s));return memo.get(s);};
 const R=Object.fromEntries(input.references.map(r=>[r.key,r])),T=k=>{if(!R[k])throw Error("Missing "+k);return R[k].content;},J=k=>JSON.parse(T(k));
 const C=[],ck=(name,pass)=>C.push({name,pass:!!pass}),p=input.prefix,A=input.actual_git;
 const L=Object.fromEntries(A.current.tree.tree.map(e=>[e.path,e])),O=Object.fromEntries(A.baseline.tree.tree.map(e=>[e.path,e])),AP=Object.fromEntries(A.actual_parent.tree.tree.map(e=>[e.path,e])),BL=Object.fromEntries(A.binding.tree.tree.map(e=>[e.path,e]));
 const S=J("current:scope.json"),oldS=J("baseline:scope.json"),B=J("binding"),contract=J("contract"),pd=J("program_delta"),cd=J("control_delta"),dd=J("data_delta"),CM=J("current:CORE_MANIFEST.json");
 const source=T("current:prepare_next_history_gate.py"),baseline=T("baseline:prepare_next_history_gate.py"),prior=J("baseline:genuine_control");
 const M=J("current:GIT_ORIGIN_CACHE_MANIFEST.json"),oldM=J("baseline:GIT_ORIGIN_CACHE_MANIFEST.json"),CB=J("current:ORIGIN_CACHE_BINDING.json");
 const P=J("current:PROJECT_CLOSURE.json"),U=J("current:PROVIDER_UNION126.json"),F=J("current:FULL_TYPE_INVENTORY.json");
 const rel=x=>x.startsWith(p+"/")?x.slice(p.length+1):x;
 const leafEq=(e,pin)=>!!e&&e.mode==="100644"&&e.type==="blob"&&e.sha===(pin.git_blob||pin.git_blob_sha1)&&e.size===pin.bytes;
 const stable=(a,b)=>a&&b&&a.sha===b.sha&&a.mode===b.mode&&a.type===b.type&&a.size===b.size;
 for(const r of input.references)ck("whole ordinary input "+r.key,r.complete===true&&pinEq(H(r.content),r.hash)&&!/original_job_|\.olean$|\.tar\.gz$|\.zip$|\.log$/.test(r.path));
 ck("actual current source identity",A.current.path.commit.sha===input.source_commit&&input.source_commit==="2dc1e3ec7c55a3762ea6aab81410166caedf3325"&&A.current.path.commit.tree.sha==="10bd2121d43e067d4ef57389ee678995de9a3c24");
 ck("actual current subtree complete",A.current.path.leaf.sha===A.current.tree.sha&&!A.current.tree.truncated);
 ck("actual sole DATA parent",same(A.current.path.commit.parents.map(x=>x.sha),["7dca06b389990f66f771c98d2bf56c413d3bad0a"])&&CB.snapshot_actual_metadata.sha===B.actual_data_commit&&CB.snapshot_actual_metadata.parents[0].sha===cd.actual_parent);
 ck("actual source binding identity",A.binding.path.commit.sha===input.binding_commit&&B.source_commit===input.source_commit&&B.source_tree===A.current.path.commit.tree.sha&&B.source_subtree===A.current.tree.sha);
 ck("current bound contract identity",contract.reviewed_commit===input.source_commit&&contract.source_identity_binding_pending===false&&contract.current_approval===false&&pinEq(H(T("contract")),B.bound_contract));
 ck("current source contract pin",pinEq(H(T("current:CONTROL_REVIEW_CONTRACT.json")),B.source_contract));
 ck("all actual metadata trees complete",[A.baseline,A.actual_parent,A.binding].every(x=>x.path.leaf.sha===x.tree.sha&&!x.tree.truncated));
 ck("prior680 control retained without replay",prior.reviewed_commit===input.baseline_commit&&prior.status==="CONTROL_SOURCE_PASS_NATIVE_PENDING"&&prior.checks_passed===1714&&prior.checks_failed===0);
 ck("fixed selected scope3/7/9/126",S.new_module_count===3&&S.new_endpoint_count===7&&S.new_native_stages===9&&S.old_module_count===126&&S.provider_union_count===126&&S.prospective_selected_provider_count===129);
 ck("three exact ordered targets",same(S.targets.map(t=>t.module),pyValue(source,"EXPECTED_MODULES"))&&same(S.targets.map(t=>t.module),oldS.targets.map(t=>t.module)));
 ck("seven exact endpoint names",same(S.targets.flatMap(t=>t.endpoints),pyValue(source,"EXPECTED_ENDPOINTS"))&&S.targets.flatMap(t=>t.endpoints).length===7);
 const ascii=s=>s.replace(/[\u007f-\uffff]/g,c=>"\\u"+c.charCodeAt(0).toString(16).padStart(4,"0"));
 const targetHash=H(ascii(JSON.stringify(canon(S.targets)))).sha256;
 ck("current exact canonical descriptor hash",targetHash===B.target_descriptor_sha256&&targetHash===contract.target_descriptor_sha256&&source.includes('TARGET_DESCRIPTOR_SHA="'+targetHash+'"'));
 ck("same five freeze fields",same(contract.freeze_fields,["status","source_commit","activation_base","root_control_review","independent_control_review"])&&contract.freeze_fields.slice(1).every(k=>S[k]===null)&&S.status==="PREPARED_CURRENT_CONTROLS_PENDING");
 ck("no selected-pool expansion",S.task33_selected_or_imported===false&&S.task42_selected_or_imported===false&&S.excluded_accepted_clock_repair_modules.length===4&&S.provider_append_required===false);
 ck("no accepted proof build/replay",["old_builds","old_replays","new_tool_builds","new_trace_files","new_ledger_entries","receiver_original_requests_in_this_gate"].every(k=>S[k]===0));
 ck("source-only actual binding is unarmed",B.controls_pending===true&&B.activation_ready===false&&B.independent_approval===false);
 ck("program delta exact two programs",pd.programs.length===2&&pd.programs[0].frames.length===5&&pd.programs[1].frames.length===1);
 for(const q of pd.programs){const before=T("baseline:"+q.path),after=T("current:"+q.path);
  ck("program whole pins "+q.path,pinEq(H(before),q.before)&&pinEq(H(after),q.after));
  ck("program complete forward inverse "+q.path,frames(before,q.frames)===after&&frames(after,q.frames,true)===before);
 }
 const oldBlocks=pyBlocks(baseline),newBlocks=pyBlocks(source);
 ck("all28 complete callable bodies literal",Object.keys(newBlocks).length===28&&same(newBlocks,oldBlocks));
 const oldMethods=pyBlocks(oldBlocks.NativeGate,true),newMethods=pyBlocks(newBlocks.NativeGate,true);
 ck("all7 complete NativeGate methods literal",Object.keys(newMethods).length===7&&same(newMethods,oldMethods));
 ck("strict5290 stage literal",H(newMethods.stage).bytes===5290&&newMethods.stage===oldMethods.stage);
 ck("complete preflight load-scope control binder and prepare literal",["preflight","load_scope","bind_control_review","prepare"].every(k=>newBlocks[k]===oldBlocks[k]));
 ck("no guard weakened in controller",source.includes("RECOVERY_INPUTS_READY=True")&&source.includes('project["project_edges"][node["module"]]==deps')&&source.includes('for item in bindings["grafts"]:')&&source.includes('assert path.is_file() and path.stat().st_size==item["bytes"]'));
 ck("reader exact54213448 current constants",T("current:git_origin_cache.py").includes("ADDRESS_COUNT, ORIGIN_COUNT, OPAQUE_COUNT = 542, 134, 48"));
 ck("strict source adapter literal",T("current:source_review_contract.py")===T("baseline:source_review_contract.py"));
 ck("workflow literal",T("current:research-serotine95-next-history.yml.txt")===T("baseline:research-serotine95-next-history.yml.txt"));
 const supports=Object.keys(L).filter(x=>/^(?:restore[^/]*\.py|original_provider\.py|validate_received_originals\.py)$/.test(x));
 ck("all17 support programs literal",supports.length===17&&supports.every(x=>stable(L[x],O[x])));
 ck("all15 actual-parent full delta pairs",cd.pairs.length===15);
 for(const q of cd.pairs){const before=T("baseline:"+q.path),after=T("current:"+q.path);
  ck("pair before/current whole pins "+q.path,pinEq(H(before),q.before)&&pinEq(H(after),q.after)&&leafEq(L[q.path],q.after)&&leafEq(AP[q.path],q.before));
  ck("pair complete forward/inverse "+q.path,pairTransform(before,q)===after&&pairTransform(after,q,true)===before);
 }
 ck("actual parent exact25MOD5ADD0DELETE",A.diff.filter(x=>x.status==="MODIFY").length===25&&A.diff.filter(x=>x.status==="ADD").length===5&&!A.diff.some(x=>x.status==="DELETE"));
 ck("all additions are two cache and three retry records",same(A.diff.filter(x=>x.status==="ADD").map(x=>x.path).sort(),[...cd.cache_additions.map(x=>rel(x.cache_path)),"reflected-carry-retry/CONTROL_SUPERSESSION.json","reflected-carry-retry/DATA_DELTA.json","reflected-carry-retry/SOURCE_INPUT_CHECKS.json"].sort()));
 const operationalAllowed=new Set(cd.pairs.map(x=>x.path).concat(cd.additional_current_documents,["CORE_MANIFEST.json","CONTROL_DELTA.json"]));
 ck("all modifications are complete declared current changes",A.diff.filter(x=>x.status==="MODIFY").every(x=>operationalAllowed.has(x.path)));
 const expectedRoleChanges=["controller","origin_cache_adapter","origin_cache_binding","origin_cache_manifest","source_review_schema_allowlist"].sort();
 ck("exact five role pins differ from prior",same(Object.keys(contract.roles).filter(k=>!pinEq(contract.roles[k],prior[k])).sort(),expectedRoleChanges));
 const pins=pyValue(source,"INPUT_PINS"),oldPins=pyValue(baseline,"INPUT_PINS");
 ck("exact74 current input pins",Object.keys(pins).length===74&&same(pins,B.input_pins));
 ck("only four current input pin changes",same(Object.keys(pins).filter(k=>!pinEq(pins[k],oldPins[k])).sort(),["GIT_ORIGIN_CACHE_MANIFEST.json","SOURCE_REVIEW_SCHEMA_ALLOWLIST.json","git_origin_cache.py","ORIGIN_CACHE_BINDING.json"].sort()));
 for(const[path,pin]of Object.entries(pins))ck("actual current input "+path,leafEq(L[path],pin));
 ck("exact77 roles",Object.keys(contract.roles).length===77&&Object.keys(B.roles).length===77);
 for(const[k,pin]of Object.entries(contract.roles))ck("actual current role "+k,leafEq(L[rel(pin.path)],pin)&&pinEq(B.roles[k],pin)&&same(B.roles[k].actual_leaf,L[rel(pin.path)])&&pinEq(CM.roles[k],pin));
 const controls=pyValue(source,"CONTROL_FILES"),executables=pyValue(source,"EXECUTABLE_INPUT_FILES");
 ck("same92 control copies and83 executable inputs",controls.length===92&&executables.length===83&&same(controls,pyValue(baseline,"CONTROL_FILES"))&&same(executables,pyValue(baseline,"EXECUTABLE_INPUT_FILES")));
 for(const f of controls)ck("actual documentary copy exists "+f,L[f]?.type==="blob"&&L[f].mode==="100644"&&B.control_file_inventory.some(e=>same(e,L[f])));
 for(const f of executables)ck("actual executable input exists "+f,L[f]?.type==="blob"&&L[f].mode==="100644"&&B.executable_file_inventory.some(e=>same(e,L[f])));
 ck("previous missing AUTHOR_CHECKS path is present",L["AUTHOR_CHECKS.json"]?.type==="blob"&&J("current:AUTHOR_CHECKS.json").checks_failed===0);
 const grafts=J("current:ORIGINAL_GIT_BINDINGS.json").grafts;
 ck("111 binding manifest literal",grafts.length===111&&T("current:ORIGINAL_GIT_BINDINGS.json")===T("baseline:ORIGINAL_GIT_BINDINGS.json"));
 for(const g of grafts)ck("actual physical graft "+g.path,leafEq(L[g.path],g)&&stable(L[g.path],O[g.path])&&stable(L[g.path],AP[g.path]));
 ck("retained original-members whole tree and archive leaf",L["original-members"]?.sha===O["original-members"]?.sha&&stable(L["original92-actual-evidence.tar.gz"],O["original92-actual-evidence.tar.gz"]));
 ck("current cache exact54213448",M.entries.length===542&&Object.keys(M.original_api_commits).length===134&&M.entries.filter(x=>x.content_kind!=="utf8").length===48&&CB.address_count===542&&CB.original_api_commit_count===134&&CB.opaque_member_count===48);
 ck("all540 complete old cache records literal",oldM.entries.length===540&&same(M.entries.filter(e=>oldM.entries.some(o=>o.original_commit===e.original_commit&&o.original_path===e.original_path)),oldM.entries));
 ck("all132 old original API records literal",Object.keys(oldM.original_api_commits).length===132&&Object.entries(oldM.original_api_commits).every(([k,v])=>same(M.original_api_commits[k],v)));
 ck("exact two new ordinary addresses",same(M.entries.filter(e=>!oldM.entries.some(o=>o.original_commit===e.original_commit&&o.original_path===e.original_path)),cd.cache_additions));
 for(const e of M.entries)ck("actual current cache leaf "+e.original_commit+":"+e.original_path,leafEq(L[rel(e.cache_path)],e.expected));
 ck("full cache path count542",Object.values(L).filter(e=>e.type==="blob"&&e.path.startsWith("origin-cache/")).length===542);
 ck("DATA cache identity and manifest pin",L["origin-cache"].sha===B.cache_tree&&B.cache_tree===CB.snapshot_cache_tree&&pinEq(H(T("current:GIT_ORIGIN_CACHE_MANIFEST.json")),CB.manifest_origin)&&CB.snapshot_commit===B.actual_data_commit);
 for(let i=0;i<cd.cache_additions.length;i++){const e=cd.cache_additions[i],o=A.origins[i],r=R["origin:"+i];
  ck("new origin complete body and actual path "+i,r.ref===e.original_commit&&r.path===e.original_path&&r.hash.git_blob===e.expected.git_blob_sha1&&r.hash.bytes===e.expected.bytes&&r.hash.sha256===e.expected.sha256&&o.commit.sha===e.original_commit&&o.leaf.sha===r.hash.git_blob&&o.leaf.size===r.hash.bytes);
 }
 ck("whole126 provider authority unchanged",T("current:PROVIDER_UNION126.json")===T("baseline:PROVIDER_UNION126.json")&&U.providers.length===126&&U.source_object_files===252);
 ck("whole129 graph and seven types unchanged",T("current:PROJECT_CLOSURE.json")===T("baseline:PROJECT_CLOSURE.json")&&T("current:FULL_TYPE_INVENTORY.json")===T("baseline:FULL_TYPE_INVENTORY.json")&&P.project_order.length===129&&Object.values(P.project_edges).reduce((n,x)=>n+x.length,0)===248);
 const projection=U.providers.map(x=>Object.fromEntries(["module","imports","source","object","restoration","accepted_key","acceptance_kind"].map(k=>[k,x[k]])));
 ck("all126 seven-field projections exact",same(P.old_modules,projection));
 const nodes=[...P.old_modules,...P.new_modules],order=new Map(P.project_order.map((x,i)=>[x,i]));
 ck("all129 filtered P196 adjacencies and248 ordered edges",nodes.length===129&&nodes.every(x=>same(P.project_edges[x.module],x.imports.filter(i=>i.startsWith("P196.")))&&P.project_edges[x.module].every(i=>order.has(i)&&order.get(i)<order.get(x.module))));
 ck("other two whole target descriptors literal",same(S.targets.slice(1),oldS.targets.slice(1)));
 ck("exact repaired source current origin",S.targets[0].source_origin_commit==="7182dcd1ab6e36be04c38455d69b1af4a08c69b0"&&S.targets[0].audit_origin_commit==="9136c53499c34817ecf2c3707557957a317755b1"&&S.targets[0].original_source_review.commit==="648308d8bf57f4763e562c8bb51da1c97eae6549");
 const first=T("current:sources/TwoTenFifteenFourReturnFrontier.lean.txt"),before=T("baseline:sources/TwoTenFifteenFourReturnFrontier.lean.txt");
 ck("source exact +8 unfolding repair only",H(first).bytes-H(before).bytes===8&&pairTransform(before,cd.pairs[0])===first);
 const allow=J("current:SOURCE_REVIEW_SCHEMA_ALLOWLIST.json");
 const maps=["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","argument_order","explicit_argument_counts"];
 for(let i=0;i<S.targets.length;i++){const t=S.targets[i],sr=R["current:"+rel(t.source_path)],ar=R["current:"+rel(t.audit_path)],rr=R["current:"+t.original_source_review.local_file],g=JSON.parse(rr.content),x=extract(sr.content,ar.content,t.module),inv=F.modules[i];
  ck("actual source audit review pins "+t.module,leafEq(L[rel(t.source_path)],sr.hash)&&leafEq(L[rel(t.audit_path)],ar.hash)&&pinEq(rr.hash,t.original_source_review)&&sr.hash.sha256===t.source_sha256&&ar.hash.sha256===t.audit_sha256);
  ck("strict genuine current schema/status "+t.module,g.schema==="p196-independent-source-api-review-v1"&&g.status==="SOURCE_API_PASS_NATIVE_PENDING"&&g.reviewed_commit===t.source_origin_commit&&g.source_origin===t.source_origin_commit&&g.audit_origin===t.audit_origin_commit&&g.source.path===t.source_origin_path&&g.audit.path===t.audit_origin_path&&g.native_acceptance===false);
  ck("strict current allowlist "+t.module,allow.per_module[t.module]===g.schema&&allow.reviewed_snapshot_commit_per_module[t.module]===g.reviewed_commit&&allow.representation_per_module[t.module]===g.source_review_representation);
  ck("full endpoints and numeric imported count "+t.module,same(x.endpoints,t.endpoints)&&g.explicit_imported_types===t.endpoints.length&&t.explicit_imported_types===t.endpoints.length);
  for(const k of maps)ck("complete retained API "+t.module+":"+k,same(x[k],inv[k])&&same(g[k],inv[k]));
  ck("all exact imported callers "+t.module,Object.entries(x.calls).every(([name,c])=>c.name===name&&same(c.args,x.argument_order[name])));
  ck("full public and expanded type equality "+t.module,same(x.raw_public_types,x.raw_expanded_types)&&same(x.full_public_types,x.full_expanded_types));
  ck("actual direct imports "+t.module,same([...sr.content.matchAll(/^import (\S+)$/gm)].map(m=>m[1]),t.imports));
  ck("source and audit origin-bound bytes unchanged "+t.module,pinEq(sr.hash,g.source)&&pinEq(ar.hash,g.audit));
 }
 const docChanged=Object.keys(L).filter(k=>L[k].type==="blob"&&BL[k]&&!stable(L[k],BL[k]));
 ck("actual binding changes only four bound documents",same(docChanged.sort(),["CONTROL_REVIEW_CONTRACT.json","READINESS.json","binding/ACTUAL_SOURCE_BINDING.json","binding/ACTUAL_GIT_EVIDENCE.json"].sort()));
 ck("all current role leaves unchanged after binding",Object.values(contract.roles).every(pin=>leafEq(BL[rel(pin.path)],pin)));
 ck("all current copy paths present after binding",controls.every(f=>BL[f]?.type==="blob")&&executables.every(f=>BL[f]?.type==="blob"));
 ck("five field freeze preserves strict source contract",source.includes('for key in ("status","source_commit","activation_base","root_control_review","independent_control_review")')||same(contract.freeze_fields,B.frozen_fields));
 ck("two distinct current runtime controls required",same(contract.controls_required,["root","independent"])&&contract.distinct_reviewer_strings_required===true&&source.includes('assert len(reviewers)==len(set(reviewers))==2'));
 ck("no current original archive native or ref operation",["original_requests","archive_requests","opaque_body_reads","native_processes","ref_mutations"].every(k=>B[k]===0));

 const author=J("author:AUTHOR_REPORT.json"),authorBinding=J("author:CURRENT_AUTHOR_BINDING.json"),finalLeaves=Object.fromEntries(A.author_final.tree.tree.map(e=>[e.path,e]));
 ck("actual sealed author ancestry",A.author_final.path.commit.sha===input.author_final&&same(A.author_final.path.commit.parents.map(x=>x.sha),[A.author_final.author_commit.sha])&&same(A.author_final.author_commit.parents.map(x=>x.sha),[input.binding_commit]));
 ck("actual author final subtree complete",A.author_final.path.leaf.sha===A.author_final.tree.sha&&!A.author_final.tree.truncated);
 ck("all77 roles literal through author final",Object.values(contract.roles).every(pin=>leafEq(finalLeaves[rel(pin.path)],pin)));
 ck("all111 physical destinations literal through final",grafts.every(g=>leafEq(finalLeaves[g.path],g)));
 ck("all542 cache destinations literal through final",M.entries.every(e=>leafEq(finalLeaves[rel(e.cache_path)],e.expected)));
 ck("all92 copy and83 execution paths available final",controls.every(f=>finalLeaves[f]?.type==="blob")&&executables.every(f=>stable(finalLeaves[f],L[f])));
 ck("current author source and binding pins",author.source_commit===input.source_commit&&author.binding_commit===input.binding_commit&&authorBinding.source_commit===input.source_commit&&authorBinding.binding_commit===input.binding_commit&&pinEq(H(T("author:AUTHOR_REPORT.json")),authorBinding.report_pin));
 ck("author2017 only separately attributed",author.checks_passed===2017&&author.checks_failed===0&&author.independent_approval===false&&author.native_acceptance===false);
 ck("historical three narrative fields explicitly qualified",same(author.historical_narrative_qualification.review_requirements_historical,contract.review_requirements.filter(x=>/current5bab|all531|Reader540/.test(x)))&&same(author.historical_narrative_qualification,authorBinding.historical_narrative_qualification)&&author.historical_narrative_qualification.current_authority.source===S.targets[0].source_origin_commit);
 ck("no source program metadata mutation by author",A.author_final.diff.every(d=>d.status==="ADD"&&d.path.startsWith("reflected-carry-retry/")));

 return {schema:"p196-reflected-carry-retry-independent-current-control-checks-v1",status:C.every(c=>c.pass)?"CONTROL_SOURCE_PASS_NATIVE_PENDING":"FAIL",checks_passed:C.filter(c=>c.pass).length,checks_failed:C.filter(c=>!c.pass).length,checks:C,complete_reference_count:input.references.length,complete_reference_bytes:input.references.reduce((n,r)=>n+r.hash.bytes,0),source_commit:input.source_commit,binding_commit:input.binding_commit,prior_suites_replayed:0,native_processes:0,original_requests:0,archive_requests:0,opaque_body_reads:0,parser_invocations:0,ref_mutations:0};
}

function checkReport(report,input,H,result){
 const R=Object.fromEntries(input.references.map(r=>[r.key,r])),J=k=>JSON.parse(R[k].content),contract=J("contract"),F=J("current:FULL_TYPE_INVENTORY.json"),C=[],ck=(name,pass)=>C.push({name,pass:!!pass});
 ck("current strict schema",report.schema===contract.required_report_schema);
 ck("current strict status",report.status===contract.required_status);
 ck("actual current executable identity",report.reviewed_commit===input.source_commit&&report.reviewed_tree===input.actual_git.current.path.commit.tree.sha);
 ck("actual current binding",report.source_binding_commit===input.binding_commit);
 ck("actual author final",report.author_packet_final===input.author_final&&/^[0-9a-f]{40}$/.test(input.author_final||""));
 ck("exact3/7/9/126 fixed scope",report.new_module_count===3&&report.new_endpoint_count===7&&report.new_native_stages===9&&report.old_module_count===126);
 ck("exact6 legacy modules and111 grafts",report.legacy_module_count===6&&report.legacy_graft_count===111);
 ck("current descriptor binding",report.target_descriptor_sha256===contract.target_descriptor_sha256);
 for(const[k,v]of Object.entries(contract.required_literals))ck("strict literal "+k,same(report[k],v));
 for(const k of contract.required_positive_fields)ck("strict positive "+k,typeof report[k]==="number"&&report[k]>0);
 for(const k of contract.required_nonempty_fields)ck("strict nonempty "+k,typeof report[k]==="string"&&report[k].trim().length>0);
 for(const[k,v]of Object.entries(contract.roles))ck("strict current role "+k,report[k].path===v.path&&pinEq(report[k],v));
 for(const k of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","argument_order","explicit_argument_counts"])ck("full retained map "+k,same(report[k],Object.assign({},...F.modules.map(m=>m[k]))));
 ck("all7 named endpoints",same(report.endpoints,F.modules.flatMap(x=>x.endpoints))&&report.endpoints.length===7);
 ck("correct fresh result attribution",report.checks_passed===result.checks_passed&&report.checks_failed===0&&result.checks_failed===0);
 ck("complete input counts",report.complete_ordinary_reference_count===input.references.length&&report.complete_ordinary_reference_bytes===input.references.reduce((n,r)=>n+r.hash.bytes,0));
 ck("all copy inventories admitted",report.control_copy_file_count===92&&same(report.control_copy_missing_paths,[])&&report.executable_input_file_count===83&&same(report.executable_input_missing_paths,[]));
 ck("all current physical cache counts",report.physical_graft_count===111&&report.cache_address_count===542&&report.cache_origin_count===134&&report.opaque_metadata_count===48);
 ck("retained126 and only prospective129",report.selected_provider_count===126&&report.prospective_selected_provider_count===129);
 ck("historical baseline credit kept separate",report.prior_control_authority.commit==="099b030262f7dd2fe13b2b42f9b4269efc2b0a04"&&report.prior_control_authority.replayed===false&&report.prior_control_authority.credited_as_new_checks===0);
 ck("non-author current runtime review qualified",report.reviewer_qualification.current_runtime_author===false&&report.reviewer_qualification.selected_mathematics_author===true&&report.reviewer_qualification.current_first_source_repair_author===true);
 ck("no self-independent source approval",report.source_revision.current_distinct_genuine==="648308d8bf57f4763e562c8bb51da1c97eae6549"&&report.current_mathematical_proof_credit===0);
 ck("explicit current pin interpretation",report.source_audit_changed===false&&report.source_audit_changed_semantics.includes("7182")&&report.source_audit_changed_semantics.includes("5bab"));
 ck("observer corrections preserved",report.observer_corrections.length===3&&report.observer_corrections.every(x=>x.candidate_changed===false)&&report.initial_observer_result.checks_failed===3&&same(report.candidate_corrections,[]));
 ck("sixteen substantive current findings",report.findings.length===16&&report.findings_count===16);
 ck("readiness only no native acceptance",report.current_approval===true&&report.native_acceptance===false&&report.activation_performed===false&&report.activation_owner==="Root95"&&report.original196_status==="UNRESOLVED");
 for(const k of ["mathematical_source_reviews_replayed","prior_runtime_suites_replayed","original_requests","original_parser_invocations","archive_requests","opaque_body_reads","accepted_proof_processes","native_processes","ref_mutations"])ck("no operation "+k,report[k]===0);
 return {schema:"p196-reflected-carry-retry-independent-report-contract-checks-v1",status:C.every(c=>c.pass)?"PASS":"FAIL",checks_passed:C.filter(c=>c.pass).length,checks_failed:C.filter(c=>!c.pass).length,checks:C};
}

module.exports={run,checkReport,extract,same,pinEq,pyValue,pyBlocks,frames,pairTransform};
