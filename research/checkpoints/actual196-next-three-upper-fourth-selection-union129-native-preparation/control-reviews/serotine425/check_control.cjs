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
 const hashCache=new Map(),H=s=>{if(!hashCache.has(s))hashCache.set(s,H0(s));return hashCache.get(s);};
 const C=[],ck=(name,pass)=>C.push({name,pass:!!pass}),R=Object.fromEntries(input.references.map(r=>[r.key,r])),T=k=>R[k].content,J=k=>JSON.parse(T(k));
 const prefix=input.prefix,bp=input.baseline_prefix,G=input.git_evidence,leaves=Object.fromEntries(G.current.tree.tree.map(e=>[e.path,e])),oldLeaves=Object.fromEntries(G.baseline.tree.tree.map(e=>[e.path,e])),initialLeaves=Object.fromEntries(G.initial.tree.tree.map(e=>[e.path,e]));
 const S=J("current:scope.json"),P=J("current:PROJECT_CLOSURE.json"),U=J("current:PROVIDER_UNION126.json"),CM=J("current:CORE_MANIFEST.json"),contract=J("current:CONTROL_REVIEW_CONTRACT.json"),binding=J("current:binding/ACTUAL_SOURCE_BINDING.json");
 const source=T("current:prepare_next_history_gate.py"),baseline=T("baseline:prepare_next_history_gate.py"),pd=J("current:PROGRAM_DELTA.json"),cd=J("current:CONTROL_DELTA.json"),prior=J("baseline:genuine_control"),fb=J("current:FUNCTION_BINDINGS.json");
 for(const r of input.references)ck("whole ordinary input "+r.key,r.complete===true&&pinEq(H(r.content),r.hash)&&!/original_job_|\.olean$|\.tar\.gz$|\.zip$|\.log$/.test(r.path));
 ck("current source actual commit",G.current.commit.sha===input.source_commit&&input.source_commit==="680e2620881dc58408a2f455e89d929e63eb0072");
 ck("current actual source tree/path",G.current.path.commit.sha===input.source_commit&&G.current.path.leaf.sha===G.current.tree.sha&&!G.current.tree.truncated);
 ck("current actual sole initial-core parent",same(G.current.commit.parents.map(v=>v.sha),[G.initial.path.commit.sha])&&G.initial.path.commit.sha==="1ea64c4f1ccfa8310639ace21d5bd9c8bb20fae7");
 ck("exact missing-copy repair2ADD1MOD",same(G.current.diff.map(d=>[d.status,d.path.slice(prefix.length+1)]),[["ADD","AUTHOR_CHECKS.json"],["ADD","AUTHOR_OUTPUT_COPY_CORRECTION.json"],["MODIFY","CORE_MANIFEST.json"]]));
 ck("truthful author-summary copy input",J("current:AUTHOR_CHECKS.json").author_only===true&&J("current:AUTHOR_CHECKS.json").independent_approval===false&&J("current:AUTHOR_CHECKS.json").checks_failed===0);
 const corr=J("current:AUTHOR_OUTPUT_COPY_CORRECTION.json");
 ck("initial omission is disclosed",same(corr.original_missing_paths,["AUTHOR_CHECKS.json"])&&corr.initial_controls_not_approved===true&&corr.native_attempts===0);
 ck("prior accepted-runtime control reused only",prior.reviewed_commit===input.baseline_commit&&prior.status==="CONTROL_SOURCE_PASS_NATIVE_PENDING"&&prior.checks_failed===0&&prior.native_acceptance===false);
 const controls=pyValue(source,"CONTROL_FILES"),execs=pyValue(source,"EXECUTABLE_INPUT_FILES"),pins=pyValue(source,"INPUT_PINS"),mods=pyValue(source,"EXPECTED_MODULES"),eps=pyValue(source,"EXPECTED_ENDPOINTS");
 ck("all92 unique control copies",controls.length===92&&new Set(controls).size===92);
 ck("all83 unique executable inputs",execs.length===83&&new Set(execs).size===83);
 ck("initial actual missing copy exactlyAUTHOR",same(controls.filter(n=>!initialLeaves[n]),["AUTHOR_CHECKS.json"]));
 for(const n of controls)ck("actual current required control file "+n,leaves[n]?.type==="blob"&&leaves[n]?.mode==="100644"&&leaves[n].size>0);
 for(const n of execs)ck("actual current executable file "+n,leaves[n]?.type==="blob"&&leaves[n].sha===initialLeaves[n]?.sha&&leaves[n].size===initialLeaves[n]?.size);
 ck("three exact modules",same(mods,S.targets.map(t=>t.module))&&mods.length===3);
 ck("seven exact endpoints",same(eps,S.targets.flatMap(t=>t.endpoints))&&eps.length===7);
 ck("scope3/7/9/126",S.new_module_count===3&&S.new_endpoint_count===7&&S.new_native_stages===9&&S.old_module_count===126&&S.provider_union_count===126);
 ck("prepared five-field scope remains unarmed",S.status==="PREPARED_CURRENT_CONTROLS_PENDING"&&["source_commit","activation_base","root_control_review","independent_control_review"].every(k=>S[k]===null));
 ck("descriptor computed from complete targets",H(JSON.stringify(canon(S.targets))).sha256===contract.target_descriptor_sha256&&source.includes('TARGET_DESCRIPTOR_SHA="'+contract.target_descriptor_sha256+'"'));
 ck("current contract actual source",contract.reviewed_commit===input.source_commit&&contract.source_identity_binding_pending===false&&contract.actual_installer_core===input.source_commit);
 ck("current binding exact actual source/tree/subtree",binding.source_commit===input.source_commit&&binding.source_tree===G.current.commit.tree.sha&&binding.source_subtree===G.current.path.leaf.sha);
 ck("current binding source-only",binding.activation_ready===false&&binding.independent_approval===false&&binding.controls_pending===true);
 ck("current counts contract",contract.new_module_count===3&&contract.new_endpoint_count===7&&contract.new_native_stages===9&&contract.old_module_count===126&&contract.legacy_graft_count===111);
 ck("contract schema and strict source status",contract.required_report_schema==="p196-next-three-two-ten-fifteen-four-control-review-v1"&&contract.required_status==="CONTROL_SOURCE_PASS_NATIVE_PENDING");
 ck("current contract roles and binding roles exact",same(contract.roles,Object.fromEntries(Object.entries(binding.roles).map(([k,v])=>[k,Object.fromEntries(Object.entries(v).filter(([f])=>f!=="actual_leaf"))])))&&Object.keys(contract.roles).length===77);
 ck("current74 pins and binding exact",Object.keys(pins).length===74&&same(pins,binding.input_pins));
 for(const [role,pin]of Object.entries(contract.roles)){
  const rel=pin.path.slice(prefix.length+1),leaf=leaves[rel],held=R["current:"+rel],old=prior[role];
  ck("current role path/leaf "+role,pin.path.startsWith(prefix+"/")&&leaf?.type==="blob"&&leaf.mode==="100644"&&leaf.sha===pin.git_blob&&leaf.size===pin.bytes);
  ck("current role full bytes or exact prior approval "+role,held?pinEq(H(held.content),pin):!!old&&pinEq(old,pin)&&old.path===bp+"/"+rel&&oldLeaves[rel]?.sha===leaf?.sha);
 }
 const oldPins=pyValue(baseline,"INPUT_PINS");
 for(const [rel,pin]of Object.entries(pins)){
  const leaf=leaves[rel],held=R["current:"+rel];
  ck("current input pin "+rel,leaf?.type==="blob"&&leaf.mode==="100644"&&leaf.sha===pin.git_blob&&leaf.size===pin.bytes&&(held?pinEq(H(held.content),pin):pinEq(oldPins[rel],pin)&&oldLeaves[rel]?.sha===leaf.sha));
 }
 ck("four complete program pairs",pd.programs.length===4);
 for(const p of pd.programs){const before=T("baseline:"+p.path),after=T("current:"+p.path);
  ck("whole program pin "+p.path,pinEq(H(before),p.before)&&pinEq(H(after),p.after));
  ck("whole program forward "+p.path,frames(before,p.frames)===after);
  ck("whole program inverse "+p.path,frames(after,p.frames,true)===before);
 }
 ck("controller27 frames30 occurrences",pd.programs.find(p=>p.path==="prepare_next_history_gate.py").frames.length===27&&pd.programs.find(p=>p.path==="prepare_next_history_gate.py").frames.reduce((n,f)=>n+f.count,0)===30);
 const nb=pyBlocks(source),ob=pyBlocks(baseline),nm=pyBlocks(nb.NativeGate,true),om=pyBlocks(ob.NativeGate,true);
 ck("all28 top-level blocks retained",Object.keys(nb).length===28&&same(Object.keys(nb),Object.keys(ob)));
 ck("onlyfour expected top blocks changed",same(Object.keys(nb).filter(n=>nb[n]!==ob[n]),["load_scope","bind_control_review","preflight","NativeGate"]));
 for(const [n,d]of Object.entries(fb.controller_blocks))ck("complete controller block "+n,pinEq(H(nb[n]),d.after)&&pinEq(H(ob[n]),d.before)&&(nb[n]===ob[n])===d.literal);
 ck("allseven native methods retained",Object.keys(nm).length===7&&same(Object.keys(nm),Object.keys(om)));
 for(const [n,d]of Object.entries(fb.native_methods))ck("complete native method "+n,pinEq(H(nm[n]),d.after)&&pinEq(H(om[n]),d.before)&&(nm[n]===om[n])===d.literal);
 ck("strict stage5290 exact",nm.stage===om.stage&&H(nm.stage).bytes===5290&&H(nm.stage).sha256==="70080dd2d6620a526914134aa1823674e0bb9be56857b2817c4f62e409ff6edc");
 ck("prepare and budgets literal",nb.prepare===ob.prepare&&nb.native_limits===ob.native_limits&&nb.child_limits===ob.child_limits);
 ck("native onlythree completed modules",nm.execute.includes('len(self.receipts)==9 and len(self.accepted)==3')&&nm.execute.includes('"strict_compilations":3,"official_same_object_replays":3,"native_processes":9,'));
 ck("acceptance only after current full audit",nm.execute.indexOf('assert audit_axioms==compile_axioms')<nm.execute.indexOf('self.accepted[module]=accepted')&&nm.direct_dependencies.includes('assert module in self.accepted'));
 ck("all23 exact metadata/program pairs",cd.pairs.length===23);
 for(const p of cd.pairs){const before=T("baseline:"+p.path),after=T((["CONTROL_REVIEW_CONTRACT.json","READINESS.json"].includes(p.path)?"initial:":"current:")+p.path);
  ck("metadata pair full pins "+p.path,pinEq(H(before),p.before)&&pinEq(H(after),p.after));
  ck("metadata full forward "+p.path,pairTransform(before,p)===after);
  ck("metadata full inverse "+p.path,pairTransform(after,p,true)===before);
 }

 ck("selected126 union entire bytes literal",T("current:PROVIDER_UNION126.json")===T("baseline:PROVIDER_UNION126.json")&&U.provider_count===126&&U.source_object_files===252);
 ck("selected124 prefix literal",T("current:PROVIDER_UNION124.json")===T("baseline:PROVIDER_UNION124.json")&&same(U.providers.slice(0,124),J("current:PROVIDER_UNION124.json").providers));
 const keys=["module","imports","source","object","restoration","accepted_key","acceptance_kind"];
 ck("all126 exact project rows",P.old_modules.length===126&&same(P.old_modules,U.providers.map(n=>Object.fromEntries(keys.map(k=>[k,n[k]])))));
 for(let i=0;i<U.providers.length;i++)ck("unchanged complete provider row "+U.providers[i].module,same(P.old_modules[i],Object.fromEntries(keys.map(k=>[k,U.providers[i][k]]))));
 ck("allthree exact target projections",same(P.new_modules,S.targets.map(t=>({module:t.module,imports:t.imports,endpoints:t.endpoints}))));
 ck("exact129 ordered graph",P.project_order.length===129&&same(P.project_order,[...U.order,...mods])&&new Set(P.project_order).size===129);
 ck("exact248 P196-only edges",Object.values(P.project_edges).reduce((n,a)=>n+a.length,0)===248);
 const seen=new Set();for(const n of [...P.old_modules,...P.new_modules]){const d=n.imports.filter(s=>s.startsWith("P196."));ck("exact ordered adjacency "+n.module,same(P.project_edges[n.module],d)&&d.every(x=>seen.has(x)));seen.add(n.module);}
 ck("all declared graph nodes only",same(Object.keys(P.project_edges).sort(),P.project_order.slice().sort())&&same(P.unselected_dependencies,[])&&P.native_reexecution_of_old===0);
 ck("selected old/new disjoint",mods.every(n=>!U.order.includes(n)));
 ck("excluded Task33 and Task42 absent",!P.project_order.some(n=>/OneSixFourteenEightReturnObstruction$|OneFiveThirteenNineReturnFrontier$/.test(n)));
 const oldTargets=pyValue(baseline,"EXPECTED_MODULES");ck("four accepted previous targets excluded",oldTargets.every(n=>!P.project_order.includes(n)));
 for(const n of ["INTAKE.json","minimal-dependency-closure.json","EXTRA_RECEIVED_TASK19_TASK26_PLAN.json","TASK19_TASK26_TRANSPORT_EXCEPTION.json","RESTORATION_CONTRACT.json","RESTORATION_DELTA.json"])ck("literal historical authority "+n,T("current:"+n)===T("baseline:"+n));
 const gf=J("current:ORIGINAL_GIT_BINDINGS.json");ck("literal111 original destination bindings",T("current:ORIGINAL_GIT_BINDINGS.json")===T("baseline:ORIGINAL_GIT_BINDINGS.json")&&gf.grafts.length===111);
 for(const g of gf.grafts){const leaf=leaves[g.path];ck("actual physical graft "+g.path,leaf?.type==="blob"&&leaf.mode==="100644"&&leaf.sha===g.git_blob&&leaf.size===g.bytes&&oldLeaves[g.path]?.sha===leaf.sha);}
 ck("original-members exact retained tree",leaves["original-members"]?.sha==="62b1b5611cee8407d8cb129424e0f6cb4cfefdfc");
 ck("original92 exact retained archive metadata",leaves["original92-actual-evidence.tar.gz"]?.sha==="1f70556031ef5f7113c9a85e8c8b6829f9af1c4f"&&leaves["original92-actual-evidence.tar.gz"]?.size===5577941);
 const supports=Object.keys(oldLeaves).filter(p=>!p.includes("/")&&(/^restore.*\.py$/.test(p)||["original_provider.py","validate_received_originals.py"].includes(p)));
 ck("all17 inherited support programs",supports.length===17);
 for(const n of supports)ck("literal current support program "+n,leaves[n]?.sha===oldLeaves[n]?.sha&&leaves[n]?.size===oldLeaves[n]?.size&&leaves[n]?.mode==="100644");
 const M=J("current:GIT_ORIGIN_CACHE_MANIFEST.json"),OM=J("baseline:GIT_ORIGIN_CACHE_MANIFEST.json"),CB=J("current:ORIGIN_CACHE_BINDING.json");
 ck("cache540/132/48",M.entries.length===540&&Object.keys(M.original_api_commits).length===132&&M.entries.filter(e=>e.content_kind!=="utf8").length===48&&CB.address_count===540&&CB.original_api_commit_count===132&&CB.opaque_member_count===48);
 ck("all531 previous mappings retained",OM.entries.length===531&&M.entries.slice(0,531).every((e,i)=>same({...e,cache_path:e.cache_path.replace(prefix,bp)},OM.entries[i])));
 ck("all125 previous API origins literal",Object.keys(OM.original_api_commits).length===125&&Object.entries(OM.original_api_commits).every(([k,v])=>same(M.original_api_commits[k],v)));
 ck("nine new ordinary mappings only",M.entries.slice(531).length===9&&M.entries.slice(531).every(e=>e.content_kind==="utf8"&&!/\.log$|\.olean$|\.tar\.gz$|\.zip$/.test(e.original_path)));
 ck("cache prefix/status/current reader agreement",CB.cache_prefix===prefix+"/origin-cache"&&CB.status==="ACTUAL_DATA_SNAPSHOT_BOUND"&&T("current:git_origin_cache.py").includes("ADDRESS_COUNT, ORIGIN_COUNT, OPAQUE_COUNT = 540, 132, 48")&&T("current:git_origin_cache.py").includes(prefix));
 ck("actual cache subtree pin",leaves["origin-cache"]?.sha===CB.snapshot_cache_tree&&binding.cache_tree===CB.snapshot_cache_tree);
 ck("cache manifest whole pin",pinEq(CB.manifest_origin,H(T("current:GIT_ORIGIN_CACHE_MANIFEST.json")))&&CB.manifest_origin.commit===CB.snapshot_commit&&CB.manifest_origin.path===prefix+"/GIT_ORIGIN_CACHE_MANIFEST.json");
 for(const e of M.entries){const rel=e.cache_path.slice(prefix.length+1),l=leaves[rel],pin=e.expected;ck("actual cache leaf "+e.original_commit+":"+e.original_path,e.cache_path.startsWith(prefix+"/origin-cache/")&&l?.type==="blob"&&l.mode==="100644"&&l.sha===pin.git_blob_sha1&&l.size===pin.bytes&&e.original_leaf.sha===l.sha&&e.original_leaf.size===l.size);}
 for(const [key,a]of Object.entries(G.origins)){const r=R["origin:"+key],e=M.entries.find(e=>e.original_commit===r.ref&&e.original_path===r.path);ck("current source/audit/genuine actual origin "+key,!!e&&a.commit.sha===r.ref&&a.commit.tree.sha===e.original_root_tree&&a.leaf.sha===r.hash.git_blob&&a.leaf.size===r.hash.bytes&&e.expected.sha256===r.hash.sha256&&same(M.original_api_commits[r.ref],a.commit));}
 const F=J("current:FULL_TYPE_INVENTORY.json"),allow=J("current:SOURCE_REVIEW_SCHEMA_ALLOWLIST.json");
 ck("current full inventory3/7",F.new_module_count===3&&F.new_endpoint_count===7&&F.modules.length===3&&same(F.modules.map(v=>v.module),mods));
 ck("exact current source-review allowlist",allow.schema==="p196-next-three-source-review-schema-allowlist-v1"&&same(allow.allowed,["p196-independent-source-api-review-v1"])&&same(Object.keys(allow.per_module).sort(),mods.slice().sort()));
 const fullTypes={},rawTypes={},callCounts=[];
 for(let i=0;i<S.targets.length;i++){
  const t=S.targets[i],sp=t.source_path.slice(prefix.length+1),ap=t.audit_path.slice(prefix.length+1),body=T("current:"+sp),audit=T("current:"+ap),review=J("current:"+t.original_source_review.local_file),x=extract(body,audit,t.module),f=F.modules[i];
  for(const [role,text]of [["source",body],["audit",audit]]){
   const pin={bytes:t[role+"_bytes"],sha256:t[role+"_sha256"],git_blob:t[role+"_git_blob"]},o=R["origin:"+t.module+":"+role];
   ck("target whole exact original "+t.module+":"+role,text===o.content&&pinEq(H(text),pin)&&o.ref===t[role+"_origin_commit"]&&o.path===t[role+"_origin_path"]);
   ck("target actual path "+t.module+":"+role,t[role+"_path"]===prefix+"/"+(role==="source"?sp:ap)&&leaves[role==="source"?sp:ap]?.sha===pin.git_blob);
   const aliases=role==="source"?["source_origin_commit","source_snapshot","source_origin"]:["audit_origin_commit","audit_snapshot","audit_origin"];
   const values=aliases.filter(k=>k in review).map(k=>review[k]);if("commit" in review[role])values.push(review[role].commit);
   ck("strict report aliases/path "+t.module+":"+role,values.length>0&&values.every(v=>v===o.ref)&&review[role].path===o.path&&pinEq(review[role],pin));
  }
  ck("target genuine whole bytes "+t.module,T("current:"+t.original_source_review.local_file)===T("origin:"+t.module+":genuine")&&pinEq(H(T("current:"+t.original_source_review.local_file)),t.original_source_review));
  ck("target strict reviewed snapshot/status "+t.module,review.reviewed_commit===t.review_snapshot_commit&&allow.reviewed_snapshot_commit_per_module[t.module]===t.review_snapshot_commit&&review.status==="SOURCE_API_PASS_NATIVE_PENDING"&&review.native_acceptance===false&&review.checks_failed===0&&same(review.blockers,[]));
  ck("target exact standard map schema "+t.module,review.schema===allow.per_module[t.module]&&review.schema===t.source_review_schema&&t.source_review_schema==="p196-independent-source-api-review-v1"&&t.source_review_representation==="standard-endpoint-maps-trimmed"&&allow.representation_per_module[t.module]===t.source_review_representation);
  ck("target exact declaration endpoints "+t.module,same(x.endpoints,t.endpoints)&&same(review.endpoints,t.endpoints)&&same(f.endpoints,t.endpoints));
  ck("target numeric imported count "+t.module,typeof review.explicit_imported_types==="number"&&review.explicit_imported_types===t.endpoints.length&&t.explicit_imported_types===t.endpoints.length&&allow.explicit_imported_types_representation_per_module[t.module]==="exact-count");
  for(const k of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","argument_order","explicit_argument_counts"])ck("all complete type/caller map "+t.module+":"+k,same(x[k],review[k])&&same(x[k],f[k]));
  ck("source and audit raw equality "+t.module,same(x.raw_public_types,x.raw_expanded_types)&&review.full_expanded_audit_matches_public_type_byte_for_byte===true);
  ck("complete source imports "+t.module,same([...body.matchAll(/^import (\S+)$/gm)].map(m=>m[1]),t.imports));
  ck("complete audit import "+t.module,same([...audit.matchAll(/^import (\S+)$/gm)].map(m=>m[1]),[t.module]));
  for(const ep of x.endpoints)ck("complete explicit imported caller "+ep,x.calls[ep].name===ep&&same(x.calls[ep].args,x.argument_order[ep])&&x.explicit_argument_counts[ep]===t.explicit_argument_counts[ep]);
  ck("all source/audit axiom prints "+t.module,same([...body.matchAll(/^#print axioms (\S+)$/gm)].map(m=>m[1]),t.source_axiom_commands)&&same([...audit.matchAll(/^#print axioms (\S+)$/gm)].map(m=>m[1]),t.audit_axiom_commands)&&same(t.audit_axiom_commands,t.endpoints));
  Object.assign(fullTypes,x.full_public_types);Object.assign(rawTypes,x.raw_public_types);callCounts.push(...x.endpoints.map(n=>x.explicit_argument_counts[n]));
 }
 ck("seven complete imported callers9/9/9/7/8/9/9",same(callCounts,[9,9,9,7,8,9,9]));
 ck("exact raw type sizes947/1165/1902/197/211/222/1924",same(eps.map(n=>H(rawTypes[n]).bytes),[947,1165,1902,197,211,222,1924]));
 ck("full current guarded selector type",rawTypes[eps[6]].includes("(a = 0 → c = 1)")&&!rawTypes[eps[6]].includes("(a = 0 → b = 1)"));
 ck("fresh upper-bound module excluded",!JSON.stringify(S.targets).includes("TenFourThreeUpperBoundSelection"));
 const readiness=J("current:READINESS.json");
 ck("documentary readiness actual source, not acceptance",readiness.source_commit===input.source_commit&&readiness.source_identity_binding_pending===false&&readiness.activation_ready===false&&readiness.native_acceptance===false&&readiness.root_control_review===null&&readiness.independent_control_review===null);
 ck("all required original/native zero latches",["old_builds","old_replays","new_tool_builds","new_trace_files","new_ledger_entries"].every(k=>S[k]===0)&&S.receiver_original_requests_in_this_gate===0);

 ck("actual DATA commit/tree/cache binding",G.data_cache.commit.sha===CB.snapshot_commit&&G.data_cache.commit.tree.sha===CB.snapshot_tree&&G.data_cache.leaf.sha===CB.snapshot_cache_tree);
 ck("actual current binding sole source parent",G.binding.path.commit.sha===input.binding_commit&&same(G.binding.path.commit.parents.map(p=>p.sha),[input.source_commit]));
 ck("actual binding only2 documentary changes2 additions",same(G.binding.diff.map(d=>[d.status,d.path.slice(prefix.length+1)]),[["MODIFY","CONTROL_REVIEW_CONTRACT.json"],["MODIFY","READINESS.json"],["ADD","binding/ACTUAL_GIT_EVIDENCE.json"],["ADD","binding/ACTUAL_SOURCE_BINDING.json"]]));
 ck("bound contract complete pin",pinEq(binding.bound_contract,H(T("current:CONTROL_REVIEW_CONTRACT.json"))));
 ck("bound readiness complete pin",pinEq(binding.bound_readiness,H(T("current:READINESS.json"))));
 ck("source contract pin retained",pinEq(binding.source_contract,H(T("initial:CONTROL_REVIEW_CONTRACT.json"))));
 ck("source readiness pin retained",pinEq(binding.source_readiness,H(T("initial:READINESS.json"))));
 ck("bound documented copy counts current",binding.control_file_inventory.files===92&&same(binding.control_file_inventory.missing,[])&&binding.executable_file_inventory.files===83&&same(binding.executable_file_inventory.missing,[]));
 ck("superseded initial source and binding disclosed",binding.initial_source==="1ea64c4f1ccfa8310639ace21d5bd9c8bb20fae7"&&binding.initial_binding_superseded==="95ee47466786b975ff7e180749d8f64d7ed19225");
 ck("current source input count/role count exact",CM.input_count===74&&CM.role_count===77&&same(CM.roles,contract.roles));
 const pinChanged=Object.keys(pins).filter(n=>!pinEq(pins[n],oldPins[n]));
 ck("onlyseven executable input pins changed",same(pinChanged,["PROJECT_CLOSURE.json","FULL_TYPE_INVENTORY.json","git_origin_cache.py","ORIGIN_CACHE_BINDING.json","GIT_ORIGIN_CACHE_MANIFEST.json","SOURCE_REVIEW_SCHEMA_ALLOWLIST.json","source_review_contract.py"]));
 ck("workflow invokes only current prefix",T("current:research-serotine95-next-history.yml.txt").includes(prefix)&&!T("current:research-serotine95-next-history.yml.txt").includes(bp));
 ck("repeated preflight evidence remains same scope",nm.execute.includes("        preflight()")&&nb.preflight.includes('for name in CONTROL_FILES:')&&nb.collect.includes('for name in CONTROL_FILES:'));



 if(G.author_final){
  const AF=G.author_final,AR=J("author:PUBLICATION_READBACK.json"),AT=J("author:RETURNED_REPRODUCTION.json"),AS=J("author:FINAL_STATUS.json"),AP=J("author:AUTHOR_REPORT.json");
  ck("author final actual sole author parent",AF.commit.sha==="8fa5e809878999f80a79eacaae33f698fc2e1f7d"&&same(AF.commit.parents.map(p=>p.sha),[AF.author_commit.sha]));
  ck("author publication sole current binding parent",same(AF.author_commit.parents.map(p=>p.sha),[input.binding_commit])&&AF.binding_commit.sha===input.binding_commit);
  ck("author actual final subtree complete",AF.tree.sha===AF.leaf.sha&&AF.tree.truncated===false&&AF.leaf.type==="tree");
  ck("author publication exact39 ordinary additions",AF.author_diff.length===39&&AF.author_diff.every(d=>d.status==="ADD"&&d.path.startsWith(prefix+"/author_checks/")));
  ck("author final exactthree documentary additions",same(AF.final_diff.map(d=>[d.status,d.path.slice(prefix.length+1)]),[["ADD","PUBLICATION_READBACK.json"],["ADD","author_checks/FINAL_STATUS.json"],["ADD","author_checks/RETURNED_REPRODUCTION.json"]]));
  const finalLeaves=Object.fromEntries(AF.tree.tree.filter(e=>e.type==="blob").map(e=>[e.path,e]));
  const expectedBound={"CONTROL_REVIEW_CONTRACT.json":H(T("current:CONTROL_REVIEW_CONTRACT.json")),"READINESS.json":H(T("current:READINESS.json"))};
  ck("author final preserves every current core blob except exacttwo bound documents",G.current.tree.tree.filter(e=>e.type==="blob").every(e=>{const h=expectedBound[e.path],z=finalLeaves[e.path];return z&&z.mode===e.mode&&z.type===e.type&&z.sha===(h?h.git_blob:e.sha)&&z.size===(h?h.bytes:e.size);}));
  for(const key of ["author:PUBLICATION_READBACK.json","author:RETURNED_REPRODUCTION.json","author:FINAL_STATUS.json","author:AUTHOR_REPORT.json"]){
   const r=R[key],leaf=finalLeaves[r.path.slice(prefix.length+1)];ck("whole actual author document "+key,leaf&&leaf.mode==="100644"&&leaf.sha===r.hash.git_blob&&leaf.size===r.hash.bytes);
  }
  ck("author receipt exactcurrent source and binding",AR.current_source===input.source_commit&&AR.current_binding===input.binding_commit&&AR.author_commit===AF.author_commit.sha);
  ck("author result attribution3132 separate",AR.source_checks_passed===3132&&AR.source_checks_failed===0&&AT.source_checks_passed===3132&&AT.input_checks_passed===108&&AT.checks_passed===3240&&AT.checks_failed===0);
  ck("author ordinary references attribution78",AR.complete_reference_count===78&&AT.reference_count===78&&AT.reference_bytes===11812126);
  ck("author current status retains false native authority",AS.source_commit===input.source_commit&&AS.binding_commit===input.binding_commit&&AS.native_acceptance===false&&AS.independent_approval===false);
  ck("author exactfixed scope",same(AS.scope,{modules:3,endpoints:7,stages:9,selected_providers:126}));
 }

 return {schema:"p196-next-three-fourth-four-independent-current-checks-v1",status:C.every(v=>v.pass)?"CONTROL_SOURCE_PASS_NATIVE_PENDING":"FAIL",checks_passed:C.filter(v=>v.pass).length,checks_failed:C.filter(v=>!v.pass).length,checks:C,reviewed_commit:input.source_commit,whole_ordinary_references:input.references.length,original_requests:0,archive_requests:0,opaque_body_reads:0,native_processes:0,parser_invocations:0,prior_suite_replays:0,ref_mutations:0};
}

function checkReport(report,input,H,current){
 const C=[],ck=(name,pass)=>C.push({name,pass:!!pass}),R=Object.fromEntries(input.references.map(r=>[r.key,r])),contract=JSON.parse(R["current:CONTROL_REVIEW_CONTRACT.json"].content),scope=JSON.parse(R["current:scope.json"].content),inventory=JSON.parse(R["current:FULL_TYPE_INVENTORY.json"].content);
 ck("current strict control schema",report.schema===contract.required_report_schema);
 ck("exact source-only control status",report.status===contract.required_status&&report.native_acceptance===false);
 ck("actual source commit/tree",report.reviewed_commit===input.source_commit&&report.reviewed_tree===input.git_evidence.current.commit.tree.sha);
 ck("exact current binding commit",report.source_binding_commit===input.binding_commit);
 for(const k of ["new_module_count","new_endpoint_count","new_native_stages","old_module_count","legacy_module_count","legacy_graft_count","target_descriptor_sha256"])ck("exact contract field "+k,report[k]===contract[k]);
 for(const [k,v]of Object.entries(contract.required_literals))ck("literal admission field "+k,same(report[k],v));
 for(const k of contract.required_positive_fields)ck("positive admission field "+k,typeof report[k]==="number"&&report[k]>0);
 for(const k of contract.required_nonempty_fields)ck("nonempty admission field "+k,typeof report[k]==="string"&&report[k].trim().length>0);
 for(const [role,pin]of Object.entries(contract.roles))ck("complete actual admission role "+role,same(report[role],pin));
 ck("fresh source count exact",report.checks_passed===current.checks_passed&&current.checks_failed===0);
 ck("both target counts preserved",report.modules.length===3&&report.endpoints.length===7&&same(report.modules,scope.targets.map(t=>t.module))&&same(report.endpoints,scope.targets.flatMap(t=>t.endpoints)));
 for(const k of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","argument_order","explicit_argument_counts"])ck("complete current report map "+k,same(report[k],Object.assign({},...inventory.modules.map(m=>m[k]))));
 ck("selected126 only",report.selected_provider_count===126&&report.prospective_selected_provider_count===129&&report.global_received_pool_not_selected===true);
 ck("all92 copied-control inputs bound",report.control_copy_file_count===92&&report.control_copy_missing_paths.length===0);
 ck("all83 executable inputs bound",report.executable_input_file_count===83&&report.executable_input_missing_paths.length===0);
 ck("all111 physical grafts and540 cache leaves bound",report.physical_graft_count===111&&report.cache_address_count===540&&report.cache_origin_count===132&&report.opaque_metadata_count===48);
 ck("current author/runtime independence disclosed",report.source_author==="Native117"&&report.reviewer_qualification.current_runtime_author===false&&report.reviewer_qualification.selected_mathematics_author===true);
 ck("initial missing-copy blocker retained",report.candidate_corrections.initial_source==="1ea64c4f1ccfa8310639ace21d5bd9c8bb20fae7"&&report.candidate_corrections.current_source===input.source_commit&&same(report.candidate_corrections.missing_paths,["AUTHOR_CHECKS.json"]));
 ck("observer correction disclosure preserved",report.observer_corrections.length===1&&report.observer_corrections[0].kind==="reviewer-only");
 ck("all current input counts",report.complete_ordinary_reference_count===input.references.length&&report.complete_ordinary_reference_bytes===input.references.reduce((n,r)=>n+r.hash.bytes,0));
 ck("genuine source reports reused not credited as new",report.mathematical_source_reviews_replayed===0&&report.current_mathematical_proof_credit===0&&report.prior_runtime_suites_replayed===0);
 ck("only Root owns activation",report.activation_performed===false&&report.activation_owner==="/root"&&report.current_approval===true);
 for(const k of ["original_requests","original_parser_invocations","archive_requests","opaque_body_reads","accepted_proof_processes","native_processes","ref_mutations"])ck("zero "+k,report[k]===0);
 ck("meaningful current findings",report.findings.length>=15&&report.findings_count===report.findings.length);
 ck("P196 remains unresolved",report.original196_status==="UNRESOLVED");
 if(input.git_evidence.author_final)ck("actual author final parent",report.author_packet_final===input.git_evidence.author_final.commit.sha);
 return {schema:"p196-next-three-fourth-four-independent-report-contract-v1",status:C.every(c=>c.pass)?"PASS":"FAIL",checks_passed:C.filter(c=>c.pass).length,checks_failed:C.filter(c=>!c.pass).length,checks:C};
}

module.exports={run,checkReport,extract,pyValue,pyBlocks,frames,pairTransform};
