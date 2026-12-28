"use strict";
function checkRetryRuntime(T,E,H){
 const rawH=H,memo=new Map();H=x=>{if(!memo.has(x))memo.set(x,rawH(x));return memo.get(x);};
 const checks=[],C=(name,pass,detail)=>checks.push({name,pass:pass===true,...(detail===undefined?{}:{detail})});
 const canon=x=>Array.isArray(x)?x.map(canon):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])])):x,eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b)),clone=x=>JSON.parse(JSON.stringify(x));
 const pin=(s,p)=>{const h=H(s);return h.bytes===p.bytes&&h.sha256===p.sha256&&h.git_blob===(p.git_blob||p.git_blob_sha1);};
 const j=k=>JSON.parse(T[k]),M=j("file:CORE_MANIFEST.json"),B=j("binding"),R=j("contract"),S=j("file:scope.json"),oldS=j("old:scope.json"),P=j("file:PROGRAM_DELTA.json"),D=j("file:CONTROL_DELTA.json"),K=j("file:GIT_ORIGIN_CACHE_MANIFEST.json"),oldK=j("old:GIT_ORIGIN_CACHE_MANIFEST.json"),Q=j("file:PROJECT_CLOSURE.json"),oldQ=j("old:PROJECT_CLOSURE.json"),F=j("file:FULL_TYPE_INVENTORY.json"),A=j("file:SOURCE_REVIEW_SCHEMA_ALLOWLIST.json"),G=j("old:grafts"),U=j("old:providers"),fn=j("file:FUNCTION_BINDINGS.json"),s=T["file:prepare_next_history_gate.py"],os=T["old:prepare_next_history_gate.py"];
 const now=new Map(E.current_tree.tree.map(x=>[x.path,x])),old=new Map(E.baseline_tree.tree.map(x=>[x.path,x])),prefix=E.prefix+"/",at=p=>now.get(p.startsWith(prefix)?p.slice(prefix.length):p),leaf=(p,h)=>{const x=at(p);return x?.type==="blob"&&x.sha===(h.git_blob||h.git_blob_sha1)&&x.size===h.bytes;};
 C("actual retry core sole data parent",E.core==="2dc1e3ec7c55a3762ea6aab81410166caedf3325"&&E.core_metadata.sha===E.core&&E.core_metadata.tree.sha===E.core_tree&&eq(E.core_metadata.parents.map(x=>x.sha),["7dca06b389990f66f771c98d2bf56c413d3bad0a"]));
 C("actual complete retry subtree",E.current_path.chain[0].sha===E.core_tree&&E.current_path.leaf.sha===E.current_tree.sha&&!E.current_tree.truncated);
 C("actual bound core and current strict contract",B.source_commit===E.core&&B.source_tree===E.core_tree&&B.source_subtree===E.current_tree.sha&&R.reviewed_commit===E.core&&R.source_identity_binding_pending===false&&eq(Object.fromEntries(Object.entries(B.roles).map(([k,v])=>[k,{path:v.path,bytes:v.bytes,sha256:v.sha256,git_blob:v.git_blob}])),R.roles));
 for(const r of E.references)C("whole ordinary reference "+r.id,pin(T[r.id],r.pin));
 for(const[n,p]of Object.entries(M.files))C("current actual prepared file "+n,pin(T["file:"+n],p)&&leaf(n,p));
 for(const p of P.programs){const baseline=T["old:"+p.path],current=T["file:"+p.path];let forward=baseline,reverse=current;C("exact both executable pins "+p.path,pin(baseline,p.before)&&pin(current,p.after));for(const f of p.frames){C("unique forward frame "+p.path+" "+f.label,forward.split(f.before).length-1===1&&f.count===1);forward=forward.replace(f.before,f.after);}C("entire executable forward "+p.path,forward===current);for(const f of [...p.frames].reverse()){C("unique inverse frame "+p.path+" "+f.label,reverse.split(f.after).length-1===1);reverse=reverse.replace(f.after,f.before);}C("entire executable inverse "+p.path,reverse===baseline);}
 C("only five controller and one reader constant frames",P.programs.length===2&&P.programs[0].path==="prepare_next_history_gate.py"&&P.programs[0].frames.length===5&&P.programs[1].path==="git_origin_cache.py"&&P.programs[1].frames.length===1);
 for(const p of P.literal_programs)C("entire literal program "+p,T["file:"+p]===T["old:"+p]);
 C("all28 callables and7 methods declared literal",Object.keys(fn.controller_blocks).length===28&&Object.values(fn.controller_blocks).every(x=>x.literal===true)&&Object.keys(fn.native_methods).length===7&&Object.values(fn.native_methods).every(x=>x.literal===true));
 const stage=s.slice(s.indexOf("    def stage("),s.indexOf("    def execute("));
 C("strict native stage5290 exact",H(stage).bytes===5290&&H(stage).sha256==="70080dd2d6620a526914134aa1823674e0bb9be56857b2817c4f62e409ff6edc"&&stage===os.slice(os.indexOf("    def stage("),os.indexOf("    def execute(")));
 for(const [start,end]of [["def preflight(","\ndef provider_module("],["def prepare(","\ndef native_limits("],["def restore_original_imports(","\ndef prepare("]]){C("complete literal authority body "+start,s.slice(s.indexOf(start),s.indexOf(end,s.indexOf(start)))===os.slice(os.indexOf(start),os.indexOf(end,os.indexOf(start))));}
 function applyOps(data,ops,inverse){let v=clone(data);for(const o of inverse?[...ops].reverse():ops){const path=o.path;let parent=v;for(const k of path.slice(0,-1))parent=parent[k];const key=path.at(-1),before=inverse?o.after:o.before,after=inverse?o.before:o.after;
 if(o.op==="replace"){if(!eq(parent[key],before))throw Error("replace preimage "+path);parent[key]=clone(after);}
 else if(o.op==="splice"){const arr=path.length?parent[key]:v;if(!eq(arr.slice(o.index,o.index+before.length),before))throw Error("splice preimage "+path);arr.splice(o.index,before.length,...clone(after));}
 else if((o.op==="add"&&!inverse)||(o.op==="remove"&&inverse)){if(Object.hasOwn(parent,key))throw Error("add preimage "+path);parent[key]=clone(after);}
 else if((o.op==="remove"&&!inverse)||(o.op==="add"&&inverse)){if(!eq(parent[key],before))throw Error("remove preimage "+path);delete parent[key];}
 else throw Error("operation "+o.op);
 }return v;}
 for(const p of D.pairs){const before=T["old:"+p.path],after=T["file:"+p.path];C("delta whole pins "+p.path,pin(before,p.before)&&pin(after,p.after));let f,b;
 if(p.encoding==="exact-text-window"){const w=p.frame;C("delta exact window "+p.path,before.slice(w.start,w.start+w.before.length)===w.before&&after.slice(w.start,w.start+w.after.length)===w.after);f=before.slice(0,w.start)+w.after+before.slice(w.start+w.before.length);b=after.slice(0,w.start)+w.before+after.slice(w.start+w.after.length);}
 else {try{f=JSON.stringify(applyOps(JSON.parse(before),p.operations,false),null,2)+"\n";b=JSON.stringify(applyOps(JSON.parse(after),p.operations,true),null,2)+"\n";}catch(e){C("delta operations "+p.path,false,String(e));continue;}}
 C("delta complete forward and inverse "+p.path,(p.encoding==="exact-text-window"?f===after&&b===before:eq(JSON.parse(f),JSON.parse(after))&&eq(JSON.parse(b),JSON.parse(before)))&&p.forward_exact===true&&p.inverse_exact===true);}
 C("exact fifteen complete delta pairs",D.pairs.length===15);
 const cp=JSON.parse(s.slice(s.indexOf("INPUT_PINS=")+11,s.indexOf("\n}",s.indexOf("INPUT_PINS="))+2));
 C("all74 exact executable input leaves",Object.keys(cp).length===74&&eq(cp,B.input_pins)&&Object.entries(cp).every(([n,p])=>leaf(n,p)));
 C("all77 actual role leaves",Object.keys(B.roles).length===77&&Object.values(B.roles).every(p=>p.path.startsWith(prefix)&&leaf(p.path,p)));
 function list(name){const i=s.indexOf(name+"=");return JSON.parse(s.slice(i+name.length+1,s.indexOf("\n]",i)+2));}
 const controls=list("CONTROL_FILES"),inputs=list("EXECUTABLE_INPUT_FILES");C("all92 documentary input copies",controls.length===92&&controls.includes("AUTHOR_CHECKS.json")&&controls.every(n=>at(n)?.type==="blob"));C("all83 executable input copies",inputs.length===83&&inputs.every(n=>at(n)?.type==="blob"));
 C("all111 physical grafts unchanged",G.grafts.length===111&&G.grafts.every(p=>leaf(p.path,p)&&old.get(p.path)?.sha===at(p.path)?.sha));
 C("all72 inherited top links retained",M.inherited_top_links.length===72&&M.inherited_top_links.every(p=>at(p.path)?.sha===p.sha&&old.get(p.path)?.sha===p.sha));
 const support=[...now.values()].filter(x=>x.type==="blob"&&!x.path.includes("/")&&/^(restore.*\.py|original_provider\.py|validate_received_originals\.py)$/.test(x.path));C("all17 restoration support programs unchanged",support.length===17&&support.every(x=>old.get(x.path)?.sha===x.sha));
 C("original member tree and archive identity unchanged",at("original-members")?.sha===old.get("original-members")?.sha&&at("original92-actual-evidence.tar.gz")?.sha===old.get("original92-actual-evidence.tar.gz")?.sha);
 C("selected126 provider body unchanged",U.provider_count===126&&U.providers.length===126&&leaf("PROVIDER_UNION126.json",H(T["old:providers"])));
 C("same3 modules7 endpoints9 stages126 retained",S.new_module_count===3&&S.new_endpoint_count===7&&S.new_native_stages===9&&S.old_module_count===126&&S.targets.length===3&&S.targets.flatMap(x=>x.endpoints).length===7);
 C("exact complete target descriptor",H(JSON.stringify(canon(S.targets))).sha256===R.target_descriptor_sha256&&R.target_descriptor_sha256===B.target_descriptor_sha256&&s.includes('TARGET_DESCRIPTOR_SHA="'+R.target_descriptor_sha256+'"'));
 C("unarmed exact five future fields",S.status==="PREPARED_CURRENT_CONTROLS_PENDING"&&S.source_commit===null&&S.root_control_review===null&&S.independent_control_review===null&&eq(B.frozen_fields,["status","source_commit","activation_base","root_control_review","independent_control_review"]));
 C("no append or retained proof replay",S.provider_append_required===false&&S.task42_selected_or_imported===false&&S.task33_selected_or_imported===false&&S.old_builds===0&&S.old_replays===0&&S.receiver_original_requests_in_this_gate===0);
 C("complete graph129 and248 unchanged",Q.project_order.length===129&&Object.keys(Q.project_edges).length===129&&Object.values(Q.project_edges).reduce((n,x)=>n+x.length,0)===248&&eq(Q,oldQ)&&Q.unselected_dependencies.length===0);
 const imports=new Map([...U.providers.map(x=>[x.module,x.imports]),...S.targets.map(x=>[x.module,x.imports])]),pos=new Map(Q.project_order.map((n,i)=>[n,i]));C("all current direct edges topological",Q.project_order.every(n=>imports.has(n)&&eq(Q.project_edges[n],imports.get(n).filter(x=>x.startsWith("P196.")))&&Q.project_edges[n].every(x=>pos.has(x)&&pos.get(x)<pos.get(n))));
 C("exact schema allowlist3",A.schema==="p196-next-three-source-review-schema-allowlist-v1"&&eq(Object.keys(A.per_module),S.targets.map(x=>x.module))&&Object.values(A.per_module).every(x=>x==="p196-independent-source-api-review-v1"));
 C("all seven complete type maps unchanged",T["file:FULL_TYPE_INVENTORY.json"]===T["old:FULL_TYPE_INVENTORY.json"]&&F.modules.length===3&&F.modules.reduce((n,f)=>n+f.endpoints.length,0)===7);
 for(let i=0;i<3;i++){const t=S.targets[i],f=F.modules[i],g=j("file:"+t.original_source_review.local_file),source=T["file:"+t.source_path.slice(prefix.length)],audit=T["file:"+t.audit_path.slice(prefix.length)];
 C("exact source audit genuine pins "+t.module,pin(source,{bytes:t.source_bytes,sha256:t.source_sha256,git_blob:t.source_git_blob})&&pin(audit,{bytes:t.audit_bytes,sha256:t.audit_sha256,git_blob:t.audit_git_blob})&&pin(T["file:"+t.original_source_review.local_file],t.original_source_review));
 C("genuine exact source and audit "+t.module,g.source_origin_commit===t.source_origin_commit&&g.audit_origin_commit===t.audit_origin_commit&&g.status==="SOURCE_API_PASS_NATIVE_PENDING"&&g.checks_failed===0&&g.full_type_count===t.endpoints.length&&t.source_or_audit_edited===false);
 for(const k of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","argument_order","explicit_argument_counts"])C("complete genuine "+k+" "+t.module,eq(g[k],f[k])&&(!["argument_order","explicit_argument_counts"].includes(k)||eq(t[k],f[k])));
 C("exact source imports "+t.module,eq([...source.matchAll(/^import (.+)$/gm)].map(x=>x[1]),t.imports)&&audit.startsWith("import "+t.module+"\n"));
 if(i>0)C("entire unchanged target "+t.module,eq(t,oldS.targets[i]));
 }
 C("repaired source and distinct current genuine exact",S.targets[0].source_origin_commit==="7182dcd1ab6e36be04c38455d69b1af4a08c69b0"&&S.targets[0].source_bytes===22200&&S.targets[0].original_source_review.git_blob==="1305d53e5a61ded30770d8b63755900cc4f2d3c7"&&S.targets[0].audit_git_blob===oldS.targets[0].audit_git_blob);
 C("only eight source bytes in local unfolding",T["file:"+S.targets[0].source_path.slice(prefix.length)]===T["old:"+oldS.targets[0].source_path.slice(prefix.length)].replace("  · simp only [hg]\n","  · simp only [hg,a,b,c,t]\n"));
 C("exact current cache542 origins134 opaque48",K.entries.length===542&&Object.keys(K.original_api_commits).length===134&&K.entries.filter(x=>x.content_kind!=="utf8").length===48);
 C("all542 current cache leaves bound",K.entries.every(x=>leaf(x.cache_path,{bytes:x.expected.bytes,git_blob:x.expected.git_blob_sha1})));
 const by=new Map(K.entries.map(x=>[x.original_commit+":"+x.original_path,x])),oldKeys=new Set(oldK.entries.map(x=>x.original_commit+":"+x.original_path)),extra=K.entries.filter(x=>!oldKeys.has(x.original_commit+":"+x.original_path));
 C("all540 inherited address records literally retained",oldK.entries.length===540&&oldK.entries.every(x=>eq(by.get(x.original_commit+":"+x.original_path),x)));
 C("all132 inherited origin records literally retained",Object.keys(oldK.original_api_commits).length===132&&Object.entries(oldK.original_api_commits).every(([k,v])=>eq(K.original_api_commits[k],v)));
 C("only two ordinary source and genuine additions",extra.length===2&&extra.every(x=>x.content_kind==="utf8"&&E.new_original_paths.some(r=>r.commit===x.original_commit&&r.path===x.original_path&&r.git_blob===x.expected.git_blob_sha1&&r.bytes===x.expected.bytes)));
 C("two independent current original path readbacks",E.new_original_paths.length===2&&E.new_original_paths.every(r=>r.metadata.sha===r.commit&&r.path_readback.chain[0].sha===r.metadata.tree.sha&&r.path_readback.leaf.sha===r.git_blob&&r.path_readback.leaf.size===r.bytes));
 C("no original native opaque or old replay action",Object.values(E.operations).every(x=>x===0));
 return {passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks};
}
module.exports={checkRetryRuntime};
