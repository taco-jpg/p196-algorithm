"use strict";
module.exports=function review(input,H){
 const checks=[], fail=[];const ck=(id,ok,detail)=>{checks.push({id,pass:!!ok});if(!ok)fail.push({id,detail:detail===undefined?null:detail});};
 const canon=x=>JSON.stringify(x,(_,v)=>v&&typeof v==="object"&&!Array.isArray(v)?Object.fromEntries(Object.keys(v).sort().map(k=>[k,v[k]])):v);
 const eq=(a,b)=>canon(a)===canon(b),cl=x=>JSON.parse(JSON.stringify(x)),txt=id=>{if(!input.refs[id])throw Error("Missing reference "+id);return input.refs[id].text;},J=id=>JSON.parse(txt(id));
 const pin=(id,p)=>{const h=H(txt(id));return ["bytes","sha256","git_blob"].every(k=>p[k]===undefined||p[k]===h[k]);};
 const checkPin=(id,p,tag)=>ck(tag||("pin:"+id),pin(id,p));
 for(const [id,r]of Object.entries(input.refs))checkPin(id,r.pin);
 const cfg=input.config,manifest=J("runtime/CORE_MANIFEST.json"),ct=J("runtime/CONTROL_REVIEW_CONTRACT.json"),bound=J("runtime/binding/ACTUAL_SOURCE_BINDING.json"),act=J("runtime/binding/ACTUAL_GIT_LEAVES.json"),prior=J("baseline/control"),pd=J("runtime/PROGRAM_DELTA.json"),md=J("runtime/METADATA_DELTA.json"),functions=J("runtime/FUNCTION_BINDINGS.json"),s=txt("runtime/prepare_next_history_gate.py"),b=txt("baseline/prepare_next_history_gate.py");
 ck("source:actual-fixed-core",cfg.core==="fb3da5520d9d97bf9b6c118e121e19a103a9b8e8"&&bound.source_commit===cfg.core&&ct.reviewed_commit===cfg.core);
 ck("source:actual-fixed-binding",cfg.binding==="0c14a6225fc20341a32af64c152111c1b0acbbbb"&&bound.source_tree===cfg.core_tree&&ct.actual_source_tree===cfg.core_tree);
 ck("source:author-is-distinct",ct.excluded_runtime_author_agent==="/root/verification_access"&&cfg.reviewer==="Native117 /root/native117_retry");
 ck("source:current-contract-schema",ct.required_report_schema==="p196-next-two-return-frontier-control-review-v1"&&ct.required_status==="CONTROL_SOURCE_PASS_NATIVE_PENDING");
 ck("source:fixed-scope",ct.new_module_count===2&&ct.new_endpoint_count===3&&ct.old_module_count===138&&ct.new_native_stages===6&&ct.legacy_graft_count===111&&ct.legacy_module_count===6);
 ck("prior:explicit-historical-only",prior.reviewed_commit===pd.baseline_core&&prior.status==="CONTROL_SOURCE_PASS_NATIVE_PENDING"&&J("runtime/INHERITANCE.json").old_controls_current_approval===false);
 const pairCounts=[49,38,6,2,2];
 for(let pi=0;pi<pd.complete_text_pairs.length;pi++){
  const p=pd.complete_text_pairs[pi],before=txt("baseline/"+p.baseline_path),after=txt("runtime/"+p.path);checkPin("baseline/"+p.baseline_path,p.before_pin,"program:"+p.path+":before-pin");checkPin("runtime/"+p.path,p.after_pin,"program:"+p.path+":after-pin");
  ck("program:"+p.path+":frame-count",p.frames.length===pairCounts[pi]);let out=before;const undo=[];
  p.frames.forEach((f,i)=>{const positions=[];let at=0,j;while((j=out.indexOf(f.before,at))>=0){positions.push(j);at=j+f.before.length;}ck("program:"+p.path+":"+i+":occurrences",f.before.length>0&&positions.length===(f.count??1));undo.push({before:f.before,after:f.after,positions:positions.map((x,n)=>x+n*(f.after.length-f.before.length))});out=out.split(f.before).join(f.after);});
  ck("program:"+p.path+":whole-forward",out===after);
  for(const u of undo.reverse()){for(const at of u.positions.slice().reverse()){ck("program:"+p.path+":inverse-window:"+checks.length,out.slice(at,at+u.after.length)===u.after);out=out.slice(0,at)+u.before+out.slice(at+u.after.length);}}
  ck("program:"+p.path+":whole-inverse",out===before);
 }
 ck("program:exact-five-pairs",pd.complete_text_pairs.length===5);
 function topBlocks(t){const matches=[...t.matchAll(/^(?:def |class )[^\n]+/gm)];return matches.map((m,i)=>({name:m[0],body:t.slice(m.index,matches[i+1]?.index??t.length)}));}
 const oldBlocks=topBlocks(b),newBlocks=topBlocks(s);ck("program:twenty-eight-blocks",oldBlocks.length===28&&newBlocks.length===28&&functions.controller_blocks.length===28);
 let literal=0;
 for(const f of functions.controller_blocks){const old=oldBlocks.find(x=>x.name.startsWith(f.name)),now=newBlocks.find(x=>x.name.startsWith(f.name));ck("block:"+f.name+":full-pins",!!old&&!!now&&eq(H(old.body),f.before)&&eq(H(now.body),f.after));ck("block:"+f.name+":literal-claim",!!old&&!!now&&(old.body===now.body)===f.literal);if(f.literal)literal++;}
 ck("program:twenty-three-literal-top-blocks",literal===23);
 function methods(t){const cb=topBlocks(t).find(x=>x.name==="class NativeGate:").body;const ms=[...cb.matchAll(/^    def [^\n]+/gm)];return ms.map((m,i)=>({name:m[0],body:i+1<ms.length?cb.slice(m.index,ms[i+1].index):cb.slice(m.index).trimEnd()+"\n"}));}
 const om=methods(b),nm=methods(s);let ml=0;for(const f of functions.native_methods){const old=om.find(x=>x.name.startsWith(f.name)),now=nm.find(x=>x.name.startsWith(f.name));ck("method:"+f.name+":full-pins",!!old&&!!now&&eq(H(old.body),f.before)&&eq(H(now.body),f.after));ck("method:"+f.name+":literal-claim",!!old&&!!now&&(old.body===now.body)===f.literal);if(f.literal)ml++;}
 ck("program:five-literal-native-methods",om.length===7&&nm.length===7&&ml===5);const stage=nm.find(x=>x.name.startsWith("    def stage("));
 ck("program:strict-stage-5290",stage&&eq(H(stage.body),functions.strict_stage)&&H(stage.body).bytes===5290&&H(stage.body).git_blob==="c42ff67d89c91817eccde743721f1a97c8fcdb7d");
 ck("program:literal-validator-14690",H(txt("runtime/validate_received_originals.py")).git_blob==="a8167954ca8451bdab4cc1f75341918e0f822349"&&H(txt("runtime/validate_received_originals.py")).bytes===14690);
 function applyFrames(value,frames,tag,inverse=false){const out=cl(value);for(const [ii,f]of (inverse?frames.slice().reverse():frames).entries()){let p=out;for(const k of f.path.slice(0,-1))p=p[k];const k=f.path[f.path.length-1],id=tag+":"+ii;
  if(f.op==="append"){const a=p[k];ck(id+":append-boundary",Array.isArray(a)&&a.length===(inverse?f.after_length:f.before_length));if(inverse){ck(id+":append-tail",eq(a.slice(f.before_length),f.items));a.splice(f.before_length);}else a.push(...cl(f.items));}
  else if(f.op==="replace"){ck(id+":replace-precondition",eq(p[k],inverse?f.after:f.before));p[k]=cl(inverse?f.before:f.after);}
  else if((f.op==="add"&&!inverse)||(f.op==="delete"&&inverse)){ck(id+":absent-key",!Object.prototype.hasOwnProperty.call(p,k));p[k]=cl(inverse?f.before:f.after);}
  else if((f.op==="delete"&&!inverse)||(f.op==="add"&&inverse)){ck(id+":delete-precondition",eq(p[k],inverse?f.after:f.before));delete p[k];}
  else throw Error("Unsupported metadata operation "+f.op);
 }return out;}
 let mf=0;for(const p of md.pairs){const bi="baseline/"+p.baseline_path,ai=p.name==="CONTROL_REVIEW_CONTRACT.json"?"core/CONTROL_REVIEW_CONTRACT.json":"runtime/"+p.name;checkPin(bi,p.before_pin,"metadata:"+p.name+":before-pin");checkPin(ai,p.after_pin,"metadata:"+p.name+":after-pin");ck("metadata:"+p.name+":forward",eq(applyFrames(J(bi),p.frames,"meta-forward:"+p.name),J(ai)));ck("metadata:"+p.name+":inverse",eq(applyFrames(J(ai),p.frames,"meta-inverse:"+p.name,true),J(bi)));mf+=p.frames.length;}
 ck("metadata:nine-pairs-374-frames",md.pairs.length===9&&mf===374);
 function constant(t,n){const m=new RegExp("^"+n+"\\s*=\\s*","m").exec(t);if(!m)throw Error("Missing constant "+n);const st=m.index+m[0].length;let quoted=false,escaped=false,depth=0;for(let i=st;i<t.length;i++){const c=t[i];if(quoted){if(escaped)escaped=false;else if(c==="\\")escaped=true;else if(c==='"')quoted=false;continue;}if(c==='"'){quoted=true;continue;}if("[{(".includes(c))depth++;if("]})".includes(c))depth--;if(depth===0)return JSON.parse(t.slice(st,i+1));}throw Error("Unterminated constant "+n);}
 const pins=constant(s,"INPUT_PINS"),controlPaths=constant(s,"CONTROL_FILES"),executePaths=constant(s,"EXECUTABLE_INPUT_FILES"),modules=constant(s,"EXPECTED_MODULES"),endpoints=constant(s,"EXPECTED_ENDPOINTS"),scope=J("runtime/scope.json"),u=J("runtime/PROVIDER_UNION138.json"),oldU=J("baseline/PROVIDER_UNION133.json"),project=J("runtime/PROJECT_CLOSURE.json");
 ck("bindings:count93-and90",Object.keys(ct.roles).length===93&&Object.keys(pins).length===90&&Object.keys(bound.source_roles).length===93&&Object.keys(bound.source_input_pins).length===90);
 ck("bindings:all-input-maps-equal",eq(pins,manifest.input_pins)&&eq(pins,bound.source_input_pins));ck("bindings:all-role-maps-equal",eq(ct.roles,manifest.roles)&&eq(ct.roles,bound.source_roles));
 const tree=input.actual_tree,leaves=new Map(tree.tree.map(x=>[x.path,x]));ck("git:complete-current-preparation-tree",tree.sha===ct.actual_preparation_tree&&tree.truncated===false&&tree.tree.length===2051);
 const local=p=>p.startsWith(cfg.runtime_prefix+"/")?p.slice(cfg.runtime_prefix.length+1):p;
 function leaf(p,pin,tag){const f=leaves.get(local(p));ck(tag,!!f&&f.type==="blob"&&f.mode==="100644"&&f.size===pin.bytes&&f.sha===(pin.git_blob||pin.git_blob_sha1));}
 for(const [role,p]of Object.entries(ct.roles))leaf(p.path,p,"role:"+role+":actual-leaf");
 for(const [p,v]of Object.entries(pins))leaf(p,v,"input:"+p+":actual-leaf");
 for(const [p,v]of Object.entries(manifest.files))leaf(p,v,"core:"+p+":actual-leaf");
 for(const p of controlPaths)ck("control-path:"+p,leaves.get(p)?.type==="blob");for(const p of executePaths)ck("execute-path:"+p,leaves.get(p)?.type==="blob");
 ck("bindings:complete-control-and-executable-paths",controlPaths.length===111&&executePaths.length===102);
 const supportedChanges=new Set(["controller","workflow","project_closure","origin_cache_adapter","origin_cache_binding","origin_cache_manifest","complete_provider_union","source_review_schema_allowlist","source_review_contract","full_type_inventory"]);
 let inherited=0;for(const [role,p]of Object.entries(ct.roles)){if(prior[role]&&!supportedChanges.has(role)){const a={...p,path:local(p.path)},z={...prior[role],path:prior[role].path.replace(pd.baseline_prefix+"/","")};ck("inherited-role:"+role,eq(a,z));inherited++;}}
 ck("bindings:original-provider-literal",eq(H(txt("runtime/original_provider.py")),{bytes:prior.original_provider.bytes,sha256:prior.original_provider.sha256,git_blob:prior.original_provider.git_blob}));
 const grafts=J("runtime/ORIGINAL_GIT_BINDINGS.json").grafts;ck("physical:exact111",grafts.length===111);for(const g of grafts)leaf(g.path,g,"physical:"+g.path);
 ck("scope:fixed-current-counts",scope.new_module_count===2&&scope.new_endpoint_count===3&&scope.old_module_count===138&&scope.new_native_stages===6&&scope.prospective_selected_provider_count===140);
 ck("scope:unarmed-five-freeze-fields",scope.status==="PREPARED_CURRENT_CONTROLS_PENDING"&&["source_commit","activation_base","root_control_review","independent_control_review"].every(k=>scope[k]===null));
 ck("scope:targets-match-controller",eq(modules,scope.targets.map(t=>t.module))&&eq(endpoints,scope.targets.flatMap(t=>t.endpoints))&&modules.length===2&&endpoints.length===3);
 ck("union:138-ready-pairs",u.provider_count===138&&u.ready_provider_count===138&&u.source_object_files===276&&u.ready_source_object_files===276&&u.providers.length===138&&u.order.length===138);
 ck("union:literal-prior133",eq(u.providers.slice(0,133),oldU.providers)&&eq(u.order.slice(0,133),oldU.order));
 ck("union:all-order-rows",eq(u.providers.map(x=>x.module),u.order)&&new Set(u.order).size===138);
 ck("union:no-accepted-target-rebuild",modules.every(m=>!u.order.includes(m))&&u.accepted_module_rebuilds===0&&u.accepted_module_replays===0&&scope.old_builds===0&&scope.old_replays===0);
 const projection=u.providers.map(p=>Object.fromEntries(["module","imports","source","object","restoration","accepted_key","acceptance_kind"].map(k=>[k,p[k]])));
 for(let i=0;i<138;i++)ck("project:provider-row:"+i,eq(project.old_modules[i],projection[i]));
 const all=[...project.old_modules,...project.new_modules],order=all.map(x=>x.module),pos=new Map(project.project_order.map((m,i)=>[m,i]));
 ck("project:140-distinct-nodes",all.length===140&&new Set(order).size===140&&eq(project.project_order,order)&&eq(project.new_modules.map(x=>x.module),modules));
 let edges=0;for(const r of all){const ps=r.imports.filter(x=>x.startsWith("P196."));edges+=ps.length;ck("project:adjacency:"+r.module,eq(project.project_edges[r.module],ps)&&ps.every(d=>pos.has(d)&&pos.get(d)<pos.get(r.module)));}
 ck("project:274-P196-only-edges",edges===274&&Object.keys(project.project_edges).length===140);
 const cache=J("runtime/GIT_ORIGIN_CACHE_MANIFEST.json"),oldCache=J("baseline/GIT_ORIGIN_CACHE_MANIFEST.json"),cb=J("runtime/ORIGIN_CACHE_BINDING.json"),key=x=>x.original_commit+":"+x.original_path,cm=new Map(cache.entries.map(e=>[key(e),e]));
 ck("cache:683-168-60",cache.entries.length===683&&Object.keys(cache.original_api_commits).length===168&&cache.entries.filter(e=>e.content_kind!=="utf8").length===60&&cb.address_count===683&&cb.original_api_commit_count===168&&cb.opaque_member_count===60);
 ck("cache:current-prefix-coupling",cb.cache_prefix===cfg.runtime_prefix+"/origin-cache"&&cb.snapshot_commit===cfg.data&&cb.snapshot_cache_tree==="fffdf268d7186208440c5d397cb8fe138a900767"&&s.includes('SOURCE_PACKET="'+cfg.runtime_prefix+'"')&&s.includes('assert str(HERE.relative_to(ROOT))==SOURCE_PACKET')&&txt("runtime/git_origin_cache.py").includes(cb.cache_prefix));
 ck("cache:physical-subtree",leaves.get("origin-cache")?.sha===cb.snapshot_cache_tree);
 for(const e of oldCache.entries){const expected={...e,cache_path:e.cache_path.replace(md.cache.cache_path_replacement.before,md.cache.cache_path_replacement.after)};ck("cache:inherited:"+key(e),eq(cm.get(key(e)),expected));}
 ck("cache:641-plus42",oldCache.entries.length===641&&md.cache.added_entries.length===42&&cm.size===683);
 for(const e of cache.entries)leaf(e.cache_path,e.expected,"cache-leaf:"+key(e));
 for(const e of md.cache.added_entries){ck("cache:new-row:"+key(e),eq(cm.get(key(e)),e));const commit=input.metadata["commit:"+e.original_commit];ck("cache:new-root:"+key(e),commit?.sha===e.original_commit&&commit.tree.sha===e.original_root_tree);let expected=e.original_root_tree;const parts=e.original_path.split("/");for(let i=0;i<e.original_path_chain.length;i++){const edge=e.original_path_chain[i],t=input.metadata["tree:"+edge.parent_tree_sha],node=t?.tree?.find(x=>x.path===edge.path);ck("cache:new-edge:"+key(e)+":"+i,edge.parent_tree_sha===expected&&edge.path===parts[i]&&t?.truncated===false&&!!node&&["path","mode","type","sha"].every(k=>node[k]===edge[k])&&(edge.size===undefined||edge.size===node.size));expected=edge.sha;}ck("cache:new-leaf:"+key(e),e.original_path_chain.length===parts.length&&expected===e.expected.git_blob_sha1&&e.original_leaf.size===e.expected.bytes);}
 for(const [commit,meta]of Object.entries(oldCache.original_api_commits))ck("cache:prior-origin:"+commit,eq(cache.original_api_commits[commit],meta));
 for(const f of md.cache.original_commit_frames)ck("cache:new-origin-record:"+f.path[0],eq(cache.original_api_commits[f.path[0]],input.metadata["commit:"+f.path[0]]));
 const oldHeader=cl(oldCache),nowHeader=cl(cache);delete oldHeader.entries;delete oldHeader.original_api_commits;delete nowHeader.entries;delete nowHeader.original_api_commits;
 ck("cache:complete-header-forward",eq(applyFrames(oldHeader,md.cache.header_frames,"cache-header-forward"),nowHeader));
 ck("cache:complete-header-inverse",eq(applyFrames(nowHeader,md.cache.header_frames,"cache-header-inverse",true),oldHeader));
 const result={schema:"p196-native117-next2-current-control-checks-v1",reviewed_commit:cfg.core,checks_passed:checks.filter(x=>x.pass).length,checks_failed:fail.length,failures:fail,checks,counters:{program_pairs:5,program_frames:97,metadata_pairs:9,metadata_frames:mf,controller_blocks:28,native_methods:7,strict_stage_bytes:5290,inherited_role_pins:inherited,control_paths:controlPaths.length,executable_paths:executePaths.length,roles:93,input_pins:90,physical_destinations:111,providers:138,project_nodes:140,project_edges:edges,cache_entries:683,new_cache_entries:42,new_origin_trees:31},candidate_execution:false,native_processes:0,original_requests:0,archive_requests:0,opaque_body_reads:0,parser_invocations:0};
 return result;
};
