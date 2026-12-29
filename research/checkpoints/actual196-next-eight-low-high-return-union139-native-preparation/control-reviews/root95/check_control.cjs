"use strict";
function checkCore(input,H){
  const checks=[],norm=v=>Array.isArray(v)?v.map(norm):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,norm(v[k])])):v;
  const eq=(a,b)=>JSON.stringify(norm(a))===JSON.stringify(norm(b));
  const ck=(name,pass,details)=>checks.push({name,pass:!!pass,...(details===undefined?{}:{details})});
  const raw=id=>{if(!(id in input.files))throw Error("Missing "+id);return input.files[id];};
  const J=id=>JSON.parse(raw(id)),C=n=>J("current:"+n),B=n=>J("baseline:"+n);
  const pin=(s,p)=>{const h=H(s);return h.bytes===p.bytes&&h.sha256===p.sha256&&h.git_blob===(p.git_blob||p.git_blob_sha1);};
  const prefix="research/checkpoints/actual196-next-eight-low-high-return-union139-native-preparation",core="1aecc8604dacd9652fc0198f0711c8c95d0211cc";
  const tree=input.git.preparationTree,leaves=new Map(tree.tree.map(x=>[x.path,x]));
  const leaf=(path,p)=>{const l=leaves.get(path);return l&&l.type==="blob"&&l.mode==="100644"&&l.sha===(p.git_blob||p.git_blob_sha1)&&l.size===p.bytes;};
  const scope=C("scope.json"),contract=C("boundContract"),manifest=C("CORE_MANIFEST.json"),baseManifest=B("CORE_MANIFEST.json");
  for(const r of input.references)ck("whole reference "+r.id,pin(raw(r.id),r));
  ck("actual source identity",input.git.source.sha===core&&input.git.source.tree.sha==="5ac4b84eb6a602c39b8a13d35c04787488cb4ab0");
  ck("actual binding sole parent",input.git.sourceBinding.sha==="d40d12b5933148efa99aa06e4df7e617d3dbf85b"&&eq(input.git.sourceBinding.parents.map(p=>p.sha),[core]));
  ck("complete actual preparation tree",tree.sha==="d0567cf87ddac9dc702a0b6e625c7f4923959e25"&&tree.truncated===false&&tree.tree.length===2230);
  ck("unfrozen scope",scope.status==="PREPARED_CURRENT_CONTROLS_PENDING"&&["source_commit","activation_base","root_control_review","independent_control_review"].every(k=>scope[k]===null));
  ck("8 19 24 139 scope",scope.targets.length===8&&scope.targets.flatMap(t=>t.endpoints).length===19&&scope.new_module_count===8&&scope.new_endpoint_count===19&&scope.new_native_stages===24&&scope.old_module_count===139);
  ck("two distinct current controls",eq(contract.freeze_fields,["status","source_commit","activation_base","root_control_review","independent_control_review"])&&eq(contract.controls_required,["root","independent"])&&contract.distinct_reviewer_strings_required===true&&contract.current_approval===false&&contract.excluded_runtime_author_agent==="/root/native117_retry");
  ck("bound source identity",contract.reviewed_commit===core&&contract.source_identity_binding_pending===false&&contract.actual_preparation_tree===tree.sha);
  const canonical=JSON.stringify(norm(scope.targets)).replace(/[^\x00-\x7f]/g,c=>"\\u"+c.charCodeAt(0).toString(16).padStart(4,"0"));
  ck("complete target descriptor",H(canonical).sha256===contract.target_descriptor_sha256);
  ck("98 role bindings identical",Object.keys(contract.roles).length===98&&eq(contract.roles,manifest.roles)&&eq(contract.roles,C("actualBinding").roles));
  ck("all98 roles actual leaves",Object.values(contract.roles).every(r=>r.path.startsWith(prefix+"/")&&leaf(r.path.slice(prefix.length+1),r)));
  ck("all95 input pins actual leaves",Object.keys(manifest.input_pins).length===95&&eq(manifest.input_pins,C("actualBinding").input_pins)&&Object.entries(manifest.input_pins).every(([p,r])=>leaf(p,r)));
  ck("all149 operative file leaves",Object.keys(manifest.files).length===149&&Object.entries(manifest.files).every(([p,r])=>leaf(p,r)));
  ck("literal historical original bindings",eq(baseManifest.files["ORIGINAL_GIT_BINDINGS.json"],manifest.files["ORIGINAL_GIT_BINDINGS.json"]));
  const grafts=C("ORIGINAL_GIT_BINDINGS.json").grafts;
  ck("111 physical destinations",grafts.length===111&&new Set(grafts.map(r=>r.path)).size===111&&grafts.every(r=>leaf(r.path,r)));
  function positions(s,p){const a=[];for(let i=s.indexOf(p);i>=0;i=s.indexOf(p,i+p.length))a.push(i);return a;}
  function replaceAt(s,ps,a,b){let t=s;for(const pos of [...ps].sort((x,y)=>y-x)){if(t.slice(pos,pos+a.length)!==a)throw Error("Position mismatch");t=t.slice(0,pos)+b+t.slice(pos+a.length);}return t;}
  for(const p of C("PROGRAM_DELTA.json").programs){
    const before=raw("baseline:"+p.baseline_path),after=raw("current:"+p.path);
    ck("program whole pins "+p.path,pin(before,p.before)&&pin(after,p.after));
    let state=before,ok=true;
    for(const [i,f]of p.frames.entries()){
      const ps=positions(state,f.before),expected=f.positions_before.map((x,k)=>x+k*(f.after.length-f.before.length));
      const good=ps.length===f.count&&eq(ps,f.positions_before)&&eq(expected,f.positions_after);
      ck("ordered frame "+p.path+" "+i,good);ok=ok&&good;
      state=replaceAt(state,f.positions_before,f.before,f.after);
    }
    ck("complete forward "+p.path,ok&&state===after);
    let reverse=after;for(const f of [...p.frames].reverse())reverse=replaceAt(reverse,f.positions_after,f.after,f.before);
    ck("position-aware inverse "+p.path,reverse===before);
  }
  function mutate(obj,op,reverse=false){
    const path=op.path,kind=reverse?(op.op==="add"?"remove":op.op==="remove"?"add":"replace"):op.op;
    const before=reverse?op.after:op.before,after=reverse?op.before:op.after;
    let target=obj;for(const k of path.slice(0,-1))target=target[k];const key=path.at(-1);
    if(kind!=="add"&&!eq(target[key],before))throw Error("JSON before mismatch "+path.join("."));
    if(kind==="remove"){if(Array.isArray(target))target.splice(key,1);else delete target[key];}
    else if(kind==="add"){if(Array.isArray(target))target.splice(key,0,JSON.parse(JSON.stringify(after)));else {if(Object.prototype.hasOwnProperty.call(target,key))throw Error("Existing key");target[key]=JSON.parse(JSON.stringify(after));}}
    else if(kind==="replace")target[key]=JSON.parse(JSON.stringify(after));
    else throw Error("Unknown operation");
  }
  for(const p of C("METADATA_DELTA.json").pairs){
    const rb=raw("baseline:"+p.before_path),ra=raw("current:"+p.after_path),b=JSON.parse(rb),a=JSON.parse(ra),f=JSON.parse(rb),r=JSON.parse(ra);
    ck("metadata whole pins "+p.after_path,pin(rb,p.before)&&pin(ra,p.after));
    let good=true;try{for(const o of p.operations)mutate(f,o);for(const o of [...p.operations].reverse())mutate(r,o,true);}catch(e){good=false;ck("metadata exception "+p.after_path,false,String(e));}
    ck("complete reversible metadata "+p.after_path,good&&eq(f,a)&&eq(r,b));
  }
  const controller=raw("current:prepare_next_history_gate.py"),baseline=raw("baseline:prepare_next_history_gate.py"),functions=C("FUNCTION_BINDINGS.json");
  function block(body,name,indent){
    const m=new RegExp("^"+" ".repeat(indent)+"(?:def|class) "+name+"\\b","m").exec(body);if(!m)throw Error("Callable absent "+name);
    const re=indent?/^(?:    (?:def|class) |(?:def|class) )/gm:/^(?:def|class) /gm;
    re.lastIndex=m.index+1;const end=re.exec(body);let result=body.slice(m.index,end?end.index:body.length);
    if(indent&&end&&!end[0].startsWith("    ")&&result.endsWith("\n\n"))result=result.slice(0,-1);
    return result;
  }
  for(const [kind,rows,b,a,indent]of [
    ["controller",functions.controller.top_level,baseline,controller,0],
    ["method",functions.controller.methods,baseline,controller,4],
    ["Task33",functions.new_task33_restorer,raw("baseline:restore_received_return_frontier_five.py"),raw("current:restore_received_task33.py"),0]
  ])for(const r of rows){const old=block(b,r.name,indent),now=block(a,r.name,indent);ck("complete callable "+kind+" "+r.name,pin(old,r.before)&&pin(now,r.after)&&r.literal===(old===now));}
  ck("literal callable counts",functions.controller.top_level.filter(r=>r.literal).length===23&&functions.controller.methods.filter(r=>r.literal).length===5&&functions.new_task33_restorer.filter(r=>r.literal).length===9);
  ck("literal strict stage",block(controller,"stage",4)===block(baseline,"stage",4)&&pin(block(controller,"stage",4),functions.literal_stage_pin));
  ck("strict limits options axioms",controller.includes("CAP=8*1024**3")&&controller.includes("BUDGET=1200")&&controller.includes('FLAGS=["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"]')&&controller.includes('ALLOWED={"propext","Classical.choice","Quot.sound"}'));
  function constant(name){const start=controller.indexOf(name+"=")+name.length+1,end=controller.indexOf("\n]",start)+2;return JSON.parse(controller.slice(start,end));}
  const controls=constant("CONTROL_FILES"),executable=constant("EXECUTABLE_INPUT_FILES");
  ck("134 and125 complete copy paths",controls.length===134&&new Set(controls).size===134&&executable.length===125&&new Set(executable).size===125&&controls.every(p=>leaves.has(p))&&executable.every(p=>leaves.has(p)));
  ck("historical restorers and validator literal",Object.entries(baseManifest.files).filter(([p])=>p.startsWith("restore_")||p==="validate_received_originals.py").every(([p,v])=>eq(manifest.files[p],v)));
  return checks;
}
function checkSources(input,H){
 const checks=[],N=v=>Array.isArray(v)?v.map(N):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,N(v[k])])):v;
 const eq=(a,b)=>JSON.stringify(N(a))===JSON.stringify(N(b)),ck=(name,p)=>checks.push({name,pass:!!p}),raw=id=>input.files[id],J=id=>JSON.parse(raw(id)),C=n=>J("current:"+n),B=n=>J("baseline:"+n);
 const origin=r=>raw("origin:"+r.commit+":"+r.path),pin=(s,p)=>{const h=H(s);return h.bytes===p.bytes&&h.sha256===p.sha256&&h.git_blob===(p.git_blob||p.git_blob_sha1);};
 const scope=C("scope.json"),oldUnion=B("PROVIDER_UNION138.json"),union=C("PROVIDER_UNION139.json"),project=C("PROJECT_CLOSURE.json"),inventory=C("FULL_TYPE_INVENTORY.json"),schemas=C("SOURCE_REVIEW_SCHEMA_ALLOWLIST.json"),selected=C("SELECTED_SOURCE_CLOSURE.json");
 ck("literal138 plus Task33",union.providers.length===139&&eq(union.providers.slice(0,138),oldUnion.providers)&&eq(union.order,union.providers.map(r=>r.module))&&union.providers[138].module==="P196.Actual196NongrowthAdjacency.OneSixFourteenEightReturnObstruction");
 ck("ready139 exact278",union.provider_count===139&&union.ready_provider_count===139&&union.source_object_files===278&&union.ready_source_object_files===278&&union.accepted_module_rebuilds===0&&union.accepted_module_replays===0&&union.original_archive_requests===0);
 ck("separate NEXT2 unchanged",scope.separate_next2_acceptance.selected===false&&scope.separate_next2_acceptance.dependency===false&&scope.separate_next2_acceptance.restoration_required===false&&scope.separate_next2_acceptance.module_count===2&&scope.separate_next2_acceptance.endpoint_count===3&&scope.separate_next2_acceptance.run_id===52415921890);
 const projection=r=>Object.fromEntries(["module","imports","source","object","restoration","accepted_key","acceptance_kind"].map(k=>[k,r[k]]));
 ck("139 seven-field projections",eq(project.old_modules,union.providers.map(projection)));
 ck("new module endpoint order",eq(project.new_modules,scope.targets.map(t=>({module:t.module,imports:t.imports,endpoints:t.endpoints})))&&project.project_order.length===147&&new Set(project.project_order).size===147);
 const graph=project.project_edges,known=new Set(project.project_order),edges=Object.values(graph).reduce((s,a)=>s+a.length,0),index=new Map(project.project_order.map((x,i)=>[x,i]));
 ck("147-node287-edge closure",Object.keys(graph).length===147&&edges===287&&eq(Object.keys(graph).sort(),[...known].sort())&&Object.values(graph).flat().every(x=>known.has(x)));
 ck("dependency order acyclic",Object.entries(graph).every(([m,ds])=>ds.every(d=>index.get(d)<index.get(m))));
 ck("accepted providers never targets",union.order.every(m=>!scope.targets.some(t=>t.module===m)));
 ck("current endpoint inventories",inventory.modules.length===8&&inventory.new_endpoint_count===19&&selected.module_count===8&&selected.endpoint_count===19&&selected.stage_count===24&&selected.project_edges===287);
 let count=0;
 for(const [i,t]of scope.targets.entries()){
  const s=origin({commit:t.source_origin_commit,path:t.source_origin_path}),a=origin({commit:t.audit_origin_commit,path:t.audit_origin_path}),g=JSON.parse(origin(t.original_source_review));
  ck("complete source audit "+t.module,pin(s,{bytes:t.source_bytes,sha256:t.source_sha256,git_blob:t.source_git_blob})&&pin(a,{bytes:t.audit_bytes,sha256:t.audit_sha256,git_blob:t.audit_git_blob}));
  ck("genuine source identity "+t.module,g.schema==="p196-independent-source-api-review-v1"&&g.schema===schemas.per_module[t.module]&&g.status==="SOURCE_API_PASS_NATIVE_PENDING"&&g.checks_failed===0&&g.native_acceptance===false&&g.module===t.module&&eq(g.endpoints,t.endpoints)&&g.reviewed_commit===t.review_snapshot_commit&&eq(g.blockers,[]));
  const origins=["source","audit"].every(role=>{const q=g[role],vs=[g[role+"_origin_commit"],g[role+"_snapshot"],g[role+"_origin"],q.commit].filter(v=>v!==undefined),bs=[q.git_blob,q.git_blob_sha1].filter(v=>v!==undefined);return vs.length>0&&vs.every(v=>v===t[role+"_origin_commit"])&&q.path===t[role+"_origin_path"]&&q.bytes===t[role+"_bytes"]&&q.sha256===t[role+"_sha256"]&&bs.length>0&&bs.every(v=>v===t[role+"_git_blob"]);});
  ck("exact genuine aliases "+t.module,origins);
  const ds=[...s.matchAll(/^theorem ([A-Za-z0-9_]+)\b/gm)],es=[...a.matchAll(/^example\b/gm)];
  const pub=Object.fromEntries(ds.map(m=>[t.module+"."+m[1],s.slice(m.index+m[0].length,s.indexOf(":=",m.index+m[0].length))]));
  const exp=Object.fromEntries(es.map((m,j)=>[t.endpoints[j],a.slice(m.index+m[0].length,a.indexOf(":=",m.index+m[0].length))]));
  const pt=Object.fromEntries(Object.entries(pub).map(([k,v])=>[k,v.trim()])),et=Object.fromEntries(Object.entries(exp).map(([k,v])=>[k,v.trim()]));
  ck("full current imported types "+t.module,ds.length===t.endpoints.length&&es.length===t.endpoints.length&&eq(Object.keys(pub),t.endpoints)&&eq(pt,et)&&eq(pt,g.full_public_types)&&eq(et,g.full_expanded_types)&&eq(pub,inventory.modules[i].raw_public_types)&&eq(exp,inventory.modules[i].raw_expanded_types));
  ck("caller vectors and exact imports "+t.module,eq(inventory.modules[i].argument_order,t.argument_order)&&eq(inventory.modules[i].explicit_argument_counts,t.explicit_argument_counts)&&eq([...s.matchAll(/^import\s+([A-Za-z0-9_.]+)\s*$/gm)].map(m=>m[1]),t.imports));
  const prints=[...s.matchAll(/^#print axioms\s+(\S+)/gm)].map(m=>m[1]),resolved=prints.map(n=>n.startsWith("P196.")?n:t.source_axiom_namespace+"."+n);
  ck("resolved source axiom prints "+t.module,eq(prints,t.source_axiom_commands)&&eq(resolved,t.endpoints)&&eq(resolved,t.source_axiom_resolved_endpoints));
  count+=ds.length;
 }
 ck("nineteen full public imported types",count===19);return checks;
}
function checkCustody(input,H){
 const checks=[],N=v=>Array.isArray(v)?v.map(N):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,N(v[k])])):v;
 const eq=(a,b)=>JSON.stringify(N(a))===JSON.stringify(N(b)),ck=(name,p)=>checks.push({name,pass:!!p}),raw=id=>input.files[id],J=id=>JSON.parse(raw(id)),C=n=>J("current:"+n),B=n=>J("baseline:"+n);
 const origin=r=>raw("origin:"+r.commit+":"+r.path),pin=(s,p)=>{const h=H(s);return h.bytes===p.bytes&&h.sha256===p.sha256&&h.git_blob===(p.git_blob||p.git_blob_sha1);};
 const cache=C("GIT_ORIGIN_CACHE_MANIFEST.json"),base=B("GIT_ORIGIN_CACHE_MANIFEST.json"),key=r=>r.original_commit+":"+r.original_path,old=new Map(base.entries.map(r=>[key(r),r])),current=new Map(cache.entries.map(r=>[key(r),r]));
 const prefix="research/checkpoints/actual196-next-eight-low-high-return-union139-native-preparation",leaves=new Map(input.git.preparationTree.tree.map(x=>[x.path,x]));
 ck("cache71918761",cache.entries.length===719&&Object.keys(cache.original_api_commits).length===187&&cache.entries.filter(r=>r.content_kind==="opaque_binary").length===61&&current.size===719);
 ck("683 complete inherited address proofs literal",base.entries.length===683&&base.entries.every(r=>eq({...r,cache_path:r.cache_path.replace(base.cache_prefix,cache.cache_prefix)},current.get(key(r)))));
 ck("719 cache leaves actual metadata",cache.entries.every(r=>{const p=r.cache_path,l=leaves.get(p.slice(prefix.length+1));return p===cache.cache_prefix+"/"+r.original_commit+"/"+r.original_path&&l&&l.type==="blob"&&l.mode==="100644"&&l.sha===r.expected.git_blob_sha1&&l.size===r.expected.bytes;}));
 const fresh=cache.entries.filter(r=>!old.has(key(r))),paths=new Map(input.git.newOriginalPaths.map(r=>[r.id,r]));
 ck("exact36 new addresses",fresh.length===36&&fresh.filter(r=>r.content_kind==="utf8").length===35&&fresh.filter(r=>r.content_kind==="opaque_binary").length===1);
 ck("new original actual commit and leaf authorities",fresh.every(r=>{const m=input.git.newOriginalCommits[r.original_commit],p=paths.get(key(r));return m&&m.sha===r.original_commit&&m.tree.sha===r.original_root_tree&&p&&p.leaf.sha===r.expected.git_blob_sha1&&p.leaf.size===r.expected.bytes&&p.leaf.mode==="100644"&&p.leaf.type==="blob";}));
 ck("new original commit metadata immutable fields",Object.entries(input.git.newOriginalCommits).every(([sha,m])=>{const expected=cache.original_api_commits[sha];return expected&&m.sha===expected.sha&&eq(m.tree,expected.tree)&&eq(m.parents,expected.parents)&&m.message===expected.message;}));
 ck("all35 new ordinary bodies",fresh.filter(r=>r.content_kind==="utf8").every(r=>pin(raw("origin:"+key(r)),r.expected)));
 ck("one new opaque object unread",fresh.filter(r=>r.content_kind==="opaque_binary").every(r=>!("origin:"+key(r) in input.files)));
 const plan=C("EXTRA_RECEIVED_TASK33_PLAN.json"),subset=C("TASK33_CONTEXT_SUBSET.json"),group=plan.groups[0],caseData=C("task33Case"),descriptor=JSON.parse(origin(group.descriptor_origin)),members=group.carrier.members;
 ck("Task33 138-to139 boundary",plan.module_order.length===1&&plan.provider_count_before===138&&plan.provider_count_after===139&&plan.source_object_files_before===276&&plan.source_object_files_added===2&&plan.source_object_files_after===278&&group.selected_member_count===10&&Object.keys(members).length===10);
 ck("Task33 complete plan pins",eq(plan.base_union_pin,H(raw("baseline:PROVIDER_UNION138.json")))&&eq(plan.complete_union_pin,H(raw("current:PROVIDER_UNION139.json")))&&pin(raw("current:task33Case"),group.case_pin));
 const ctx=JSON.parse(origin(members.dependency_context)),by138=new Map(B("PROVIDER_UNION138.json").providers.map(r=>[r.module,r])),pair=r=>({bytes:r.bytes,sha256:r.sha256});
 ck("Task33 original124 context",ctx.old_module_count===124&&ctx.source_object_files===248&&Object.keys(ctx.dependencies).length===124&&subset.rows.length===124&&subset.matched_pairs===124&&subset.selected_base_provider_count===138);
 ck("all124 original pairs match138",subset.rows.every(r=>{const o=ctx.dependencies[r.module],u=by138.get(r.module);return o&&u&&eq(r.historical,r.selected138)&&["source","object"].every(role=>eq(pair(o[role]),pair(u[role]))&&eq(r.historical[role],pair(o[role])));}));
 ck("124 original object map",Object.keys(caseData.expected_old_objects).length===124&&Object.entries(ctx.dependencies).every(([m,r])=>eq(pair(r.object),caseData.expected_old_objects[m])));
 ck("Task33 descriptor actual original custody",descriptor.selected_member_count===10&&descriptor.historical_context_provider_count===124&&eq(descriptor.module_order,plan.module_order)&&eq(descriptor.carrier,group.carrier)&&eq(descriptor.original,group.original));
 const mod=plan.module_order[0],accepted=JSON.parse(origin(members[mod+"/accepted_record"])),object=members[mod+"/object"],row=C("PROVIDER_UNION139.json").providers.at(-1);
 ck("Task33 accepted object and endpoints",accepted.status==="STANDALONE_ACCEPTED_MODULE"&&accepted.module===mod&&accepted.endpoints.length===4&&accepted.explicit_imported_types===4&&eq(accepted.object,pair(object))&&accepted.source_sha256===members[mod+"/source"].sha256&&accepted.dependency_context_sha256===members.dependency_context.sha256);
 ck("Task33 object pair and import-only row",eq(pair(row.object),pair(object))&&row.accepted_proof_replay_allowed===false&&row.restoration==="received_task33"&&row.accepted_key===null);
 ck("Task33 accepted allowed axioms",Object.keys(accepted.observed_axioms).length===4&&Object.values(accepted.observed_axioms).flat().every(a=>["propext","Classical.choice","Quot.sound"].includes(a)));
 for(const kind of ["compile","replay","audit"]){const rr=members[mod+"/"+kind+"_receipt"],receipt=JSON.parse(origin(rr)),entry=accepted.stage_receipts.find(x=>x.name==="01-"+kind);ck("Task33 original "+kind+" receipt",receipt.status==="PASS"&&receipt.kind===kind&&receipt.module===mod&&receipt.returncode===0&&receipt.timed_out===false&&receipt.interrupted===false&&receipt.warning_seen===false&&receipt.failure===null&&receipt.dependency_context_sha256===members.dependency_context.sha256&&entry?.sha256===rr.sha256&&entry.status==="PASS");}
 const restorer=raw("current:restore_received_task33.py"),binding=C("actualBinding");
 ck("Task33 restorer exact context no overwrite",restorer.includes("pair_pin(original[role]) == base[dep][role]")&&restorer.includes("Historical dependency absent from selected138")&&restorer.includes("def write_new(")&&restorer.includes('"xb"'));
 ck("preparation operations zero",["original_endpoint_requests","accepted_proof_replays","native_processes","canonical_keys_created","trace_files_created","ref_mutations"].every(k=>plan[k]===0)&&binding.native_calls===0&&binding.original_requests===0&&binding.opaque_body_reads===0);
 return checks;
}
module.exports=function(input){const {H}=require("./hash_runtime.cjs");const checks=[...checkCore(input,H),...checkSources(input,H),...checkCustody(input,H)];return {schema:"p196-root95-fixed8-current-runtime-checks-v1",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,reference_count:input.references.length,reference_bytes:input.references.reduce((s,r)=>s+r.bytes,0),original_requests:0,opaque_body_reads:0,native_calls:0,old_proof_replays:0,old_source_review_suites_replayed:0};};
