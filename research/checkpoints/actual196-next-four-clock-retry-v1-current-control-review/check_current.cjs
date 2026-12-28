"use strict";
const clone=x=>JSON.parse(JSON.stringify(x));
const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const pin=(a,b)=>["bytes","sha256","git_blob"].every(k=>a[k]===b[k]);
const sorted=x=>Array.isArray(x)?x.map(sorted):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,sorted(x[k])])):x;
const J=x=>JSON.stringify(x,null,2)+"\n";
function extractObject(s,name){
 const at=s.indexOf(name+"=");if(at<0)throw Error("Missing literal "+name);
 const start=s.indexOf("{",at);let depth=0,str=false,esc=false;
 for(let i=start;i<s.length;i++){const c=s[i];if(str){if(esc)esc=false;else if(c==="\\")esc=true;else if(c==='"')str=false;}else if(c==='"')str=true;else if(c==="{")depth++;else if(c==="}"&&--depth===0)return JSON.parse(s.slice(start,i+1));}
 throw Error("Unclosed literal");
}
function pythonBlocks(s,indent=""){
 const re=new RegExp("^"+indent+"(?:def|class) ([A-Za-z_][A-Za-z_0-9]*)[(:]","gm");
 const ms=[...s.matchAll(re)];return ms.map((m,i)=>({name:m[1],body:s.slice(m.index,i+1<ms.length?ms[i+1].index:s.length)}));
}
function patchObject(root,op,inverse){
 const path=op.path;let parent=root;for(const k of path.slice(0,-1))parent=parent[k];const key=path[path.length-1];
 const add=(value,index)=>{if(Array.isArray(parent)){parent.splice(+key,0,clone(value));return;}
  const es=Object.entries(parent);if(Object.hasOwn(parent,key))throw Error("Add-existing");
  es.splice(index,0,[key,clone(value)]);for(const k of Object.keys(parent))delete parent[k];for(const [k,v] of es)parent[k]=v;};
 if(op.op==="replace"){const before=inverse?op.after:op.before,after=inverse?op.before:op.after;if(!same(parent[key],before))throw Error("Replace-before mismatch");parent[key]=clone(after);}
 else if(op.op==="add"){if(inverse){if(!same(parent[key],op.after))throw Error("Inverse-add mismatch");delete parent[key];}else add(op.after,op.index);}
 else if(op.op==="remove"){if(inverse)add(op.before,op.index);else {if(!same(parent[key],op.before))throw Error("Remove mismatch");delete parent[key];}}
 else if(op.op==="splice"){const arr=path.length?parent[key]:root,old=inverse?op.after:op.before,next=inverse?op.before:op.after;if(!same(arr.slice(op.index,op.index+old.length),old))throw Error("Splice mismatch");arr.splice(op.index,old.length,...clone(next));}
 else throw Error("Unknown JSON operation");
 return root;
}
function applyPair(text,pair,inverse){
 if(pair.encoding==="exact-text-window"){
  const a=inverse?pair.frame.after:pair.frame.before,b=inverse?pair.frame.before:pair.frame.after,i=pair.frame.start;
  if(text.slice(i,i+a.length)!==a)throw Error("Window mismatch "+pair.path);return text.slice(0,i)+b+text.slice(i+a.length);
 }
 let obj=JSON.parse(text);for(const op of inverse?[...pair.operations].reverse():pair.operations)obj=patchObject(obj,op,inverse);return J(obj);
}
function leanTypes(source,audit,module,endpoints){
 const full={},raw={},fullExpanded={},rawExpanded={},calls={},args={};
 const examples=[...audit.matchAll(/^example\b/gm)];
 const argNames=t=>{let i=0,out=[];while(i<t.length){while(/\s/.test(t[i]||""))i++;const open=t[i];if(open!=="("&&open!=="{")break;const close=open==="("?")":"}";let depth=1,j=i+1;for(;j<t.length&&depth;j++){if(t[j]===open)depth++;if(t[j]===close)depth--;}const group=t.slice(i+1,j-1);out.push(...group.split(":")[0].trim().split(/\s+/));i=j;}return out;};
 for(let i=0;i<endpoints.length;i++){const ep=endpoints[i],name=ep.slice(module.length+1),m=new RegExp("^theorem "+name+"\\b","m").exec(source);if(!m)throw Error("Missing endpoint");const a=m.index+m[0].length,b=source.indexOf(":=",a);raw[ep]=source.slice(a,b);full[ep]=raw[ep].trim();
  const e=examples[i],end= i+1<examples.length?examples[i+1].index:audit.length,x=e.index+e[0].length,y=audit.indexOf(":=",x);rawExpanded[ep]=audit.slice(x,y);fullExpanded[ep]=rawExpanded[ep].trim();
  const proof=audit.slice(y+2,end).split(/^#print axioms/m)[0],call=/\bexact\s+([A-Za-z0-9_.]+)\s+([^\n]+)/.exec(proof);if(!call)throw Error("Missing exact audit call");calls[ep]={endpoint:call[1],arguments:call[2].trim().split(/\s+/)};args[ep]=argNames(raw[ep]);
 }
 return {full_public_types:full,raw_public_types:raw,full_expanded_types:fullExpanded,raw_expanded_types:rawExpanded,calls,argument_order:args,example_count:examples.length};
}
function check(I,H){
 const C=[],ck=(name,value,detail)=>C.push({name,pass:!!value,...(detail===undefined?{}:{detail})});
 const R=I.records,body=id=>R[id].content,get=id=>JSON.parse(body(id)),core=n=>body("core:"+n),P=n=>get("core:"+n);
 const prefix=I.prefix,source=I.source,current=I.actual.current_tree,parent=I.actual.parent_tree;
 const leaves=Object.fromEntries(current.tree.filter(e=>e.type==="blob").map(e=>[e.path,e])),oldLeaves=Object.fromEntries(parent.tree.filter(e=>e.type==="blob").map(e=>[e.path,e]));
 ck("actual current metadata complete",!current.truncated&&current.sha===I.actual.source_path.leaf.sha);
 ck("actual parent metadata complete",!parent.truncated&&parent.sha===I.actual.parent_path.leaf.sha);
 ck("actual source and DATA lineage",I.actual.source_commit.sha===source&&I.actual.source_commit.parents.length===1&&I.actual.source_commit.parents[0].sha===I.data&&I.actual.data_commit.parents[0].sha===I.parent);
 const delta=P("CONTROL_DELTA.json"),program=P("PROGRAM_DELTA.json"),scope=P("scope.json"),contract=get("boundContract"),binding=get("boundIdentity"),manifest=P("CORE_MANIFEST.json");
 ck("fixed exact cohort",[scope.new_module_count,scope.new_endpoint_count,scope.new_native_stages,scope.old_module_count].join("/") ==="4/9/12/126");
 ck("prepared unarmed state",scope.status==="PREPARED_CURRENT_CONTROLS_PENDING"&&["source_commit","activation_base","root_control_review","independent_control_review"].every(k=>scope[k]===null));
 ck("current authority is bound",binding.source_commit===source&&binding.reviewed_commit===source&&binding.source_tree===I.actual.source_commit.tree.sha&&binding.source_subtree===current.sha&&binding.data_commit===I.data&&!binding.source_identity_binding_pending);
 ck("bound current contract exact",contract.reviewed_commit===source&&!contract.source_identity_binding_pending&&contract.required_report_schema==="p196-next-four-one-four-six-three-control-review-v1"&&contract.required_status==="CONTROL_SOURCE_PASS_NATIVE_PENDING");
 ck("bound counts match scope",["new_module_count","new_endpoint_count","new_native_stages","old_module_count","legacy_module_count","legacy_graft_count"].every(k=>contract[k]===scope[k]));
 const actualDiff=[];for(const path of [...new Set([...Object.keys(oldLeaves),...Object.keys(leaves)])].sort()){const a=oldLeaves[path],b=leaves[path];if(a?.sha!==b?.sha||a?.mode!==b?.mode)actualDiff.push({path,status:!a?"ADD":!b?"DELETE":"MODIFY",before:a||null,after:b||null});}
 ck("actual 20 MOD 5 ADD zero DELETE",actualDiff.filter(x=>x.status==="MODIFY").length===20&&actualDiff.filter(x=>x.status==="ADD").length===5&&!actualDiff.some(x=>x.status==="DELETE"));
 const expectedPaths=[...delta.pairs.map(p=>p.path),"CONTROL_DELTA.json","CORE_MANIFEST.json",...delta.new_files.map(x=>x.path),...delta.cache_additions.map(x=>x.path.slice(prefix.length+1))].sort();
 ck("all actual-parent changed paths exact",same(actualDiff.map(x=>x.path),expectedPaths));
 ck("eighteen full reversible file pairs",delta.pairs.length===18);
 for(const p of delta.pairs){const now=core(p.path);let old=null,forward=null,error=null;try{old=applyPair(now,p,true);forward=applyPair(old,p,false);}catch(e){error=String(e);}
  ck("full file inverse "+p.path,!error&&pin(H(old),p.before)&&oldLeaves[p.path]?.sha===p.before.git_blob&&oldLeaves[p.path]?.size===p.before.bytes,error||undefined);
  ck("full file forward "+p.path,!error&&forward===now&&pin(H(now),p.after)&&leaves[p.path]?.sha===p.after.git_blob);
 }
 for(const p of program.programs){const before=body(p.path==="prepare_next_history_gate.py"?"baselineController":"baselineReader"),after=core(p.path);let s=before;
  for(const f of p.frames){const count=s.split(f.before).length-1;ck("exact program frame "+f.label,count===f.count);s=s.split(f.before).join(f.after);}
  ck("whole exact program inverse "+p.path,s===after&&pin(H(before),p.before)&&pin(H(after),p.after));
 }
 const controller=core("prepare_next_history_gate.py"),oldController=body("baselineController"),reader=core("git_origin_cache.py"),oldReader=body("baselineReader");
 const blocks=pythonBlocks(controller),oldBlocks=pythonBlocks(oldController);ck("all28 controller blocks retained",blocks.length===28&&oldBlocks.length===28);
 for(let i=0;i<blocks.length;i++)ck("literal controller block "+blocks[i].name,blocks[i].name===oldBlocks[i]?.name&&blocks[i].body===oldBlocks[i]?.body);
 const native=blocks.find(x=>x.name==="NativeGate").body,oldNative=oldBlocks.find(x=>x.name==="NativeGate").body,methods=pythonBlocks(native,"    "),oldMethods=pythonBlocks(oldNative,"    ");ck("seven native methods",methods.length===7);
 for(let i=0;i<methods.length;i++)ck("literal native method "+methods[i].name,methods[i].name===oldMethods[i]?.name&&methods[i].body===oldMethods[i]?.body);
 const stage=methods.find(x=>x.name==="stage").body;ck("exact5290 strict stage",pin(H(stage),I.strict_stage_pin));
 const rp=pythonBlocks(reader),orp=pythonBlocks(oldReader);ck("reader callable bodies literal",same(rp,orp));
 const supports=Object.keys(leaves).filter(p=>!p.includes("/")&&(/^(restore.*\.py|original_provider\.py|validate_received_originals\.py)$/.test(p)));ck("seventeen unchanged support programs",supports.length===17&&supports.every(p=>leaves[p].sha===oldLeaves[p]?.sha));
 const pins=extractObject(controller,"INPUT_PINS"),oldPins=extractObject(oldController,"INPUT_PINS");
 ck("exact74 input pins",Object.keys(pins).length===74&&same(pins,binding.exact_input_pins));
 const changedPins=Object.keys(pins).filter(k=>!same(pins[k],oldPins[k]));ck("only four INPUT_PINS changes",same(changedPins.sort(),["git_origin_cache.py","ORIGIN_CACHE_BINDING.json","GIT_ORIGIN_CACHE_MANIFEST.json","SOURCE_REVIEW_SCHEMA_ALLOWLIST.json"].sort()));
 for(const [path,p] of Object.entries(pins))ck("actual input leaf "+path,leaves[path]?.type==="blob"&&leaves[path].mode==="100644"&&leaves[path].sha===p.git_blob&&leaves[path].size===p.bytes);
 ck("exact77 roles",Object.keys(contract.roles).length===77&&same(contract.roles,binding.roles));
 for(const [role,p] of Object.entries(contract.roles)){const rel=p.path.slice(prefix.length+1);ck("actual bound role "+role,p.path.startsWith(prefix+"/")&&leaves[rel]?.sha===p.git_blob&&leaves[rel]?.size===p.bytes);ck("core role agreement "+role,same(p,manifest.roles[role]));}
 for(const [path,p] of Object.entries(manifest.files))ck("actual core manifest leaf "+path,leaves[path]?.sha===p.git_blob&&leaves[path]?.size===p.bytes);
 const physical=P("ORIGINAL_GIT_BINDINGS.json");ck("exact111 physical bindings",physical.grafts.length===111);
 for(const p of physical.grafts)ck("actual physical graft "+p.path,leaves[p.path]?.sha===p.git_blob&&leaves[p.path]?.size===p.bytes&&leaves[p.path]?.mode==="100644"&&same(leaves[p.path],oldLeaves[p.path]));
 ck("physical guard still executed",controller.includes('for item in bindings["grafts"]:')&&controller.includes('len(bindings["grafts"])==111')&&controller.includes('path.stat().st_size==item["bytes"]'));
 const cache=P("GIT_ORIGIN_CACHE_MANIFEST.json"),oldCache=get("baselineCache"),cacheBinding=P("ORIGIN_CACHE_BINDING.json");
 ck("cache531 origins125 opaque48",cache.entries.length===531&&Object.keys(cache.original_api_commits).length===125&&cache.entries.filter(e=>e.content_kind!=="utf8").length===48);
 ck("old529 complete entries literal",same(cache.entries.slice(0,529),oldCache.entries));
 ck("old123 origin metadata literal",Object.keys(oldCache.original_api_commits).length===123&&Object.entries(oldCache.original_api_commits).every(([k,v])=>same(cache.original_api_commits[k],v)));
 ck("exact two ordinary cache additions",cache.entries.slice(529).every(e=>e.content_kind==="utf8")&&same(cache.entries.slice(529).map(e=>e.original_commit),["be89362881b0613466e69c7a8fcd9a1273486fc3","862b29ca292714e7b088613dc2a802100e9ce648"]));
 for(const e of cache.entries){const rel=e.cache_path.slice(prefix.length+1),x=leaves[rel];ck("actual cache leaf "+rel,x?.type==="blob"&&x.mode==="100644"&&x.sha===e.expected.git_blob_sha1&&x.size===e.expected.bytes);}
 const actualCache=current.tree.find(x=>x.path==="origin-cache");ck("actual DATA/cache binding",cacheBinding.snapshot_commit===I.data&&cacheBinding.snapshot_cache_tree===actualCache.sha&&binding.data_cache_tree===actualCache.sha&&cacheBinding.address_count===531&&cacheBinding.original_api_commit_count===125&&cacheBinding.opaque_member_count===48);
 ck("reader counts exactly coupled",reader.includes("ADDRESS_COUNT, ORIGIN_COUNT, OPAQUE_COUNT = 531, 125, 48"));
 const normalize=P("clock-repair-retry/ACTUAL_PARENT_NORMALIZATION.json"),spent=get("parentScope"),template=get("baselineScope");let normalized=clone(spent);
 ck("five-field normalization domain",same(normalize.field_changes.map(x=>x.field),["status","source_commit","activation_base","root_control_review","independent_control_review"]));
 for(const f of normalize.field_changes){ck("spent freeze field "+f.field,same(normalized[f.field],f.before)&&same(template[f.field],f.after));normalized[f.field]=f.after;}
 ck("exact complete prepared template",same(normalized,template)&&pin(H(body("parentScope")),normalize.actual_before)&&pin(H(body("baselineScope")),normalize.prepared_template));
 ck("three other target objects literal",same(scope.targets.slice(1),template.targets.slice(1)));
 const descriptor=H(JSON.stringify(sorted(scope.targets))).sha256;ck("whole target descriptor coupled",descriptor===contract.target_descriptor_sha256&&descriptor===binding.target_descriptor_sha256&&controller.includes('TARGET_DESCRIPTOR_SHA="'+descriptor+'"'));
 ck("current authority targets exact",same(P("CURRENT_SOURCE_AUTHORITY.json").targets,scope.targets)&&same(binding.targets,scope.targets));
 const union=P("PROVIDER_UNION126.json"),project=P("PROJECT_CLOSURE.json"),inventory=P("FULL_TYPE_INVENTORY.json"),allow=P("SOURCE_REVIEW_SCHEMA_ALLOWLIST.json");
 ck("literal126 union project types",["PROVIDER_UNION126.json","PROJECT_CLOSURE.json","FULL_TYPE_INVENTORY.json"].every(path=>leaves[path].sha===oldLeaves[path].sha));
 ck("complete126 import-only providers",union.providers.length===126&&union.provider_count===126&&union.ready_provider_count===126&&union.source_object_files===252&&union.accepted_module_rebuilds===0&&union.accepted_module_replays===0);
 const fields=["module","imports","source","object","restoration","accepted_key","acceptance_kind"],projection=union.providers.map(p=>Object.fromEntries(fields.map(k=>[k,p[k]])));
 ck("all126 full seven-field rows exact",same(projection,project.old_modules));
 const nodes=[...project.old_modules,...project.new_modules],order=project.project_order,edges=project.project_edges,position=Object.fromEntries(order.map((m,i)=>[m,i]));
 ck("130 nodes and247 exact edges",nodes.length===130&&order.length===130&&new Set(order).size===130&&Object.values(edges).reduce((n,a)=>n+a.length,0)===247);
 for(const n of nodes)ck("P196-only adjacency and order "+n.module,same(edges[n.module],n.imports.filter(x=>x.startsWith("P196.")))&&edges[n.module].every(d=>position[d]!==undefined&&position[d]<position[n.module]));
 ck("accepted Task33 Task42 unselected",![...union.providers,...scope.targets].some(t=>/OneSixFourteenEightReturnObstruction|OneFiveThirteenNineReturnFrontier$/.test(t.module)));
 let totalEndpoints=0;const targetChecks=[];
 for(let i=0;i<scope.targets.length;i++){const t=scope.targets[i],sr=t.source_path.slice(prefix.length+1),ar=t.audit_path.slice(prefix.length+1),rr=t.original_source_review.local_file,s=core(sr),a=core(ar),report=P(rr),inv=inventory.modules.find(x=>x.module===t.module),x=leanTypes(s,a,t.module,t.endpoints);
  totalEndpoints+=t.endpoints.length;
  ck("source/audit/genuine full pins "+i,pin(H(s),{bytes:t.source_bytes,sha256:t.source_sha256,git_blob:t.source_git_blob})&&pin(H(a),{bytes:t.audit_bytes,sha256:t.audit_sha256,git_blob:t.audit_git_blob})&&pin(H(core(rr)),t.original_source_review));
  ck("current strict report status "+i,report.schema==="p196-independent-source-api-review-v1"&&report.status==="SOURCE_API_PASS_NATIVE_PENDING"&&report.reviewed_commit===t.review_snapshot_commit&&report.source_origin===t.source_origin_commit&&report.audit_origin===t.audit_origin_commit&&report.source.path===t.source_origin_path&&report.audit.path===t.audit_origin_path);
  ck("current review schema snapshot "+i,allow.per_module[t.module]===report.schema&&allow.reviewed_snapshot_commit_per_module[t.module]===report.reviewed_commit&&allow.representation_per_module[t.module]==="standard-endpoint-maps-trimmed");
  ck("numeric imported count "+i,report.explicit_imported_types===t.endpoints.length&&x.example_count===t.endpoints.length);
  for(const key of ["full_public_types","raw_public_types","full_expanded_types","raw_expanded_types"]){ck("complete current "+key+" "+i,same(x[key],inv[key])&&same(x[key],report[key]));}
  for(const ep of t.endpoints)ck("complete explicit imported caller "+ep,x.calls[ep].endpoint===ep&&same(x.calls[ep].arguments,t.argument_order[ep])&&same(x.argument_order[ep],t.argument_order[ep])&&x.calls[ep].arguments.length===t.explicit_argument_counts[ep]);
  const imports=[...s.matchAll(/^import ([A-Za-z0-9_.]+)\s*$/gm)].map(x=>x[1]);ck("exact selected source imports "+i,same(imports,t.imports)&&same(imports,project.new_modules.find(x=>x.module===t.module).imports));
  const prints=z=>[...z.matchAll(/^#print axioms ([A-Za-z0-9_.]+)\s*$/gm)].map(x=>x[1]);ck("both exact axiom print lists "+i,same(prints(s),t.endpoints)&&same(prints(a),t.endpoints));
  ck("no source placeholder "+i,!/\b(sorry|admit|native_decide)\b|^\s*axiom\s/m.test(s));
  targetChecks.push({module:t.module,raw_type_bytes:t.endpoints.map(ep=>H(x.raw_public_types[ep]).bytes),callers:t.endpoints.map(ep=>x.calls[ep].arguments.length)});
 }
 ck("exact nine complete endpoints",totalEndpoints===9);
 ck("first corrected source and original audit",scope.targets[0].source_origin_commit==="be89362881b0613466e69c7a8fcd9a1273486fc3"&&scope.targets[0].audit_origin_commit==="7d8b315610f7596e33f38e2b1ee310898c86faf5"&&scope.targets[0].original_source_review.commit==="862b29ca292714e7b088613dc2a802100e9ce648");
 const prior=get("priorSourceControl"),physicalPrior=get("priorPhysicalControl");
 ck("prior source authority qualified",prior.reviewed_commit===I.baseline&&prior.status==="CONTROL_SOURCE_PASS_NATIVE_PENDING");
 ck("prior physical amendment retained",physicalPrior.reviewed_commit===I.baseline&&physicalPrior.status==="CONTROL_SOURCE_PASS_NATIVE_PENDING");
 ck("bound report role set unchanged",same(Object.keys(contract.roles).sort(),Object.keys(prior).filter(k=>contract.roles[k]).sort()));
 ck("history is explicitly noncurrent",P("clock-repair-retry/HISTORICAL_RECORDS.json").old_check_credit===0&&P("clock-repair-retry/HISTORICAL_RECORDS.json").old_checks_reexecuted===0);
 ck("source-independent current reviewer scope",I.reviewer==="v1_minimal_review"&&I.source_author==="native117_retry");
 return {schema:"p196-next-four-clock-retry-focused-v1-checks-v1",status:C.every(x=>x.pass)?"PASS":"FAIL",checks_passed:C.filter(x=>x.pass).length,checks_failed:C.filter(x=>!x.pass).length,checks:C,actual_diff:actualDiff,target_interfaces:targetChecks,old_suites_reexecuted:0,original_requests:0,parser_invocations:0,archive_requests:0,opaque_body_reads:0,native_processes:0};
}
module.exports={check,applyPair,leanTypes,pythonBlocks};
