
function reviewNative123Delta(I,B,H){
 const rows=[];
 const ck=(name,ok,detail)=>rows.push({name,pass:!!ok,...(detail===undefined?{}:{detail})});
 const text=k=>typeof B[k]==="string"?B[k]:B[k].body;
 const js=k=>JSON.parse(text(k));
 const clone=x=>JSON.parse(JSON.stringify(x));
 const canon=x=>x===null||typeof x!=="object"?JSON.stringify(x):Array.isArray(x)?"["+x.map(canon).join(",")+"]":"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+canon(x[k])).join(",")+"}";
 const eq=(a,b)=>canon(a)===canon(b);
 const pin=(label,s,w)=>ck(label,eq(H(s),w));
 const count=(s,q)=>q.length?s.split(q).length-1:0;
 function patchText(label,old,now,frames){
   let f=old;
   for(const a of frames){
    if(a.before_pin)pin(label+"/"+a.id+"/before-pin",a.before,a.before_pin);
    if(a.after_pin)pin(label+"/"+a.id+"/after-pin",a.after,a.after_pin);
    ck(label+"/"+a.id+"/forward-count",count(f,a.before)===a.count);
    f=f.split(a.before).join(a.after);
   }
   ck(label+"/whole-forward",f===now);
   let inv=now;
   for(const a of [...frames].reverse()){
    ck(label+"/"+a.id+"/inverse-count",count(inv,a.after)===a.count);
    inv=inv.split(a.after).join(a.before);
   }
   ck(label+"/whole-inverse",inv===old);
 }
 function jsonPatch(label,value,frames,orders,reverse){
  let result=clone(value);
  for(const f of reverse?[...frames].reverse():frames){
   const from=reverse?"after":"before",to=reverse?"before":"after",path=f.path;
   let parent=result;for(const part of path.slice(0,-1))parent=parent[part];
   const key=path[path.length-1],exists=path.length?Object.prototype.hasOwnProperty.call(parent,key):true;
   const actual=path.length?parent[key]:result;
   ck(label+"/"+(reverse?"inverse":"forward")+"/"+JSON.stringify(path)+"/guard",exists===f[from+"_exists"]&&(!exists||eq(actual,f[from])));
   if(!path.length){result=clone(f[to]);}
   else if(f[to+"_exists"]){parent[key]=clone(f[to]);}else{delete parent[key];}
  }
  for(const o of orders||[]){
   let at=result;for(const part of o.path)at=at[part];
   const keys=o[reverse?"before":"after"];
   ck(label+"/"+(reverse?"inverse":"forward")+"/"+JSON.stringify(o.path)+"/key-set",eq(Object.keys(at).sort(),[...keys].sort()));
   const reordered=Object.fromEntries(keys.map(k=>[k,at[k]]));
   if(!o.path.length)result=reordered;
   else{let parent=result;for(const part of o.path.slice(0,-1))parent=parent[part];parent[o.path[o.path.length-1]]=reordered;}
  }
  return result;
 }

 const D=js("current/CONTROL_DELTA.json"),M=js("current/METADATA_DELTA.json");
 pin("controller/actual-baseline",text("before/prepare_next_history_gate.py"),D.controller_before);
 pin("controller/actual-current",text("current/prepare_next_history_gate.py"),D.controller_after);
 ck("controller/exact-47-frames",D.controller_frames.length===47);
 patchText("controller",text("before/prepare_next_history_gate.py"),text("current/prepare_next_history_gate.py"),D.controller_frames);
 for(const h of D.helper_frames)patchText("helper/"+h.file,text("before/"+h.file),text("current/"+h.file),h.substitutions.map((f,i)=>({...f,id:String(i)})));
 ck("helpers/exact-three",D.helper_frames.length===3);
 ck("restorer/exact-eleven",D.new_restorer.frames.length===11);
 pin("restorer/current",text("current/"+D.new_restorer.file),D.new_restorer.after);
 pin("restorer/baseline",text("before/restore_received_width_eleven.py"),((({bytes,sha256,git_blob})=>({bytes,sha256,git_blob}))(D.new_restorer.baseline_origin)));
 patchText("restorer",text("before/restore_received_width_eleven.py"),text("current/"+D.new_restorer.file),D.new_restorer.frames);
 ck("metadata/exact-seventeen-pairs",M.pairs.length===17);
 for(const p of M.pairs){
  const a=text("before/"+p.file),b=text("core/"+p.file);
  pin("metadata/"+p.file+"/baseline-pin",a,p.before);pin("metadata/"+p.file+"/current-pin",b,p.after);
  const f=jsonPatch("metadata/"+p.file,JSON.parse(a),p.frames,p.key_orders,false);
  const r=jsonPatch("metadata/"+p.file,JSON.parse(b),p.frames,p.key_orders,true);
  ck("metadata/"+p.file+"/whole-forward",JSON.stringify(f,null,2)+"\n"===b);
  ck("metadata/"+p.file+"/whole-inverse",JSON.stringify(r,null,2)+"\n"===a);
 }
 const old=js("before/GIT_ORIGIN_CACHE_MANIFEST.json"),cur=js("current/GIT_ORIGIN_CACHE_MANIFEST.json"),cd=M.cache_delta;
 pin("cache/baseline-pin",text("before/GIT_ORIGIN_CACHE_MANIFEST.json"),cd.before);
 pin("cache/current-pin",text("current/GIT_ORIGIN_CACHE_MANIFEST.json"),cd.after);
 ck("cache/452-plus15",old.entries.length===452&&cd.added_entries.length===15&&cur.entries.length===467);
 ck("cache/91-plus6",Object.keys(old.original_api_commits).length===91&&Object.keys(cd.added_original_commits).length===6&&Object.keys(cur.original_api_commits).length===97);
 const reloc=e=>({...e,cache_path:cd.current_prefix+e.cache_path.slice(cd.baseline_prefix.length)});
 const byCurrent=new Map(cur.entries.map(e=>[e.original_commit+"\0"+e.original_path,e]));
 for(const e of old.entries){ck("cache/preserved/"+e.original_commit+"/"+e.original_path,e.cache_path.startsWith(cd.baseline_prefix+"/")&&eq(reloc(e),byCurrent.get(e.original_commit+"\0"+e.original_path)));}
 for(const [k,v] of Object.entries(old.original_api_commits))ck("cache/old-origin/"+k,eq(cur.original_api_commits[k],v));
 for(const [k,v] of Object.entries(cd.added_original_commits))ck("cache/new-origin/"+k,eq(cur.original_api_commits[k],v));
 for(const e of cd.added_entries)ck("cache/new-entry/"+e.original_commit+"/"+e.original_path,eq(e,byCurrent.get(e.original_commit+"\0"+e.original_path)));
 ck("cache/no-duplicate-address",byCurrent.size===467);
 const omitPayload=(o)=>{const v=clone(o);delete v.entries;delete v.original_api_commits;return v;};
 const hf=jsonPatch("cache/header",omitPayload(old),cd.header_frames,cd.header_key_orders,false);
 const hi=jsonPatch("cache/header",omitPayload(cur),cd.header_frames,cd.header_key_orders,true);
 ck("cache/header-forward",JSON.stringify(hf)===JSON.stringify(omitPayload(cur)));
 ck("cache/header-inverse",JSON.stringify(hi)===JSON.stringify(omitPayload(old)));
 ck("cache/exact-opaque-count",cur.entries.filter(e=>e.content_kind!=="utf8").length===45);
 const u122=js("current/PROVIDER_UNION122.json"),u123=js("current/PROVIDER_UNION123.json");
 pin("union/base",text("current/PROVIDER_UNION122.json"),M.new_union123.base_pin);
 pin("union/current",text("current/PROVIDER_UNION123.json"),M.new_union123.complete_pin);
 ck("union/123rows",u122.providers.length===122&&u123.providers.length===123&&u123.provider_count===123&&u123.source_object_files===246);
 ck("union/literal122rows",eq(u123.providers.slice(0,122),u122.providers));
 ck("union/literal122order",eq(u123.order.slice(0,122),u122.order));
 ck("union/declared-only-append",eq(u123.providers[122],M.new_union123.appended_row));
 ck("union/task16-import-only",u123.order[122]==="P196.Actual196NongrowthAdjacency.OneSixHighThirdIncomingBound"&&u123.providers[122].accepted_proof_replay_allowed===false);
 return {schema:"p196-r134-native123-delta-checks-v1",checks_passed:rows.filter(r=>r.pass).length,checks_failed:rows.filter(r=>!r.pass).length,checks:rows};
}


function reviewNative123Semantics(I,B,H){
 const rows=[],ck=(name,pass,detail)=>rows.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});
 const text=k=>typeof B[k]==="string"?B[k]:B[k].body,js=k=>JSON.parse(text(k));
 const canon=x=>x===null||typeof x!=="object"?JSON.stringify(x):Array.isArray(x)?"["+x.map(canon).join(",")+"]":"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+canon(x[k])).join(",")+"}";
 const eq=(a,b)=>canon(a)===canon(b),pair=x=>({bytes:x.bytes,sha256:x.sha256});
 function assignment(src,name){
  const re=new RegExp("^"+name+"\\s*=\\s*","m"),m=re.exec(src);if(!m)throw Error("Missing assignment "+name);
  const start=m.index+m[0].length;let depth=0,quoted=false,esc=false;
  for(let i=start;i<src.length;i++){const c=src[i];if(quoted){if(esc)esc=false;else if(c==="\\")esc=true;else if(c==='"')quoted=false;}
   else if(c==='"')quoted=true;else if(c==="{"||c==="[")depth++;else if(c==="}"||c==="]"){depth--;if(!depth)return JSON.parse(src.slice(start,i+1));}}
  throw Error("Unterminated assignment "+name);
 }
 function blocks(src,re){const m=[...src.matchAll(re)],out={};for(let i=0;i<m.length;i++)out[m[i][1]]=src.slice(m[i].index,i+1<m.length?m[i+1].index:src.length);return out;}
 const src=text("current/prepare_next_history_gate.py"),old=text("before/prepare_next_history_gate.py");
 const funcs=blocks(src,/^(?:def|class) ([A-Za-z_]\w*)[(:]/gm),oldfuncs=blocks(old,/^(?:def|class) ([A-Za-z_]\w*)[(:]/gm);
 const methods=blocks(funcs.NativeGate,/^    def ([A-Za-z_]\w*)\(/gm),oldmethods=blocks(oldfuncs.NativeGate,/^    def ([A-Za-z_]\w*)\(/gm);
 const F=js("current/FUNCTION_BINDINGS.json"),C=js("bound/CONTROL_REVIEW_CONTRACT.json");
 ck("callables/exact28",Object.keys(funcs).length===28&&eq(Object.keys(funcs),Object.keys(oldfuncs)));
 ck("callables/exact23literal",F.literal_top_level_blocks.length===23);
 for(const name of F.literal_top_level_blocks)ck("callable/literal/"+name,funcs[name]===oldfuncs[name]);
 ck("callables/exact5changed",eq(F.changed_top_level_blocks,["load_scope","bind_control_review","preflight","prepare","NativeGate"]));
 ck("native/exact7methods",Object.keys(methods).length===7);
 for(const name of F.literal_native_methods)ck("native/literal/"+name,methods[name]===oldmethods[name]);
 for(const[name,p]of Object.entries(F.native_methods))ck("native/current-pin/"+name,eq(H(methods[name]),p));
 ck("native/stage5290",H(methods.stage).bytes===5290&&H(methods.stage).git_blob==="c42ff67d89c91817eccde743721f1a97c8fcdb7d");
 ck("native/strictFlags",eq(assignment(src,"FLAGS"),["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"]));
 ck("native/limitsLiteral",funcs.native_limits===oldfuncs.native_limits&&funcs.child_limits===oldfuncs.child_limits);
 ck("native/sixNewStages",methods.execute.includes("assert len(self.receipts)==6 and len(self.accepted)==2"));
 ck("native/fiveAudits",methods.execute.includes('"endpoint_count":5,"explicit_imported_types":5'));
 ck("native/old246Integrity",methods.execute.includes('"old_source_object_files_unchanged":246'));
 ck("native/compileReplayAuditOrder",/self\.stage\(index,"compile",target\)[\s\S]*self\.stage\(index,"replay",target\)[\s\S]*self\.stage\(index,"audit",target\)/.test(methods.execute));
 const scope=js("current/scope.json"),targets=scope.targets,modules=targets.map(t=>t.module),eps=targets.flatMap(t=>t.endpoints);
 ck("scope/exactCounts",scope.old_module_count===123&&scope.new_module_count===2&&scope.new_endpoint_count===5&&scope.new_native_stages===6);
 ck("scope/currentModules",eq(modules,assignment(src,"EXPECTED_MODULES")));
 ck("scope/currentEndpoints",eq(eps,assignment(src,"EXPECTED_ENDPOINTS"))&&eps.length===5);
 ck("scope/inactive",scope.status==="PREPARED_INACTIVE_CURRENT_CONTROLS_PENDING"&&["source_commit","activation_base","root_control_review","independent_control_review"].every(k=>scope[k]===null));
 ck("scope/closedPendingDependencies",scope.pending123_dependencies.length===0&&scope.received_task16_restoration_binding_pending===false);
 ck("scope/noOldProofProcesses",["old_builds","old_replays","new_tool_builds","new_trace_files","new_ledger_entries","receiver_original_requests_in_this_gate"].every(k=>scope[k]===0));
 ck("scope/descriptorHash",H(canon(targets)).sha256===C.target_descriptor_sha256&&src.includes('TARGET_DESCRIPTOR_SHA="'+C.target_descriptor_sha256+'"'));
 ck("contract/currentIdentity",C.reviewed_commit===I.core&&C.source_identity_binding_pending===false);
 ck("contract/requiredSchema",C.required_report_schema==="p196-next-two-union123-control-review-v1"&&C.required_status==="CONTROL_SOURCE_PASS_NATIVE_PENDING");
 ck("contract/exact68roles",Object.keys(C.roles).length===68);
 const pinset=assignment(src,"INPUT_PINS");
 ck("input/exact65pins",Object.keys(pinset).length===65);
 for(const[n,p]of Object.entries(pinset))ck("input/"+n,eq(H(text("current/"+n)),p));
 for(const[role,p]of Object.entries(C.roles))ck("role/"+role,eq(H(text("current/"+p.path.slice(I.prefix.length+1))),{bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob}));
 const S=js("current/SOURCE_REVIEW_SCHEMA_ALLOWLIST.json"),adapter=text("current/source_review_contract.py");
 const adapterSchema=/require\(schemas\["schema"\] == "([^"]+)"/.exec(adapter)?.[1];
 const controllerSchema=/assert schemas\["schema"\]=="([^"]+)"/.exec(src)?.[1];
 ck("sourceContract/crossFileSchemaEquality",S.schema===adapterSchema&&S.schema===controllerSchema,{allowlist:S.schema,adapter:adapterSchema,controller:controllerSchema});
 ck("sourceContract/strictSourceAliasRequirement",adapter.includes('require(values and all(value == expected_commit for value in values)'));
 ck("sourceContract/allGitAliases",adapter.includes('require(blobs and all(value == target[role + "_git_blob"] for value in blobs)'));
 ck("sourceContract/currentSnapshot",adapter.includes('reviewed.get("reviewed_commit") == expected_snapshot'));
 ck("sourceContract/exactCountType",adapter.includes('type(reviewed["explicit_imported_types"]) is int'));
 const workflow=text("current/research-serotine95-next-history.yml.txt");
 ck("workflow/currentCounts",workflow.includes("two return-cut modules")&&workflow.includes("123 restored accepted providers")&&workflow.includes("five endpoints"));
 ck("workflow/currentStageLabel",workflow.includes("Two strict compiles")&&workflow.includes("five full-type imported audits"));
 ck("workflow/resourceLimits",workflow.includes("ulimit -v 8388608")&&workflow.includes("ulimit -s 65536")&&workflow.includes("ulimit -t 1200")&&workflow.includes("timeout --signal=TERM --kill-after=10s 1200"));
 ck("workflow/singleCore",workflow.includes("taskset -c")&&workflow.includes('LEAN_NUM_THREADS: "1"')&&workflow.includes('KERNEL_REPLAY_JOBS: "1"'));
 ck("workflow/reviewedPrefixOnly",!workflow.includes(I.baseline_prefix)&&workflow.split(I.prefix).length-1===19);

 const inventory=js("current/FULL_TYPE_INVENTORY.json").modules,project=js("current/PROJECT_CLOSURE.json"),u122=js("current/PROVIDER_UNION122.json"),u123=js("current/PROVIDER_UNION123.json");
 ck("project/125nodes",project.project_order.length===125&&new Set(project.project_order).size===125);
 ck("project/exactOrder",eq(project.project_order,u123.order.concat(modules)));
 ck("project/noUnselectedDependency",project.unselected_dependencies.length===0);
 const graph=new Map([...u123.providers,...targets].map(t=>[t.module,t.imports]));
 ck("project/exactMembership",graph.size===125&&eq([...graph.keys()].sort(),[...project.project_order].sort()));
 for(const [module,imports]of graph){
  const local=imports.filter(x=>!project.standard_modules.includes(x));
  ck("project/directEdges/"+module,eq(project.project_edges[module],local));
  ck("project/topological/"+module,local.every(dep=>graph.has(dep)&&project.project_order.indexOf(dep)<project.project_order.indexOf(module)));
 }
 ck("target/acceptedTask16Excluded",!modules.includes("P196.Actual196NongrowthAdjacency.OneSixHighThirdIncomingBound"));
 ck("target/noAcceptedProviderSelected",modules.every(m=>!u123.order.includes(m)));
 for(const t of targets){
  const source=text("target/"+t.module+"/source"),audit=text("target/"+t.module+"/audit"),review=js("current/"+t.original_source_review.local_file),inv=inventory.find(x=>x.module===t.module);
  ck("target/"+t.module+"/sourcePin",eq(H(source),{bytes:t.source_bytes,sha256:t.source_sha256,git_blob:t.source_git_blob}));
  ck("target/"+t.module+"/auditPin",eq(H(audit),{bytes:t.audit_bytes,sha256:t.audit_sha256,git_blob:t.audit_git_blob}));
  ck("target/"+t.module+"/reviewPin",eq(H(text("current/"+t.original_source_review.local_file)),{bytes:t.original_source_review.bytes,sha256:t.original_source_review.sha256,git_blob:t.original_source_review.git_blob}));
  ck("target/"+t.module+"/reviewStatus",review.status==="SOURCE_API_PASS_NATIVE_PENDING"&&review.checks_failed===0&&review.native_acceptance===false&&review.blockers.length===0);
  ck("target/"+t.module+"/reviewSnapshot",review.reviewed_commit===t.review_snapshot_commit&&t.review_snapshot_commit===S.reviewed_snapshot_commit_per_module[t.module]);
  ck("target/"+t.module+"/numericImported",typeof review.explicit_imported_types==="number"&&review.explicit_imported_types===t.endpoints.length&&t.explicit_imported_types===t.endpoints.length);
  ck("target/"+t.module+"/currentModule",review.module===t.module&&eq(review.endpoints,t.endpoints));
  for(const role of ["source","audit"]){
    const ent=review[role],aliases=role==="source"?["source_origin_commit","source_snapshot","source_origin"]:["audit_origin_commit","audit_snapshot","audit_origin"];
    const commits=aliases.filter(k=>Object.prototype.hasOwnProperty.call(review,k)).map(k=>review[k]);if("commit"in ent)commits.push(ent.commit);
    ck("target/"+t.module+"/"+role+"Aliases",commits.length>0&&commits.every(v=>v===t[role+"_origin_commit"]));
    const blobs=["git_blob","git_blob_sha1"].filter(k=>k in ent).map(k=>ent[k]);
    ck("target/"+t.module+"/"+role+"GitAliases",blobs.length>0&&blobs.every(v=>v===t[role+"_git_blob"]));
    ck("target/"+t.module+"/"+role+"Origin",ent.path===t[role+"_origin_path"]&&ent.bytes===t[role+"_bytes"]&&ent.sha256===t[role+"_sha256"]);
  }
  const pub=[...source.matchAll(/^theorem ([A-Za-z0-9_]+)\b/gm)],examples=[...audit.matchAll(/^example\b/gm)];
  ck("target/"+t.module+"/completePublicInventory",eq(pub.map(m=>t.module+"."+m[1]),t.endpoints));
  ck("target/"+t.module+"/completeAuditInventory",examples.length===t.endpoints.length);
  for(let j=0;j<t.endpoints.length;j++){
    const ep=t.endpoints[j],pm=pub[j],am=examples[j];
    const raw=source.slice(pm.index+pm[0].length,source.indexOf(":=",pm.index+pm[0].length));
    const exp=audit.slice(am.index+am[0].length,audit.indexOf(":=",am.index+am[0].length));
    ck("api/"+ep+"/fullSourceAudit",raw.trim()===exp.trim());
    ck("api/"+ep+"/fourReviewMaps",review.raw_public_types[ep]===raw&&review.raw_expanded_types[ep]===exp&&review.full_public_types[ep]===raw.trim()&&review.full_expanded_types[ep]===exp.trim());
    ck("api/"+ep+"/fourInventoryMaps",inv.raw_public_types[ep]===raw&&inv.raw_expanded_types[ep]===exp&&inv.full_public_types[ep]===raw.trim()&&inv.full_expanded_types[ep]===exp.trim());
    ck("api/"+ep+"/callers",eq(review.argument_order[ep],t.argument_order[ep])&&review.explicit_argument_counts[ep]===t.argument_order[ep].length&&inv.explicit_argument_counts[ep]===t.argument_order[ep].length);
    const next=examples[j+1]?.index??audit.length,proof=audit.slice(audit.indexOf(":=",am.index),next).split("#print")[0];
    ck("api/"+ep+"/actualCall",proof.replace(/\s+/g," ").trim()===(":= by exact "+ep+" "+t.argument_order[ep].join(" ")));
  }
  ck("target/"+t.module+"/imports",eq([...source.matchAll(/^import (\S+)$/gm)].map(m=>m[1]),t.imports));
  ck("target/"+t.module+"/auditImport",eq([...audit.matchAll(/^import (\S+)$/gm)].map(m=>m[1]),[t.module]));
  ck("target/"+t.module+"/sourcePrints",eq([...source.matchAll(/^#print axioms (\S+)$/gm)].map(m=>m[1]),t.endpoints));
  ck("target/"+t.module+"/auditPrints",eq([...audit.matchAll(/^#print axioms (\S+)$/gm)].map(m=>m[1]),t.endpoints));
 }

 const plan=js("current/EXTRA_RECEIVED_TASK16_PLAN.json"),ca=js("current/received-task16-groups/run-52229843513/CASE.json"),des=js("received/descriptor"),ctx=js("received/context"),row=u123.providers[122],g=plan.groups[0],provider=ca.providers[0],accepted=js("received/accepted");
 ck("received/readyV2",des.schema==="p196-verified-original-modules-receiving-v2"&&des.status==="VERIFIED");
 ck("received/oneProviderTenMembers",plan.groups.length===1&&plan.extra_provider_count===1&&des.module_order.length===1&&des.selected_member_count===10&&Object.keys(des.carrier.members).length===10);
 ck("received/threeOriginalStages",des.original_stage_receipts===3&&accepted.stage_receipts.length===3);
 ck("received/122to123",plan.provider_count_before===122&&plan.provider_count_after===123&&plan.source_object_files_before===244&&plan.source_object_files_added===2&&plan.source_object_files_after===246);
 ck("received/unchangedCaps",eq(plan.limits,{max_object_bytes:8388608,max_metadata_bytes:1048576,max_total_bytes:16777216}));
 ck("received/measuredObjectCap",row.object.bytes===930080&&row.object.bytes<=plan.limits.max_object_bytes);
 ck("received/aggregateCap",plan.measured_selected_and_descriptor_bytes===Object.values(des.carrier.members).reduce((n,v)=>n+v.bytes,0)+H(text("received/descriptor")).bytes&&plan.measured_selected_and_descriptor_bytes<=plan.limits.max_total_bytes);
 ck("received/literalValidator",H(text("current/validate_received_originals.py")).git_blob==="a8167954ca8451bdab4cc1f75341918e0f822349");
 ck("received/planUnionPins",eq(plan.base_union_pin,H(text("current/PROVIDER_UNION122.json")))&&eq(plan.complete_union_pin,H(text("current/PROVIDER_UNION123.json"))));
 ck("received/casePin",eq(g.case_pin,H(text("current/received-task16-groups/run-52229843513/CASE.json"))));
 ck("received/descriptorPin",eq(H(text("received/descriptor")),{bytes:g.descriptor_origin.bytes,sha256:g.descriptor_origin.sha256,git_blob:g.descriptor_origin.git_blob}));
 ck("received/originalIdentity",eq(des.original,ca.original)&&eq(g.original,ca.original)&&eq(row.acceptance.identity,{run_id:ca.original.run_id,head:ca.original.head,run_attempt:ca.original.run_attempt,job_id:ca.original.job_id}));
 ck("received/originalPartition",eq(des.original_partition,ca.original_partition)&&eq(g.original_partition,ca.original_partition)&&ca.original_partition.accepted.length===1&&ca.original_partition.failed.length===1&&ca.original_partition.unattempted.length===1);
 ck("received/originalSourceAuthority",des.original_source_packet_commit==="65194f8a1a949a994deab4d84d8315c98649cb70"&&row.source.original_source_authority.commit==="31142d47cb053264f0baf435107dcfe16ec932f3");
 ck("received/acceptedRecord",eq(accepted,provider.accepted_record)&&eq(accepted,row.acceptance.record)&&eq(des.accepted_records,[accepted]));
 ck("received/fullOriginalTypes",eq(des.full_public_types,{[row.module]:provider.full_type}));
 ck("received/descriptorCaseCarrier",eq(des.case_origin,g.case_origin)&&eq(des.carrier,g.carrier)&&des.case_origin.commit===des.carrier.commit);
 ck("received/onlyDataCounters",des.received_original_requests===1&&des.accepted_proof_processes===0&&des.native_processes===0&&des.ref_mutations===0&&plan.original_endpoint_requests===0&&plan.accepted_proof_replays===0&&plan.native_processes===0&&plan.ref_mutations===0);
 ck("received/noCanonicalPromotion",row.accepted_key===null&&row.trace===null&&row.acceptance_kind==="ORIGINAL_STANDALONE_ACCEPTANCE_RECEIVED_GIT"&&row.accepted_proof_replay_allowed===false&&eq(des.canonical_keys,{[row.module]:null}));
 ck("received/122HistoricalContext",ctx.old_module_count===122&&ctx.provider_union_count===122&&Object.keys(ctx.dependencies).length===122&&des.historical_context_provider_count===122&&ca.original_old_module_count===122);
 ck("received/contextHash",H(text("received/context")).sha256===ca.dependency_context_sha256&&des.dependency_context_sha256===ca.dependency_context_sha256);
 for(const oldrow of u122.providers)ck("received/historicalPair/"+oldrow.module,eq(ctx.dependencies[oldrow.module]?.source,pair(oldrow.source))&&eq(ctx.dependencies[oldrow.module]?.object,pair(oldrow.object))&&eq(ca.expected_old_objects[oldrow.module],pair(oldrow.object)));
 for(const dep of provider.imports){const r=u122.providers.find(x=>x.module===dep);ck("received/directDependency/"+dep,!!r&&eq(provider.direct_dependency_pins[dep].source,pair(r.source))&&eq(provider.direct_dependency_pins[dep].object,pair(r.object)));}
 for(const kind of ["compile","replay","audit"]){
  const st=js("received/stage/"+kind),raw=text("received/stage/"+kind),named=accepted.stage_receipts.find(x=>x.name==="01-"+kind);
  ck("received/stageHash/"+kind,H(raw).sha256===named.sha256&&named.status==="PASS");
  ck("received/stageSaved/"+kind,provider.saved_stage_records.some(x=>eq(x,st))&&!Object.prototype.hasOwnProperty.call(st,"name"));
  ck("received/stageStatus/"+kind,st.status==="PASS");
 }

 const R=text("current/restore_received_task16.py");
 const guards=[
 'require(base_result["status"] == "VERIFIED" and base_result["provider_count"] == 122',
 'require(set(base) == set(by), "Exact current122 membership")',
 'require(row[role] == pair_pin(by[module][role]), "Current base122 source/object substitution")',
 'require(descriptor["selected_member_count"] == member_count and',
 'descriptor["original_stage_receipts"] == 3 * len(modules)',
 'require(set(origins) == expected_keys and len(origins) == member_count',
 'require(output == descriptor["providers"] and list(output) == list(modules)',
 'require(available[dep][role] == provider["direct_dependency_pins"][dep][role]',
 'write_new(path, raw)','path.chmod(0o444)',
 'require(list(restored) == list(MODULES) and len(restored) == 1 and selected_members == 10',
 'require(set(available) == set(complete_by) and len(available) == 123',
 'require(not list(context.rglob("*.trace")) and not list(context.rglob("kernel-replay-ok.json"))'
 ];
 for(let i=0;i<guards.length;i++)ck("restoration/runtimeGuard/"+i,R.includes(guards[i]));
 ck("restoration/noNetworkOrProcessImport",!/^(?:import|from) .*\b(?:subprocess|requests|urllib|socket)\b/m.test(R)&&!/\bos\.system\s*\(/.test(R));
 ck("restoration/currentModuleOnly",R.includes('MODULES = ("P196.Actual196NongrowthAdjacency.OneSixHighThirdIncomingBound",)'));
 const tree=js("metadata/current_subtree"),leaves=new Map(tree.tree.filter(x=>x.type==="blob").map(x=>[x.path,x]));
 ck("actualTree/complete",tree.truncated===false&&tree.sha===I.core_subtree);
 for(const [role,p]of Object.entries(C.roles)){
  const q=leaves.get(p.path.slice(I.prefix.length+1));
  ck("actualTree/role/"+role,!!q&&q.mode==="100644"&&q.sha===p.git_blob&&q.size===p.bytes);
 }
 for(const[n,p]of Object.entries(pinset)){const q=leaves.get(n);ck("actualTree/input/"+n,!!q&&q.mode==="100644"&&q.sha===p.git_blob&&q.size===p.bytes);}
 const cache=js("current/GIT_ORIGIN_CACHE_MANIFEST.json");
 for(const e of cache.entries){const q=leaves.get(e.cache_path.slice(I.prefix.length+1));ck("actualTree/cache/"+e.original_commit+"/"+e.original_path,!!q&&q.mode===e.expected.mode&&q.type===e.expected.type&&q.sha===e.expected.git_blob_sha1&&q.size===e.expected.bytes);}
 ck("actualTree/exactCacheCount",[...leaves.keys()].filter(x=>x.startsWith("origin-cache/")).length===467);
 const active=[...leaves.keys()].filter(x=>x.startsWith("sources/")).sort();
 ck("actualTree/onlyTwoSourceAuditPairs",eq(active,targets.flatMap(t=>[t.source_path.slice(I.prefix.length+1),t.audit_path.slice(I.prefix.length+1)]).sort()));
 const extras=js("current/METADATA_DELTA.json").cache_delta;
 for(const [commit,declared]of Object.entries(extras.added_original_commits)){
  const actual=js("metadata/origin/"+commit);
  ck("actualOrigin/commit/"+commit,actual.sha===commit&&actual.tree.sha===declared.tree.sha&&eq(actual.parents,declared.parents));
 }
 for(const e of extras.added_entries){
  if(e.content_kind==="utf8")ck("actualOrigin/body/"+e.original_commit+"/"+e.original_path,eq(H(text("origin/"+e.original_commit+"/"+e.original_path)),{bytes:e.expected.bytes,sha256:e.expected.sha256,git_blob:e.expected.git_blob_sha1}));
  else{const parent=js("metadata/opaque_parent"),q=parent.find(x=>x.name===e.original_path.split("/").pop());ck("actualOrigin/opaqueMetadataOnly",!!q&&q.type==="file"&&q.sha===e.expected.git_blob_sha1&&q.size===e.expected.bytes);}
 }
 const reader=text("current/git_origin_cache.py");
 ck("cacheReader/currentCounts",reader.includes("ADDRESS_COUNT, ORIGIN_COUNT, OPAQUE_COUNT = 467, 97, 45"));
 ck("cacheReader/currentPrefix",reader.includes(I.prefix+"/origin-cache")&&!reader.includes(I.baseline_prefix+"/origin-cache"));
 const headerPins=assignment(R,"PLAN_PIN");
 ck("restoration/pinnedPlan",eq(headerPins,H(text("current/EXTRA_RECEIVED_TASK16_PLAN.json"))));
 ck("restoration/pinnedBase",eq(assignment(R,"BASE_UNION_PIN"),H(text("current/PROVIDER_UNION122.json"))));
 ck("restoration/pinnedComplete",eq(assignment(R,"COMPLETE_UNION_PIN"),H(text("current/PROVIDER_UNION123.json"))));
 return {schema:"p196-r134-native123-semantic-checks-v1",checks_passed:rows.filter(r=>r.pass).length,checks_failed:rows.filter(r=>!r.pass).length,checks:rows};
}


function reviewNative123Binding(I,B,H){
 const rows=[],ck=(name,pass,detail)=>rows.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});
 const t=k=>typeof B[k]==="string"?B[k]:B[k].body,j=k=>JSON.parse(t(k));
 const can=x=>x===null||typeof x!=="object"?JSON.stringify(x):Array.isArray(x)?"["+x.map(can).join(",")+"]":"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+can(x[k])).join(",")+"}";
 const eq=(a,b)=>can(a)===can(b),copy=x=>JSON.parse(JSON.stringify(x));
 const C=j("bound/CONTROL_REVIEW_CONTRACT.json"),U=j("core/CONTROL_REVIEW_CONTRACT.json"),Q=j("bound/binding/ACTUAL_SOURCE_BINDING.json");
 const core=j("metadata/core"),bound=j("metadata/bound"),author=j("metadata/author"),final=j("metadata/final");
 ck("identity/core",core.sha===I.core&&core.tree.sha===I.core_tree&&core.parents.length===1&&core.parents[0].sha===I.schema_program_core);
 ck("identity/bound",bound.sha===I.bound&&bound.parents.length===1&&bound.parents[0].sha===I.core);
 ck("identity/author",author.sha===I.author&&author.parents.length===1&&author.parents[0].sha===I.bound);
 ck("identity/final",final.sha===I.author_final&&final.parents.length===1&&final.parents[0].sha===I.author);
 ck("identity/currentContract",C.reviewed_commit===I.core&&C.source_identity_binding_pending===false&&U.reviewed_commit===null&&U.source_identity_binding_pending===true);
 const inv=copy(C);inv.reviewed_commit=null;inv.source_identity_binding_pending=true;
 ck("identity/onlyContractBindingFields",eq(inv,U));
 ck("identity/currentBinding",Q.source_core===I.core&&Q.source_tree===I.core_tree&&Q.source_subtree===I.core_subtree&&Q.source_prefix===I.prefix);
 ck("identity/bindingCounts",Q.role_count===68&&Q.input_pin_count===65&&Q.new_module_count===2&&Q.new_endpoint_count===5&&Q.new_native_stages===6&&Q.retained_provider_count===123&&Q.prospective_dag_count===125);
 ck("identity/noActions",Q.native_execution===false&&Q.original_endpoint_requests===0&&Q.opaque_payload_reads===0&&Q.ref_mutations===0&&Q.source_core_unchanged===true);
 const readiness=j("bound/READINESS.json"),prepared=j("core/READINESS.json");
 ck("identity/preparedReadiness",prepared.source_core===null&&prepared.current_source_identity_bound===false&&prepared.activation_allowed===false);
 ck("identity/currentReadiness",readiness.source_core===I.core&&readiness.current_source_identity_bound===true&&readiness.activation_allowed===false&&readiness.native_acceptance===false);
 const bd=j("metadata/boundDiff"),fd=j("metadata/finalDiff");
 ck("publication/boundOnlyFiveDocumentaryFiles",eq(bd.files.map(x=>x.filename.slice(I.prefix.length+1)).sort(),["CONTROL_REVIEW_CONTRACT.json","READINESS.json","binding/ACTUAL_GIT_LEAVES.json","binding/ACTUAL_SOURCE_BINDING.json","binding/BINDING_CHECKS.json"].sort())&&bd.files.every(x=>x.status==="modified"));
 ck("publication/receiptOnlyFinal",fd.files.length===1&&fd.files[0].filename===I.prefix+"/author_checks/PUBLICATION_READBACK.json"&&fd.files[0].status==="modified");
 const receipt=j("publication/authorReceipt");
 ck("publication/receiptIdentity",receipt.current_source_core===I.core&&receipt.current_identity_binding===I.bound&&receipt.current_author_commit===I.author);
 ck("publication/noNativeClaim",receipt.current_control_approval===false&&receipt.native_acceptance_claimed===false&&receipt.original_endpoint_requests===0&&receipt.original_parser_invocations===0&&receipt.opaque_body_reads===0&&receipt.native_processes===0&&receipt.accepted_proof_replays===0&&receipt.ref_mutations===0);
 ck("publication/authorEvidenceSeparate",receipt.returned_reproduction.checks_passed===2488&&receipt.returned_reproduction.checks_failed===0&&receipt.returned_reproduction.source_checks_passed===2404&&receipt.returned_reproduction.whole_reference_checks===81);
 const correction=j("current/RUNTIME_SCHEMA_CORRECTION.json");
 ck("correction/oldCandidateNotApproved",correction.superseded_core===I.rejected_core&&correction.reviewer==="R134 /root/verification_access");
 const sf=correction.schema_frame,oldAdapter=t("rejected/source_review_contract.py"),adapter=t("current/source_review_contract.py");
 ck("correction/exactAdapterFrame",oldAdapter.split(sf.before).length-1===1&&oldAdapter.replace(sf.before,sf.after)===adapter&&adapter.replace(sf.after,sf.before)===oldAdapter);
 ck("correction/adapterPins",eq(H(oldAdapter),correction.before_helper)&&eq(H(adapter),correction.after_helper));
 let work=t("rejected/research-serotine95-next-history.yml.txt");
 for(const f of correction.workflow_display_frames){ck("correction/workflowFrame/"+f.id,work.split(f.before).length-1===f.count);work=work.split(f.before).join(f.after);}
 ck("correction/wholeWorkflow",work===t("current/research-serotine95-next-history.yml.txt"));
 let inverse=work;for(const f of [...correction.workflow_display_frames].reverse())inverse=inverse.split(f.after).join(f.before);
 ck("correction/workflowInverse",inverse===t("rejected/research-serotine95-next-history.yml.txt"));
 const current=t("current/prepare_next_history_gate.py"),previous=t("rejected/prepare_next_history_gate.py");
 ck("correction/controllerPins",eq(H(previous),correction.before_controller)&&eq(H(current),correction.after_controller));
 const start=x=>x.slice(x.indexOf("\ndef sha("));
 ck("correction/allControllerBodiesLiteral",start(current)===start(previous)&&start(current).length>100000);
 const assignment=(src,name)=>{const m=new RegExp("^"+name+"\\s*=\\s*","m").exec(src);const start=m.index+m[0].length;let depth=0,q=false,e=false;for(let k=start;k<src.length;k++){const c=src[k];if(q){if(e)e=false;else if(c==="\\")e=true;else if(c==='"')q=false;}else if(c==='"')q=true;else if(c==="{"||c==="[")depth++;else if(c==="}"||c==="]"){depth--;if(!depth)return JSON.parse(src.slice(start,k+1));}}throw Error(name);};
 const op=assignment(previous,"INPUT_PINS"),np=assignment(current,"INPUT_PINS");
 ck("correction/onlyAdapterInputPin",eq(Object.keys(op),Object.keys(np))&&Object.keys(op).filter(k=>!eq(op[k],np[k])).join(",")==="source_review_contract.py");
 ck("correction/currentAdapterInputPin",eq(np["source_review_contract.py"],H(adapter)));
 for(const name of ["scope.json","GIT_ORIGIN_CACHE_MANIFEST.json","PROVIDER_UNION123.json","PROJECT_CLOSURE.json","FULL_TYPE_INVENTORY.json","SOURCE_REVIEW_SCHEMA_ALLOWLIST.json","restore_received_task16.py","EXTRA_RECEIVED_TASK16_PLAN.json"]){
  ck("correction/unchanged/"+name,t("current/"+name)===t("rejected/"+name));
 }
 const completed=j("bound/binding/ACTUAL_GIT_LEAVES.json"),detail=j("bound/binding/PATH_PROOF_COMPLETION.json");
 ck("pathProof/currentSource",completed.source_core===I.core&&completed.source_tree===I.core_tree&&completed.opaque_body_reads===0);
 ck("pathProof/oldGapDisclosed",detail.affected_paths.length===3&&detail.controller_changed===false&&detail.cache_blob_changed===false&&detail.opaque_body_reads===0);
 ck("pathProof/allFifteen",completed.new_cache_leaves.length===15);
 for(const row of completed.new_cache_leaves){
  const chain=row.actual_path_chain,leaf=row.actual_leaf,parts=row.origin.path.split("/");
  ck("pathProof/complete/"+row.origin.key,chain.length===parts.length&&chain.every((v,n)=>v.path===parts[n]&&(n===0||v.parent_tree_sha===chain[n-1].sha))&&leaf.sha===row.origin.git_blob&&leaf.size===row.origin.bytes&&leaf.type==="blob"&&chain.at(-1).sha===leaf.sha);
 }
 ck("qualification/noReviewExecutionAuthority",I.review_actions.original_requests===0&&I.review_actions.native_processes===0&&I.review_actions.accepted_proof_replays===0&&I.review_actions.ref_mutations===0&&I.review_actions.opaque_body_reads===0);
 return {schema:"p196-r134-native123-binding-correction-checks-v1",checks_passed:rows.filter(r=>r.pass).length,checks_failed:rows.filter(r=>!r.pass).length,checks:rows};
}

function reviewCurrentNative123(I,B,H) {
 const d=reviewNative123Delta(I,B,H),s=reviewNative123Semantics(I,B,H),b=reviewNative123Binding(I,B,H);
 const checks=[...d.checks.map(x=>({...x,component:"complete_delta"})),...s.checks.map(x=>({...x,component:"semantic_and_provenance"})),...b.checks.map(x=>({...x,component:"current_binding_and_correction"}))];
 return {schema:"p196-r134-native123-independent-checks-v1",reviewed_commit:I.core,components:{complete_delta:{passed:d.checks_passed,failed:d.checks_failed},semantic_and_provenance:{passed:s.checks_passed,failed:s.checks_failed},current_binding_and_correction:{passed:b.checks_passed,failed:b.checks_failed}},checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks};
}
