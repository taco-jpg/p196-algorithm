
function jsonAssignment(text,name){
 const m=new RegExp("^"+name+"\\s*=\\s*","m").exec(text);
 if(!m)throw Error("Missing assignment "+name);
 let i=m.index+m[0].length,start=i,open=text[i];
 if(open!=="["&&open!=="{"){let e=text.indexOf("\n",i);return JSON.parse(text.slice(i,e<0?text.length:e));}
 let n=0,q=false,esc=false;
 for(;i<text.length;i++){const ch=text[i];if(q){if(esc)esc=false;else if(ch==="\\")esc=true;else if(ch==='"')q=false;continue;}
 if(ch==='"'){q=true;continue;}if(ch==="["||ch==="{")n++;if(ch==="]"||ch==="}"){n--;if(n===0)return JSON.parse(text.slice(start,i+1));}}
 throw Error("Unclosed assignment "+name);
}
function topBlocks(text){
 const ms=[...text.matchAll(/^(?:def|class) (\w+)[^\n]*\n/gm)];
 return Object.fromEntries(ms.map((m,i)=>[m[1],text.slice(m.index,i+1<ms.length?ms[i+1].index:text.length)]));
}
function methods(text){
 const ms=[...text.matchAll(/^    def (\w+)[^\n]*\n/gm)];
 const classEnd=text.indexOf("\ndef execute():");
 return Object.fromEntries(ms.map((m,i)=>[m[1],text.slice(m.index,i+1<ms.length?ms[i+1].index:classEnd+1)]));
}

function reviewCurrent(inputs,hashText){
 const texts=inputs.texts, rows=[];
 const chk=(group,id,pass,detail)=>{rows.push({group,id,pass:!!pass,...(detail===undefined?{}:{detail})});};
 const get=id=>{if(typeof texts[id]!=="string")throw Error("Missing input "+id);return texts[id];};
 const J=id=>JSON.parse(get(id));
 const canon=v=>JSON.stringify(v&&typeof v==="object"?(Array.isArray(v)?v.map(x=>JSON.parse(canon(x))):Object.fromEntries(Object.keys(v).sort().map(k=>[k,JSON.parse(canon(v[k]))]))):v);
 const eq=(a,b)=>canon(a)===canon(b);
 const pin=(s,p)=>{const h=hashText(s);return ["bytes","sha256","git_blob"].every(k=>h[k]===p[k]);};
 const p=inputs.prefix,contract=J("contract"),binding=J("binding"),manifest=J("core-manifest");
 const code=get("role/controller"),oldcode=get("baseline/prepare_next_history_gate.py"),delta=J("program-delta");
 const tree=J("current-tree"),baseTree=J("baseline-tree"),leaves=Object.fromEntries(tree.tree.map(x=>[x.path,x])),baseLeaves=Object.fromEntries(baseTree.tree.map(x=>[x.path,x]));
 const scope=J("extra/scope.json"),project=J("role/project_closure"),union=J("role/complete_provider_union"),base=J("role/base126_provider_union");
 const roles=contract.roles;
 function localText(path){
  const role=Object.keys(roles).find(k=>roles[k].path===p+"/"+path);
  if(role)return get("role/"+role);
  return get("extra/"+path);
 }
 chk("identity","current source commit",J("current-git-commit").sha===inputs.source);
 chk("identity","actual source parent",eq(J("current-git-commit").parents.map(x=>x.sha),[inputs.data]));
 chk("identity","actual source tree",J("current-git-commit").tree.sha===binding.source_tree);
 chk("identity","bound commit sole source parent",eq(J("binding-git-commit").parents.map(x=>x.sha),[inputs.source]));
 chk("identity","bound source identity",contract.reviewed_commit===inputs.source&&binding.source_commit===inputs.source&&contract.source_identity_binding_pending===false);
 chk("identity","source subtree actual",tree.sha===binding.source_subtree&&tree.truncated===false);
 chk("identity","baseline subtree actual",baseTree.sha===manifest.baseline.subtree&&baseTree.truncated===false);
 chk("identity","bound readiness",J("bound-readiness").actual_source_commit===inputs.source&&J("bound-readiness").activation_ready===false);
 chk("identity","source manifest pin",pin(get("core-manifest"),binding.source_manifest));
 chk("identity","81 current roles",Object.keys(roles).length===81&&eq(roles,binding.roles));
 for(const [name,r]of Object.entries(roles)){
  const body=get("role/"+name),leaf=leaves[r.path.slice(p.length+1)];
  chk("roles",name+" whole bytes",pin(body,r));
  chk("roles",name+" actual Git leaf",leaf&&leaf.type==="blob"&&leaf.mode==="100644"&&leaf.sha===r.git_blob&&leaf.size===r.bytes);
 }
 const ip=jsonAssignment(code,"INPUT_PINS"),controls=jsonAssignment(code,"CONTROL_FILES"),execs=jsonAssignment(code,"EXECUTABLE_INPUT_FILES");
 chk("inputs","78 exact input pins",Object.keys(ip).length===78&&eq(ip,binding.inputs));
 for(const [name,r]of Object.entries(ip))chk("inputs",name+" current bytes",pin(localText(name),r));
 chk("inputs","96 controls and87 executable paths",controls.length===96&&execs.length===87&&new Set(controls).size===96&&new Set(execs).size===87);
 for(const name of [...new Set([...controls,...execs])])chk("inputs",name+" actual path exists",leaves[name]?.type==="blob"&&leaves[name]?.mode==="100644");
 chk("inputs","current AUTHOR_CHECKS is present",controls.includes("AUTHOR_CHECKS.json")&&leaves["AUTHOR_CHECKS.json"]?.type==="blob");
 const forward=(before,after,frames,label)=>{
  let cur=before;
  for(let i=0;i<frames.length;i++){
   const f=frames[i],n=cur.split(f.before).length-1;
   chk("delta",label+" forward occurrence "+i,n===f.count,{expected:f.count,actual:n});
   cur=cur.split(f.before).join(f.after);
  }
  chk("delta",label+" full forward",cur===after);
  cur=after;
  for(let i=frames.length-1;i>=0;i--){
   const f=frames[i],positions=f.after_positions;
   if(Array.isArray(positions)){
    chk("delta",label+" inverse exact positions "+i,positions.length===f.count&&positions.every(x=>cur.slice(x,x+f.after.length)===f.after));
    for(const x of [...positions].sort((a,b)=>b-a))cur=cur.slice(0,x)+f.before+cur.slice(x+f.after.length);
   }else{
    const n=cur.split(f.after).length-1;
    chk("delta",label+" inverse occurrence "+i,n===f.count,{expected:f.count,actual:n});
    cur=cur.split(f.after).join(f.before);
   }
  }
  chk("delta",label+" full inverse",cur===before);
 };
 forward(oldcode,code,delta.controller.frames,"controller");
 forward(get("baseline/restore_received_native119_three.py"),get("role/received_fourth_four_three_restorer"),delta.new_restorer.frames,"new restorer");
 forward(get("baseline/git_origin_cache.py"),get("role/origin_cache_adapter"),delta.reader.frames,"cache reader");
 chk("delta","45 controller43 restorer2 reader frames",delta.controller.frames.length===45&&delta.new_restorer.frames.length===43&&delta.reader.frames.length===2);
 for(const [k,a,b]of[
 ["controller",oldcode,code],
 ["new_restorer",get("baseline/restore_received_native119_three.py"),get("role/received_fourth_four_three_restorer")],
 ["reader",get("baseline/git_origin_cache.py"),get("role/origin_cache_adapter")]
 ])chk("delta",k+" full before after hashes",pin(a,delta[k].before)&&pin(b,delta[k].after));
 chk("delta","workflow before after exact",get("baseline/research-serotine95-next-history.yml.txt")===delta.workflow.before_text&&get("role/workflow")===delta.workflow.after_text&&pin(delta.workflow.after_text,delta.workflow.after));
 const tb=topBlocks(code),ob=topBlocks(oldcode),mt=methods(code),om=methods(oldcode);
 chk("literal","28 callable names",eq(Object.keys(tb),Object.keys(ob))&&Object.keys(tb).length===28);
 chk("literal","five exact changed callable blocks",eq(Object.keys(tb).filter(k=>tb[k]!==ob[k]),["load_scope","bind_control_review","preflight","prepare","NativeGate"]));
 chk("literal","seven exact native methods",eq(Object.keys(mt),Object.keys(om))&&Object.keys(mt).length===7);
 chk("literal","only init execute native methods changed",eq(Object.keys(mt).filter(k=>mt[k]!==om[k]),["__init__","execute"]));
 for(const k of ["sources","objects","require_integrity","direct_dependencies","stage"])chk("literal","NativeGate."+k,mt[k]===om[k]);
 chk("literal","strict5290 stage",pin(mt.stage,binding.strict_stage_pin));
 chk("literal","strict flags budgets",code.includes('FLAGS=["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"]')&&code.includes("CAP=8*1024**3")&&code.includes("BUDGET=1200"));
 chk("literal","source review adapter whole literal",get("role/source_review_contract")===get("baseline/source_review_contract.py"));
 for(const [name,r]of Object.entries(roles)){
  const rel=r.path.slice(p.length+1),old=baseLeaves[rel];
  if(old&&old.sha===r.git_blob)chk("literal","inherited actual role "+name,leaves[rel]?.sha===old.sha&&leaves[rel]?.size===old.size);
 }
 const modules=jsonAssignment(code,"EXPECTED_MODULES"),endpoints=jsonAssignment(code,"EXPECTED_ENDPOINTS");
 chk("scope","fixed3/9/9/129",scope.new_module_count===3&&scope.new_endpoint_count===9&&scope.new_native_stages===9&&scope.old_module_count===129&&scope.provider_union_count===129);
 chk("scope","exact current targets",eq(scope.targets.map(x=>x.module),modules)&&eq(scope.targets.flatMap(x=>x.endpoints),endpoints));
 chk("scope","target descriptor SHA",hashText(canon(scope.targets)).sha256===contract.target_descriptor_sha256&&code.includes('TARGET_DESCRIPTOR_SHA="'+contract.target_descriptor_sha256+'"'));
 chk("scope","unarmed five fields",scope.status==="PREPARED_CURRENT_CONTROLS_PENDING"&&["source_commit","activation_base","root_control_review","independent_control_review"].every(k=>scope[k]===null));
 const freeze=[...code.match(/^FREEZE_FIELDS[^\n]+/m)[0].matchAll(/"([^"]+)"/g)].map(m=>m[1]);
 chk("scope","five freeze fields exact",eq(freeze,contract.freeze_fields));
 chk("scope","two distinct controls required",eq(contract.controls_required,["root","independent"])&&contract.distinct_reviewer_strings_required===true&&tb.preflight.includes('assert len(reviewers)==len(set(reviewers))==2'));
 chk("scope","no baseline rebuild",["old_builds","old_replays","new_tool_builds","new_trace_files","new_ledger_entries","receiver_original_requests_in_this_gate"].every(k=>scope[k]===0));
 chk("scope","three received import only",scope.received_fourth_four_three_restoration_binding_pending===false&&scope.pending129_dependencies.length===0&&scope.portable_provider_ready_count===129);
 chk("scope","current review schema/status",contract.required_report_schema==="p196-next-three-upper-fourth-control-review-v1"&&contract.required_status==="CONTROL_SOURCE_PASS_NATIVE_PENDING"&&tb.bind_control_review.includes(contract.required_report_schema));
 chk("scope","historical controls explicitly qualified",J("extra/INHERITANCE.json").inherited_documents_qualification.includes("No prior control approves this cohort."));
 chk("scope","historical INTAKE and minimal closure literal leaves",["INTAKE.json","minimal-dependency-closure.json"].every(k=>baseLeaves[k]?.sha===leaves[k]?.sha));
 chk("scope","current SOURCE_INTAKE exact target count",J("extra/SOURCE_INTAKE.json").targets?.length===3);
 chk("union","129 rows exact",union.providers.length===129&&union.order.length===129&&union.provider_count===129&&union.source_object_files===258);
 chk("union","126 complete rows literal",eq(union.providers.slice(0,126),base.providers)&&eq(union.order.slice(0,126),base.order));
 chk("union","three append exact order",eq(union.order.slice(126),J("role/received_fourth_four_three_restoration_plan").module_order));
 chk("union","unique full order",new Set(union.order).size===129&&eq(union.order,union.providers.map(r=>r.module)));
 chk("union","new target exclusion",modules.every(m=>!union.order.includes(m)));
 const projection=union.providers.map(r=>Object.fromEntries(["module","imports","source","object","restoration","accepted_key","acceptance_kind"].map(k=>[k,r[k]])));
 chk("graph","seven-field129 project projection",eq(project.old_modules,projection));
 chk("graph","new target rows exact",eq(project.new_modules,scope.targets.map(t=>({module:t.module,imports:t.imports,endpoints:t.endpoints}))));
 const order=project.project_order,edges=project.project_edges,all=[...union.providers,...scope.targets],by=Object.fromEntries(all.map(r=>[r.module,r]));
 chk("graph","132 nodes",order.length===132&&new Set(order).size===132&&eq(order,[...union.order,...modules]));
 chk("graph","253 edges",Object.values(edges).reduce((s,x)=>s+x.length,0)===253&&Object.keys(edges).length===132);
 for(const m of order){
  const exact=by[m].imports.filter(x=>x.startsWith("P196."));
  chk("graph",m+" exact direct edges",eq(edges[m],exact));
  chk("graph",m+" topological",exact.every(x=>order.includes(x)&&order.indexOf(x)<order.indexOf(m)));
 }
 const cache=J("role/origin_cache_manifest"),oldcache=J("baseline/GIT_ORIGIN_CACHE_MANIFEST.json"),key=e=>e.original_commit+":"+e.original_path;
 const cby=Object.fromEntries(cache.entries.map(e=>[key(e),e]));
 chk("cache","577/142/51 counts",cache.entries.length===577&&Object.keys(cache.original_api_commits).length===142&&cache.entries.filter(e=>e.content_kind==="opaque_binary").length===51);
 for(const e of oldcache.entries){
  const expected={...e,cache_path:e.cache_path.replace(oldcache.cache_prefix,cache.cache_prefix)};
  chk("cache","literal inherited address "+key(e),eq(cby[key(e)],expected));
 }
 for(const [id,r]of Object.entries(oldcache.original_api_commits))chk("cache","literal original API record "+id,eq(cache.original_api_commits[id],r));
 for(const e of cache.entries){
  const loc=e.cache_path.slice(p.length+1),leaf=leaves[loc];
  chk("cache","actual cached leaf "+key(e),leaf?.type==="blob"&&leaf.mode==="100644"&&leaf.sha===e.expected.git_blob_sha1&&leaf.size===e.expected.bytes);
 }
 chk("cache","cache prefix adapter agrees",cache.cache_prefix===p+"/origin-cache"&&get("role/origin_cache_adapter").includes('CACHE_PREFIX = "'+cache.cache_prefix+'"'));
 const cb=J("role/origin_cache_binding");
 chk("cache","reader binding schema/status",cb.schema==="p196-git-origin-cache-binding-v1"&&cb.status==="ACTUAL_DATA_SNAPSHOT_BOUND"&&get("role/origin_cache_adapter").includes('"ACTUAL_DATA_SNAPSHOT_BOUND"'));
 chk("cache","reader count literal",get("role/origin_cache_adapter").includes("ADDRESS_COUNT, ORIGIN_COUNT, OPAQUE_COUNT = 577, 142, 51"));
 chk("cache","actual cache subtree",leaves["origin-cache"]?.sha===cb.snapshot_cache_tree&&binding.actual_cache_tree===cb.snapshot_cache_tree);
 const oldKeys=new Set(oldcache.entries.map(key)),added=cache.entries.filter(e=>!oldKeys.has(key(e)));
 chk("cache","exact35 added addresses",added.length===35&&added.filter(e=>e.content_kind==="opaque_binary").length===3);
 for(const e of added){
  const commit=J("origin-commit/"+e.original_commit);
  chk("origin",key(e)+" actual root",commit.tree.sha===e.original_root_tree&&eq(commit,cache.original_api_commits[e.original_commit]));
  let parent=commit.tree.sha,parts=[];
  for(const step of e.original_path_chain){
   const raw=J("origin-tree/"+step.parent_tree_sha),found=raw.tree.find(r=>r.path===step.path);
   parts.push(step.path);
   chk("origin",key(e)+" actual path "+parts.join("/"),raw.sha===parent&&found&&found.sha===step.sha&&found.type===step.type&&found.mode===step.mode&&(step.type!=="blob"||found.size===e.expected.bytes));
   parent=step.sha;
  }
  chk("origin",key(e)+" complete path",parts.join("/")===e.original_path&&parent===e.expected.git_blob_sha1);
 }
 const grafts=J("role/original_graft_bindings").grafts;
 chk("physical","111 original destinations",grafts.length===111);
 for(const r of grafts)chk("physical",r.path+" actual retained destination",leaves[r.path]?.sha===r.git_blob&&leaves[r.path]?.size===r.bytes&&baseLeaves[r.path]?.sha===r.git_blob);
 chk("physical","original members whole tree literal",leaves["original-members"]?.sha===baseLeaves["original-members"]?.sha);
 chk("physical","original92 archive whole blob literal",leaves["original92-actual-evidence.tar.gz"]?.sha===baseLeaves["original92-actual-evidence.tar.gz"]?.sha);
 return {schema:"p196-r134-current-runtime-checks-v1",checks_passed:rows.filter(r=>r.pass).length,checks_failed:rows.filter(r=>!r.pass).length,checks:rows};
}


function reviewInterfaces(inputs,hashText){
 const rows=[],texts=inputs.texts,chk=(id,pass,detail)=>rows.push({group:"interfaces",id,pass:!!pass,...(detail===undefined?{}:{detail})});
 const get=id=>{if(typeof texts[id]!=="string")throw Error("Missing "+id);return texts[id];},J=id=>JSON.parse(get(id));
 const norm=v=>Array.isArray(v)?v.map(norm):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,norm(v[k])])):v;
 const eq=(a,b)=>JSON.stringify(norm(a))===JSON.stringify(norm(b)),pair=r=>({bytes:r.bytes,sha256:r.sha256});
 const pin=(s,p)=>{const q=hashText(s);return ["bytes","sha256","git_blob"].every(k=>q[k]===p[k]);};
 const prefix=inputs.prefix,scope=J("extra/scope.json"),contract=J("contract"),binding=J("binding"),code=get("role/controller");
 const rolePath=Object.fromEntries(Object.entries(contract.roles).map(([k,r])=>[r.path.slice(prefix.length+1),k]));
 const local=p=>get(rolePath[p]?"role/"+rolePath[p]:"extra/"+p);
 const inventory=J("role/full_type_inventory"),allow=J("role/source_review_schema_allowlist"),adapter=get("role/source_review_contract");
 chk("allowlist exact adapter schema",allow.schema==="p196-next-three-source-review-schema-allowlist-v1"&&adapter.includes('"'+allow.schema+'"'));
 chk("current schema only",eq(allow.allowed,["p196-independent-source-api-review-v1"]));
 const inventoryOrder=inventory.modules.map(x=>x.module);
 chk("inventory3/9 exact",inventory.new_module_count===3&&inventory.new_endpoint_count===9&&eq(inventoryOrder,scope.targets.map(t=>t.module)));
 for(let i=0;i<scope.targets.length;i++){
  const t=scope.targets[i],src=local(t.source_path.slice(prefix.length+1)),audit=local(t.audit_path.slice(prefix.length+1));
  const review=J("origin/"+i+"/genuine"),copy=local(t.original_source_review.local_file),iv=inventory.modules[i];
  chk(t.module+" exact original source/audit",src===get("origin/"+i+"/source")&&audit===get("origin/"+i+"/audit"));
  chk(t.module+" exact genuine copy",copy===get("origin/"+i+"/genuine")&&pin(copy,t.original_source_review));
  chk(t.module+" current genuine status",review.schema==="p196-independent-source-api-review-v1"&&review.status==="SOURCE_API_PASS_NATIVE_PENDING"&&review.checks_failed===0&&review.native_acceptance===false);
  chk(t.module+" source original identity",review.source.commit===t.source_origin_commit&&review.source.path===t.source_origin_path&&pin(src,review.source));
  chk(t.module+" audit original identity",review.audit.commit===t.audit_origin_commit&&review.audit.path===t.audit_origin_path&&pin(audit,review.audit));
  chk(t.module+" strict source aliases",["source_origin","source_origin_commit","source_commit"].every(k=>review[k]===undefined||review[k]===t.source_origin_commit)&&["source_path","source_origin_path"].every(k=>review[k]===undefined||review[k]===t.source_origin_path));
  chk(t.module+" strict audit aliases",["audit_origin","audit_origin_commit","audit_commit"].every(k=>review[k]===undefined||review[k]===t.audit_origin_commit)&&["audit_path","audit_origin_path"].every(k=>review[k]===undefined||review[k]===t.audit_origin_path));
  chk(t.module+" numeric full endpoint count",Number.isInteger(review.explicit_imported_types)&&review.explicit_imported_types===t.endpoints.length&&t.explicit_imported_types===t.endpoints.length);
  chk(t.module+" exact snapshot",review.reviewed_commit===t.review_snapshot_commit&&allow.reviewed_snapshot_commit_per_module[t.module]===t.review_snapshot_commit);
  chk(t.module+" exact complete source imports",eq([...src.matchAll(/^import\s+([^\n]+)$/gm)].map(m=>m[1].trim()),t.imports));
  chk(t.module+" audit import",audit.startsWith("import "+t.module+"\n"));
  const maps=["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types"];
  for(const m of maps)chk(t.module+" "+m,eq(review[m],iv[m])&&eq(Object.keys(iv[m]).sort(),[...t.endpoints].sort()));
  chk(t.module+" callers map",eq(review.argument_order,t.argument_order)&&eq(review.explicit_argument_counts,t.explicit_argument_counts)&&eq(iv.argument_order,t.argument_order)&&eq(iv.explicit_argument_counts,t.explicit_argument_counts));
  const examples=[...audit.matchAll(/^example\b/gm)].map(m=>{const end=audit.indexOf(":= by",m.index);return audit.slice(m.index+"example".length,end);});
  chk(t.module+" full audit example count",examples.length===t.endpoints.length);
  for(let j=0;j<t.endpoints.length;j++){
   const ep=t.endpoints[j],short=ep.slice(t.module.length+1),m=new RegExp("^theorem\\s+"+short+"(?=\\s|\\()","m").exec(src);
   const start=m?m.index+m[0].length:-1,end=start<0?-1:src.indexOf(":= by",start),raw=start<0?"":src.slice(start,end);
   chk(ep+" complete raw source type",raw===iv.raw_public_types[ep]&&raw.trim()===iv.full_public_types[ep]);
   chk(ep+" complete raw expanded audit type",examples[j]===iv.raw_expanded_types[ep]&&examples[j]?.trim()===iv.full_expanded_types[ep]&&raw===examples[j]);
   const call=new RegExp("\\bexact\\s+"+ep.replace(/\./g,"\\.")+"\\s+([^\\n]+)").exec(audit),args=call?call[1].trim().split(/\s+/):[];
   chk(ep+" exact argument order/count",eq(args,t.argument_order[ep])&&args.length===t.explicit_argument_counts[ep]);
  }
  const sourcePrints=[...src.matchAll(/^#print axioms ([^\n]+)$/gm)].map(m=>m[1].trim()),auditPrints=[...audit.matchAll(/^#print axioms ([^\n]+)$/gm)].map(m=>m[1].trim());
  chk(t.module+" source and audit axiom prints",eq(sourcePrints,t.endpoints)&&eq(auditPrints,t.endpoints));
 }
 const plan=J("role/received_fourth_four_three_restoration_plan"),group=plan.groups[0],ca=J("role/received_fourth_four_case_523475"),descriptor=J("received-descriptor"),batch=J("received-batch"),result=J("accepted-result"),admission=J("admission");
 const base=J("role/base126_provider_union"),union=J("role/complete_provider_union"),by=Object.fromEntries(union.providers.map(r=>[r.module,r]));
 chk("base126 selected exact",base.providers.length===126&&base.provider_count===126&&base.source_object_files===252);
 chk("new restoration exact boundary",plan.provider_count_before===126&&plan.provider_count_after===129&&plan.extra_provider_count===3&&plan.source_object_files_before===252&&plan.source_object_files_added===6&&plan.source_object_files_after===258);
 chk("new restoration current metadata schemas",plan.schema==="p196-next3-received-fourth-four-three-restoration-plan-v1"&&plan.status==="VERIFIED_RECEIVED_MEMBERS"&&descriptor.schema==="p196-verified-original-modules-receiving-v2"&&descriptor.status==="VERIFIED");
 chk("one group3 providers24 members",plan.groups.length===1&&ca.providers.length===3&&ca.selected_member_count===24&&group.selected_member_count===24&&descriptor.selected_member_count===24);
 chk("current descriptor exact whole pin",pin(get("received-descriptor"),group.descriptor_origin)&&eq(group.descriptor_origin,scope.received_fourth_four_three_descriptor)&&eq(group.descriptor_origin,binding.received_descriptor));
 chk("current case exact whole pin",pin(get("role/received_fourth_four_case_523475"),group.case_pin)&&eq(group.case_origin,descriptor.case_origin));
 chk("carrier and receiver exact",eq(group.carrier,descriptor.carrier)&&eq(group.receiver_identity,descriptor.receiver)&&eq(group.module_order,descriptor.module_order)&&eq(plan.module_order,descriptor.module_order));
 chk("original tuple exact",eq(group.original,ca.original)&&eq(descriptor.original,ca.original)&&ca.original.run_id===52347558013&&ca.original.job_id===161906491973&&ca.original.run_attempt===1&&ca.original.artifact_id===18072411689);
 chk("historical source and126 context",ca.original_source_packet_commit==="2dc1e3ec7c55a3762ea6aab81410166caedf3325"&&descriptor.original_source_packet_commit===ca.original_source_packet_commit&&ca.original_old_module_count===126&&descriptor.historical_context_provider_count===126&&group.historical_context_provider_count===126);
 chk("original complete object map",eq(descriptor.expected_old_objects,ca.expected_old_objects)&&eq(result.complete_expected_old_objects,ca.expected_old_objects));
 chk("original accepted3/7/9 qualification",result.status==="TRANSCRIPT_VALID_FULL_NATIVE_RESULT"&&result.checks_failed===0&&result.accepted_module_count===3&&result.accepted_endpoint_count===7&&result.native_stage_count===9&&result.retained_provider_count===126);
 chk("original partition full",eq(descriptor.original_partition,ca.original_partition)&&ca.original_partition.accepted.length===3&&["failed","incomplete_unaccepted","unattempted"].every(k=>ca.original_partition[k].length===0));
 chk("nine stage receipts",descriptor.original_stage_receipts===9&&ca.providers.reduce((n,x)=>n+x.saved_stage_records.length,0)===9);
 chk("historical controls distinct current then",J("historical-control/0").reviewer!==J("historical-control/1").reviewer&&[0,1].every(i=>J("historical-control/"+i).reviewed_commit===ca.original_source_packet_commit));
 chk("old reviewers not current approval",ca.original_source_packet_commit!==inputs.source&&J("extra/INHERITANCE.json").inherited_documents_qualification.includes("historical"));
 const available=Object.fromEntries(base.providers.map(r=>[r.module,r]));
 let maxObject=0,memberBytes=hashText(get("received-descriptor")).bytes;
 for(const [key,r]of Object.entries(group.carrier.members)){
  memberBytes+=r.bytes;if(key.endsWith("/object"))maxObject=Math.max(maxObject,r.bytes);
  chk("received member "+key+" portable authority",r.commit===group.carrier.commit&&r.path===ca.output_prefix+"/members/"+r.original_member&&/^[0-9a-f]{40}$/.test(r.git_blob));
  chk("received member "+key+" fixed cap",r.bytes>0&&r.bytes<=(key.endsWith("/object")?plan.limits.max_object_bytes:plan.limits.max_metadata_bytes));
 }
 chk("member count and aggregate cap",Object.keys(group.carrier.members).length===24&&memberBytes===plan.measured_selected_and_descriptor_bytes&&memberBytes<=plan.limits.max_total_bytes);
 chk("exact maximum object cap",maxObject===2942704&&plan.measured_largest_object_bytes===maxObject&&plan.limits.max_object_bytes===maxObject&&plan.limits.max_total_bytes===16777216);
 for(let i=0;i<ca.providers.length;i++){
  const pr=ca.providers[i],row=by[pr.module],out=descriptor.providers[pr.module],accepted=pr.accepted_record;
  chk(pr.module+" accepted exact row",row.restoration==="received_fourth_four_three"&&row.accepted_key===null&&row.acceptance_kind==="ORIGINAL_STANDALONE_ACCEPTANCE_RECEIVED_GIT"&&eq(out.imports,row.imports)&&eq(out.source,pair(row.source))&&eq(out.object,pair(row.object)));
  chk(pr.module+" no canonical key invention",accepted.canonical_replay_key===null&&accepted.ledger_written===false&&accepted.canonical_verifier_invoked===false&&accepted.trace===null&&descriptor.canonical_keys[pr.module]===null);
  chk(pr.module+" accepted full types",eq(descriptor.full_public_types[pr.module],pr.full_type)&&eq(pr.full_type.endpoints,pr.endpoints)&&accepted.explicit_imported_types===pr.endpoints.length);
  chk(pr.module+" current direct dependencies",pr.imports.every(dep=>available[dep]&&["source","object"].every(k=>eq(pr.direct_dependency_pins[dep][k],pair(available[dep][k])))));
  chk(pr.module+" accepted source object",accepted.source_sha256===out.source.sha256&&accepted.source_bytes===out.source.bytes&&eq(accepted.object,out.object)&&eq(pr.imports,row.imports));
  for(let j=0;j<3;j++){
   const stage=pr.saved_stage_records[j],kind=["compile","replay","audit"][j],a=accepted.stage_receipts[j],name=String(i+1).padStart(2,"0")+"-"+kind;
   const serialized=JSON.stringify(norm(stage),null,2)+"\n",h=hashText(serialized),member=group.carrier.members[pr.module+"/"+kind+"_receipt"];
   chk(pr.module+" "+kind+" exact original receipt serialization",a.name===name&&a.sha256===h.sha256&&member.sha256===h.sha256&&member.bytes===h.bytes&&member.git_blob===h.git_blob);
   chk(pr.module+" "+kind+" original PASS constraints",stage.kind===kind&&stage.module===pr.module&&stage.status==="PASS"&&stage.returncode===0&&stage.failure===null&&!stage.warning_seen&&!stage.timed_out&&!stage.interrupted);
   chk(pr.module+" "+kind+" complete saved result record",eq(stage,Object.fromEntries(Object.entries(result.stages.find(x=>x.name===name)||{}).filter(([k])=>k!=="name"))));
   chk(pr.module+" "+kind+" actual object preserved",eq(stage.object_hashes_after[pr.module],out.object)&&(kind==="compile"?stage.object_hashes_before[pr.module]===null:eq(stage.object_hashes_before[pr.module],out.object)));
  }
  available[pr.module]=row;
 }
 chk("all129 available after append",Object.keys(available).length===129&&eq(Object.keys(available),union.order));
 chk("no new restoration proof/transport actions",["original_endpoint_requests","accepted_proof_replays","native_processes","canonical_keys_created","trace_files_created","ref_mutations"].every(k=>plan[k]===0)&&plan.production_intake_performed_by_this_preparation===false);
 const restorer=get("role/received_fourth_four_three_restorer");
 for(const literal of [
  'require(not set(MODULES).intersection(by), "Selected received provider already present")',
  'require(all(complete_by[module] == row for module, row in by.items()), "No base126 row substitution")',
  'descriptor["original_stage_receipts"] == 3 * len(modules)',
  'output = validator.validate_original_members(case, members)',
  'require(dep in available, "Selected dependency not yet restored")',
  'require(pair_pin(pins(path.read_bytes())) == available[dep][role], "Actual imported dependency bytes")',
  'write_new(path, raw)',
  'path.chmod(0o444)',
  'len(restored) == 3 and selected_members == 24',
  '"provider_count": 129',
  '"source_object_files": 6',
  '"VERIFIED_RECEIVED_FOURTH_FOUR_THREE_DATA_ONLY"'
 ])chk("restorer guard "+literal,restorer.includes(literal));
 chk("literal validator exact",hashText(get("role/received_original_validator")).bytes===14690&&hashText(get("role/received_original_validator")).git_blob==="a8167954ca8451bdab4cc1f75341918e0f822349");
 chk("restorer has no transport or process interface",!/^\s*(?:from|import)\s+(?:requests|urllib|subprocess)\b/m.test(restorer)&&!/\b(?:Popen|urlopen|os\.system)\s*\(/.test(restorer));
 chk("prepare old126 snapshot preserved",code.includes("old126_snapshot=canonical_json(old)")&&code.includes("canonical_json({m:old[m] for m in EXPECTED_UNION126_MODULES})==old126_snapshot"));
 chk("prepare result6 appended258 total",code.includes('f4_result["source_object_files"]==6')&&code.includes('len(old)*2==258')&&code.includes('"source_object_files":258'));
 chk("execute original receipt status exact",code.includes('f4_result["status"]=="VERIFIED_RECEIVED_FOURTH_FOUR_THREE_DATA_ONLY"'));
 const cb=J("role/origin_cache_binding"),data=J("data-git-commit");
 chk("actual DATA identity",data.sha===inputs.data&&data.tree.sha===cb.snapshot_tree&&eq(data,cb.snapshot_actual_metadata));
 let tree=data.tree.sha;
 for(const step of cb.snapshot_cache_path_chain){
  const node=J("data-tree/"+step.tree),found=node.tree.find(x=>x.path===step.path);
  chk("actual DATA cache path "+step.path,node.sha===tree&&found?.sha===step.sha&&found?.type===step.type&&found?.mode===step.mode);
  tree=step.sha;
 }
 chk("actual DATA cache final",tree===cb.snapshot_cache_tree&&tree===binding.actual_cache_tree);
 chk("manifest self origin current DATA",cb.manifest_origin.commit===inputs.data&&cb.manifest_origin.path===prefix+"/GIT_ORIGIN_CACHE_MANIFEST.json"&&pin(get("role/origin_cache_manifest"),cb.manifest_origin));
 return {schema:"p196-r134-current-runtime-interfaces-v1",checks_passed:rows.filter(r=>r.pass).length,checks_failed:rows.filter(r=>!r.pass).length,checks:rows};
}


function reviewAuthorPublication(inputs,hashText){
 const rows=[],ck=(id,pass)=>rows.push({id,pass:!!pass}),J=id=>JSON.parse(inputs.texts[id]);
 const c=J("contract"),b=J("binding"),core=J("current-tree"),final=J("author-final-tree");
 const by=Object.fromEntries(final.tree.map(r=>[r.path,r])),old=Object.fromEntries(core.tree.map(r=>[r.path,r]));
 const ar=J("author/AUTHOR_REPORT.json"),receipt=J("author/PUBLICATION_READBACK.json");
 ck("author final actual identity",J("author-final-commit").sha===inputs.author_final&&J("author-final-commit").tree.sha===inputs.author_tree);
 ck("author final parent",J("author-final-commit").parents.length===1&&J("author-final-commit").parents[0].sha===inputs.author_commit);
 ck("author parent binding",J("author-commit").parents.length===1&&J("author-commit").parents[0].sha===inputs.binding);
 ck("author current source binding",ar.source_commit===inputs.source&&ar.binding_commit===inputs.binding&&receipt.source_commit===inputs.source&&receipt.binding_commit===inputs.binding);
 ck("author exact contract literal",inputs.texts["author/contract"]===inputs.texts.contract);
 ck("author exact readiness literal",inputs.texts["author/readiness"]===inputs.texts["bound-readiness"]);
 ck("author3393 separate current evidence",ar.current_checks.passed===3393&&ar.current_checks.failed===0&&receipt.returned_reproduction.checks_passed===3393&&receipt.returned_reproduction.checks_failed===0&&receipt.returned_reproduction.complete_result_equal===true);
 ck("author final metadata complete",final.truncated===false&&final.sha==="971db67d51e35cadb4ebfa1d87df1385ace9c4d5");
 for(const [role,r]of Object.entries(c.roles)){
  const leaf=by[r.path.slice(inputs.prefix.length+1)];
  ck("literal final role "+role,leaf?.type==="blob"&&leaf.sha===r.git_blob&&leaf.size===r.bytes);
 }
 for(const name of jsonAssignment(inputs.texts["role/controller"],"EXECUTABLE_INPUT_FILES"))ck("literal final executable "+name,by[name]?.sha===old[name]?.sha&&by[name]?.size===old[name]?.size);
 ck("scope remains exact unarmed",by["scope.json"]?.sha===old["scope.json"]?.sha);
 ck("cache and original asset trees unchanged",["origin-cache","original-members","original92-actual-evidence.tar.gz"].every(p=>by[p]?.sha===old[p]?.sha));
 const changes=final.tree.filter(r=>r.type==="blob"&&old[r.path]&&r.sha!==old[r.path].sha).map(r=>r.path);
 ck("all final changes documentary",changes.every(p=>p.startsWith("author_checks/")||p==="AUTHOR_CHECKS.json"||p==="CONTROL_REVIEW_CONTRACT.json"||p==="READINESS.json"||p==="binding/ACTUAL_SOURCE_BINDING.json"));
 ck("no existing file deleted",core.tree.filter(r=>r.type==="blob").every(r=>by[r.path]?.type==="blob"));
 return {schema:"p196-r134-current-author-publication-binding-v1",checks_passed:rows.filter(r=>r.pass).length,checks_failed:rows.filter(r=>!r.pass).length,checks:rows};
}


function validateControlReport(report,contract,hashText,reportText){
 const rows=[],check=(id,pass)=>rows.push({id,pass:!!pass});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 check("current schema",report.schema===contract.required_report_schema);
 check("current status",report.status===contract.required_status);
 check("current immutable source",report.reviewed_commit===contract.reviewed_commit);
 for(const k of ["new_module_count","new_endpoint_count","old_module_count","new_native_stages","legacy_module_count","legacy_graft_count","target_descriptor_sha256"])check(k,report[k]===contract[k]);
 for(const [k,v]of Object.entries(contract.required_literals))check(k,eq(report[k],v));
 for(const k of contract.required_positive_fields)check(k,typeof report[k]==="number"&&report[k]>0);
 for(const k of contract.required_nonempty_fields)check(k,typeof report[k]==="string"&&report[k].trim().length>0);
 for(const [role,pin]of Object.entries(contract.roles))check("role "+role,eq(report[role],pin));
 check("runtime reviewer distinct from author",report.reviewer_agent!=="/root/native117_retry");
 check("current runtime author disclosed",report.operational_source_author==="/root/native117_retry");
 check("prior mathematical authorship disclosed",report.reviewer_participation.prior_mathematical_authorship.includes("P196.Actual196NongrowthAdjacency.TenThirteenThreeNineObstruction"));
 check("no false native acceptance",report.native_acceptance===false&&report.native_processes===0);
 return {schema:"p196-r134-current-control-report-contract-v1",checks_passed:rows.filter(r=>r.pass).length,checks_failed:rows.filter(r=>!r.pass).length,checks:rows};
}

module.exports={reviewCurrent,reviewInterfaces,reviewAuthorPublication,validateControlReport};
