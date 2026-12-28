"use strict";
function verify(T,E,V,H) {
 const checks=[], ck=(name,ok)=>checks.push({name,pass:!!ok}), J=n=>JSON.parse(T[n]);
 const canon=x=>Array.isArray(x)?x.map(canon):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])])):x;
 const eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b));
 const pins={};for(const e of E){pins[e.key]=H(T[e.key]);ck("complete reference:"+e.key,["bytes","sha256","git_blob"].every(k=>pins[e.key][k]===e[k]));}
 function pyjson(s,name){const marker=name+"=",start=s.indexOf(marker);if(start<0)throw Error("missing constant "+name);let i=start+marker.length;while(/\s/.test(s[i]))i++;const first=i;let depth=0,str=false,esc=false;for(;i<s.length;i++){const c=s[i];if(str){if(esc)esc=false;else if(c==="\\")esc=true;else if(c==='"')str=false;}else if(c==='"')str=true;else if(c==="["||c==="{")depth++;else if(c==="]"||c==="}"){depth--;if(depth===0)return JSON.parse(s.slice(first,i+1));}}throw Error("unterminated constant "+name);}
 function positions(s,t){const out=[];for(let i=s.indexOf(t);i>=0;i=s.indexOf(t,i+t.length))out.push(i);return out;}
 function patchAt(s,a,b,pos){let out=s;for(let i=pos.length-1;i>=0;i--){const j=pos[i];if(out.slice(j,j+a.length)!==a)throw Error("frame position");out=out.slice(0,j)+b+out.slice(j+a.length);}return out;}
 function frames(label,before,after,spec){let x=before;const rec=[];for(let i=0;i<spec.frames.length;i++){const f=spec.frames[i],bp=f.before_positions||positions(x,f.before),ap=f.after_positions||bp.map((j,k)=>j+k*(f.after.length-f.before.length));ck(label+":frame-count:"+i,bp.length===f.count);x=patchAt(x,f.before,f.after,bp);rec.push({...f,bp,ap});}ck(label+":whole-forward",x===after);let y=after;for(let i=rec.length-1;i>=0;i--){const f=rec[i];y=patchAt(y,f.after,f.before,f.ap);}ck(label+":whole-reverse",y===before);ck(label+":actual-pins",eq(H(before),spec.before)&&eq(H(after),spec.after));}
 const scope=J("scope.json"), binding=J("bound:binding/ACTUAL_SOURCE_BINDING.json"), contract=J("bound:CONTROL_REVIEW_CONTRACT.json"), pd=J("PROGRAM_DELTA.json"), prefix=binding.source_prefix, controller=T["prepare_next_history_gate.py"], old=J("baseline_root_control");
 ck("actual core identity",binding.source_commit==="680ec6f12f32fdbf8a7ec686bd2576424bb1bc8f"&&binding.source_tree===V.core.tree.sha&&V.core.parents.length===1&&V.core.parents[0].sha==="27c58fa0044bc6cfe301321658445dc76b0442f0");
 ck("actual binding sole parent",V.binding.parents.length===1&&V.binding.parents[0].sha===binding.source_commit);
 ck("current contract identity",contract.required_report_schema==="p196-next-three-upper-fourth-control-review-v1"&&contract.reviewed_commit===binding.source_commit&&contract.source_identity_binding_pending===false);
 ck("exact three-nine-nine-129",scope.new_module_count===3&&scope.new_endpoint_count===9&&scope.new_native_stages===9&&scope.old_module_count===129&&scope.provider_union_count===129&&scope.portable_provider_ready_count===129);
 ck("inactive scope",scope.status==="PREPARED_CURRENT_CONTROLS_PENDING"&&scope.source_commit===null&&scope.activation_base===null&&scope.root_control_review===null&&scope.independent_control_review===null);
 ck("two distinct controls required",eq(contract.controls_required,["root","independent"])&&contract.distinct_reviewer_strings_required===true);
 ck("five freeze fields",eq(contract.freeze_fields,["status","source_commit","activation_base","root_control_review","independent_control_review"]));
 ck("zero old rebuild replay tool-build",scope.old_builds===0&&scope.old_replays===0&&scope.new_tool_builds===0&&scope.receiver_original_requests_in_this_gate===0);
 ck("all pending restoration flags closed",Object.entries(scope).filter(([k])=>k.endsWith("_pending")).every(([,v])=>v===false));
 frames("controller",T.baseline_controller,controller,pd.controller);frames("new-restorer",T.baseline_restorer,T["restore_received_fourth_four_three.py"],pd.new_restorer);frames("reader",T.baseline_reader,T["git_origin_cache.py"],pd.reader);
 ck("workflow current exact",T["research-serotine95-next-history.yml.txt"]===pd.workflow.after_text&&eq(H(pd.workflow.before_text),pd.workflow.before)&&eq(H(pd.workflow.after_text),pd.workflow.after));
 ck("strict stage5290 literal",pins.strict_stage.bytes===5290&&controller.includes(T.strict_stage)&&T.baseline_controller.includes(T.strict_stage));
 ck("source review helper literal",eq(pins.source_review_contract,{bytes:old.source_review_contract.bytes,sha256:old.source_review_contract.sha256,git_blob:old.source_review_contract.git_blob}));
 ck("ready flag true",controller.includes("RECOVERY_INPUTS_READY=True")&&!controller.includes("RECOVERY_INPUTS_READY=False"));
 const inputs=pyjson(controller,"INPUT_PINS"),controls=pyjson(controller,"CONTROL_FILES"),execfiles=pyjson(controller,"EXECUTABLE_INPUT_FILES");
 ck("78 actual input pins",Object.keys(inputs).length===78&&eq(inputs,binding.inputs));ck("96 control and87 executable paths",controls.length===96&&execfiles.length===87);
 for(const n of [...new Set([...controls,...execfiles])])ck("current required file:"+n,!!V.exists[n]);
 const leaves=new Map(V.requiredLeaves.map(x=>[x.path,x.leaf]));let inherited=0;
 for(const[role,p]of Object.entries(binding.roles)){const leaf=leaves.get(p.path);ck("actual role:"+role,leaf?.sha===p.git_blob&&leaf.size===p.bytes&&leaf.mode==="100644");const k=p.path.slice(prefix.length+1);if(pins[k])ck("whole changed role:"+role,["bytes","sha256","git_blob"].every(f=>pins[k][f]===p[f]));else if(role==="base126_provider_union")ck("literal base126 role",["bytes","sha256","git_blob"].every(f=>pins.baseline_union126[f]===p[f]));else{ck("inherited role:"+role,old[role]&&["bytes","sha256","git_blob"].every(f=>old[role][f]===p[f]));inherited++;}}
 ck("68 inherited roles",inherited===68);
 for(const[n,p]of Object.entries(inputs)){const leaf=leaves.get(prefix+"/"+n);ck("actual input:"+n,leaf?.sha===p.git_blob&&leaf.size===p.bytes);}
 const grafts=J("original_bindings").grafts;ck("111 physical destinations",grafts.length===111);
 for(const g of grafts){const leaf=leaves.get(prefix+"/"+g.path);ck("physical:"+g.path,leaf?.sha===g.git_blob&&leaf.size===g.bytes);}
 const u=J("PROVIDER_UNION129.json"),u0=J("baseline_union126"),d=J("received_descriptor"),batch=J("received_batch"),plan=J("EXTRA_RECEIVED_FOURTH_FOUR_THREE_PLAN.json"),authority=J("RECEIVED_FOURTH_FOUR_AUTHORITY.json"),admit=J("root_custody_admission");
 ck("literal126 provider rows",u.providers.length===129&&eq(u.providers.slice(0,126),u0.providers)&&eq(u.order.slice(0,126),u0.order));
 ck("actual append exactly3",eq(u.order.slice(126),d.module_order)&&eq(batch.module_order,d.module_order)&&u.ready_provider_count===129&&u.source_object_files===258&&u.ready_source_object_files===258);
 ck("admitted current custody",admit.status==="ADMITTED_EXISTING_ACCEPTED_OBJECTS"&&admit.admission.checks_failed===0&&admit.admission.checks_passed===86&&u.root_custody_admission_confirmed===true&&authority.root_custody_admission_confirmed===true);
 ck("actual receiver core",d.carrier.commit==="04fe056bace819cc43435360bbfc255c152f4f59"&&eq(authority.actual_carrier,d.carrier));
 ck("real descriptor plan binding",plan.groups.length===1&&plan.groups[0].descriptor_origin.commit==="50975b2eae963609629be784b25fc94c9139d2e5"&&eq(plan.groups[0].descriptor_origin,u.received_group_descriptor)&&eq(plan.groups[0].descriptor_origin,scope.received_fourth_four_three_descriptor));
 ck("literal CASE current acquisition",eq(J("received-fourth-four-groups/run-52347558013/CASE.json").original,d.original));
 ck("restoration exact six files",plan.provider_count_before===126&&plan.provider_count_after===129&&plan.extra_provider_count===3&&plan.source_object_files_before===252&&plan.source_object_files_added===6&&plan.source_object_files_after===258&&plan.groups[0].selected_member_count===24);
 ck("restoration limits",plan.limits.max_object_bytes===2942704&&plan.limits.max_metadata_bytes===1048576&&plan.limits.max_total_bytes===16777216);
 for(const p of u.providers.slice(126)){const q=d.providers[p.module];ck("received provider:"+p.module,!!q&&eq(p.imports,q.imports)&&["source","object"].every(role=>["bytes","sha256"].every(k=>p[role][k]===q[role][k]))&&p.accepted_key===null&&p.restoration==="received_fourth_four_three"&&p.acceptance_kind==="ORIGINAL_STANDALONE_ACCEPTANCE_RECEIVED_GIT");ck("received carrier:"+p.module,p.source.received_commit===d.carrier.commit&&p.object.commit===d.carrier.commit);}
 const graph=J("PROJECT_CLOSURE.json"),keys=["module","imports","source","object","restoration","accepted_key","acceptance_kind"];
 ck("exact complete project old projections",eq(graph.old_modules,u.providers.map(p=>Object.fromEntries(keys.map(k=>[k,p[k]])))));
 ck("exact project132 order",eq(graph.project_order,[...u.order,...scope.targets.map(t=>t.module)])&&graph.project_order.length===132);
 const nodes=[...graph.old_modules,...graph.new_modules],indices=new Map(graph.project_order.map((m,i)=>[m,i]));let edges=0;
 for(const p of nodes){const e=p.imports.filter(x=>x.startsWith("P196."));edges+=e.length;ck("exact dependency edges:"+p.module,eq(graph.project_edges[p.module],e)&&e.every(x=>indices.has(x)&&indices.get(x)<indices.get(p.module)));}
 ck("253 dependency edges",edges===253&&Object.keys(graph.project_edges).length===132);
 const full=J("FULL_TYPE_INVENTORY.json"),mods=pyjson(controller,"EXPECTED_MODULES"),eps=pyjson(controller,"EXPECTED_ENDPOINTS");
 ck("selected order and9 endpoints",eq(mods,scope.targets.map(t=>t.module))&&eq(eps,scope.targets.flatMap(t=>t.endpoints))&&eps.length===9&&full.new_module_count===3&&full.new_endpoint_count===9);
 const ascii=JSON.stringify(canon(scope.targets)).replace(/[\u007f-\uffff]/g,c=>"\\u"+c.charCodeAt(0).toString(16).padStart(4,"0"));
 ck("target descriptor canonical identity",H(ascii).sha256===binding.target_descriptor_sha256&&controller.includes('TARGET_DESCRIPTOR_SHA="'+binding.target_descriptor_sha256+'"'));
 for(let i=0;i<scope.targets.length;i++){const t=scope.targets[i],source=T[t.source_path.slice(prefix.length+1)],audit=T[t.audit_path.slice(prefix.length+1)],r=J(t.original_source_review.local_file),v=full.modules[i],sp=H(source),ap=H(audit);
  ck("current source/audit:"+t.module,sp.bytes===t.source_bytes&&sp.sha256===t.source_sha256&&sp.git_blob===t.source_git_blob&&ap.bytes===t.audit_bytes&&ap.sha256===t.audit_sha256&&ap.git_blob===t.audit_git_blob);
  ck("exact current genuine:"+t.module,["bytes","sha256","git_blob"].every(k=>pins[t.original_source_review.local_file][k]===t.original_source_review[k])&&r.status==="SOURCE_API_PASS_NATIVE_PENDING"&&r.checks_failed===0&&r.checks_passed>0&&r.native_acceptance===false);
  ck("genuine source origins:"+t.module,r.source_origin===t.source_origin_commit&&r.audit_origin===t.audit_origin_commit);
  ck("numeric imported count:"+t.module,typeof t.explicit_imported_types==="number"&&t.explicit_imported_types===[3,5,1][i]&&r.explicit_imported_types===t.explicit_imported_types);
  ck("complete endpoint order:"+t.module,eq(t.endpoints,r.endpoints)&&eq(v.endpoints,r.endpoints)&&eq(t.argument_order,r.argument_order)&&eq(t.explicit_argument_counts,r.explicit_argument_counts));
  for(const k of["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types"])ck("complete map:"+t.module+":"+k,eq(v[k],r[k])&&Object.keys(r[k]).length===t.endpoints.length);
  ck("literal direct imports:"+t.module,eq(source.split("\n").filter(l=>l.startsWith("import ")).map(l=>l.slice(7).trim()),t.imports)&&eq(graph.new_modules[i].imports,t.imports));
 }
 const cm=J("GIT_ORIGIN_CACHE_MANIFEST.json"),bc=J("baseline_cache"),cb=J("ORIGIN_CACHE_BINDING.json"),ak=e=>e.original_commit+":"+e.original_path,by=new Map(cm.entries.map(e=>[ak(e),e]));
 ck("cache exact577/142/51",cm.entries.length===577&&by.size===577&&Object.keys(cm.original_api_commits).length===142&&cm.entries.filter(e=>e.content_kind==="opaque_binary").length===51);
 ck("actual cache and snapshot identity",cb.snapshot_commit===V.core.parents[0].sha&&cb.snapshot_cache_tree===V.cache.sha&&cb.address_count===577&&cb.original_api_commit_count===142&&cb.opaque_member_count===51);
 for(const e of bc.entries){const n=by.get(ak(e)),copy={...e,cache_path:cm.cache_prefix+e.cache_path.slice(bc.cache_prefix.length)};ck("literal historical cache:"+ak(e),!!n&&eq(n,copy));}
 for(const[k,v]of Object.entries(bc.original_api_commits))ck("literal historical origin:"+k,eq(cm.original_api_commits[k],v));
 const added=cm.entries.filter(e=>!bc.entries.some(z=>ak(z)===ak(e)));ck("35 new cache addresses",added.length===35&&added.filter(e=>e.content_kind==="opaque_binary").length===3&&added.filter(e=>e.content_kind==="opaque_binary").every(e=>e.snapshot_author_payload_reads===0));
 const leavesCache=new Map(V.cache.tree.filter(x=>x.type==="blob").map(x=>[x.path,x]));
 for(const e of cm.entries){const path=e.cache_path.slice(cm.cache_prefix.length+1),leaf=leavesCache.get(path);ck("actual cached leaf:"+ak(e),leaf?.sha===e.expected.git_blob_sha1&&leaf.size===e.expected.bytes&&leaf.mode===e.expected.mode);}
 ck("cache prefix coupled",T["git_origin_cache.py"].includes(cm.cache_prefix)&&T["git_origin_cache.py"].includes("ADDRESS_COUNT, ORIGIN_COUNT, OPAQUE_COUNT = 577, 142, 51"));
 ck("historical instructions are qualified",J("INHERITANCE.json").inherited_documents_qualification.includes("Only the current CORE_MANIFEST"));
 return {schema:"p196-root95-upper-fourth-current-control-checks-v1",status:checks.every(x=>x.pass)?"PASS":"FAIL",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,reference_count:E.length,reference_bytes:E.reduce((n,e)=>n+e.bytes,0),inherited_roles:inherited,cache_addresses:cm.entries.length,project_nodes:graph.project_order.length,project_edges:edges};
}
module.exports={verify};
