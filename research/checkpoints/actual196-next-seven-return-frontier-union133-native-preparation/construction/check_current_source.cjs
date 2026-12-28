"use strict";
module.exports=function checkCurrentSource(input,H){
  const checks=[];const C=(name,pass)=>checks.push({name,pass:!!pass});
  const canonical=x=>JSON.stringify(x,(_,v)=>v&&typeof v==="object"&&!Array.isArray(v)?Object.fromEntries(Object.keys(v).sort().map(k=>[k,v[k]])):v);
  const eq=(a,b)=>canonical(a)===canonical(b),J=p=>JSON.parse(input.files[p]),files=input.files,base=input.baselineFiles;
  const pin=p=>H(files[p]),pick=(x,ks)=>Object.fromEntries(ks.map(k=>[k,x[k]]));
  function inversePair(label,before,after,frames){
    let forward=before;for(const f of frames){C(label+" forward occurrence "+f.id,forward.split(f.before).length-1===f.count);forward=forward.split(f.before).join(f.after);}
    C(label+" complete forward",forward===after);
    let inverse=after;for(const f of frames.slice().reverse()){C(label+" inverse occurrence "+f.id,inverse.split(f.after).length-1===f.count);inverse=inverse.split(f.after).join(f.before);}
    C(label+" complete inverse",inverse===before);
  }
  const scope=J("scope.json"),union=J("PROVIDER_UNION133.json"),oldUnion=JSON.parse(base["PROVIDER_UNION132.json"]),project=J("PROJECT_CLOSURE.json"),inventory=J("FULL_TYPE_INVENTORY.json"),allow=J("SOURCE_REVIEW_SCHEMA_ALLOWLIST.json"),plan=J("EXTRA_RECEIVED_ZERO_ARM_INCOMING_PLAN.json"),cache=J("GIT_ORIGIN_CACHE_MANIFEST.json"),oldCache=JSON.parse(base["GIT_ORIGIN_CACHE_MANIFEST.json"]);
  const zero="P196.Actual196NongrowthAdjacency.ZeroArmIncomingObstructions",targets=scope.targets;
  C("scope current fixed schema",scope.schema==="p196-next-seven-return-frontier-fixed-scope-v1");
  C("scope seven modules sixteen endpoints twenty-one stages",scope.new_module_count===7&&scope.new_endpoint_count===16&&scope.new_native_stages===21&&targets.length===7&&targets.flatMap(t=>t.endpoints).length===16);
  C("scope actual133 import-only providers",scope.old_module_count===133&&scope.provider_union_count===133&&scope.portable_provider_ready_count===133);
  C("scope unarmed",scope.status==="PREPARED_CURRENT_CONTROLS_PENDING"&&["source_commit","activation_base","root_control_review","independent_control_review"].every(k=>scope[k]===null));
  C("scope receiving complete",scope.received_zero_arm_incoming_restoration_binding_pending===false&&eq(scope.pending133_dependencies,[]));
  C("accepted zero-arm absent from targets",!targets.some(t=>t.module===zero));
  C("literal baseline132 provider rows",eq(union.providers.slice(0,132),oldUnion.providers)&&eq(union.order.slice(0,132),oldUnion.order));
  C("only zero-arm provider appended",union.providers.length===133&&union.order.length===133&&union.order[132]===zero&&union.providers[132].module===zero);
  C("actual133 union counts",union.provider_count===133&&union.ready_provider_count===133&&union.source_object_files===266&&union.ready_source_object_files===266);
  C("Root current custody admission declared",union.root_custody_admission_confirmed===true&&eq(union.custody_admission_origin,input.custody.admission_origin));
  C("actual source/object pair admitted",eq(pick(union.providers[132].source,["bytes","sha256","git_blob"]),pick(input.custody.descriptor.carrier.members[zero+"/source"],["bytes","sha256","git_blob"]))&&eq(union.providers[132].object,input.custody.descriptor.carrier.members[zero+"/object"]));
  C("new provider import-only standalone authority",union.providers[132].accepted_key===null&&union.providers[132].acceptance_kind==="ORIGINAL_STANDALONE_ACCEPTANCE_RECEIVED_GIT"&&union.providers[132].restoration==="received_zero_arm_incoming"&&union.providers[132].accepted_proof_replay_allowed===false);
  C("project exact counts",project.old_module_count===133&&project.new_module_count===7&&project.new_endpoint_count===16&&project.new_native_stages===21);
  C("project full seven-field old projection",eq(project.old_modules,union.providers.map(n=>pick(n,["module","imports","source","object","restoration","accepted_key","acceptance_kind"]))));
  C("project current target projection",eq(project.new_modules,targets.map(n=>pick(n,["module","imports","endpoints"]))));
  C("project full140-node order literal",eq(project.project_order,JSON.parse(base["PROJECT_CLOSURE.json"]).project_order)&&project.project_order.length===140);
  C("project274 edges literal",eq(project.project_edges,JSON.parse(base["PROJECT_CLOSURE.json"]).project_edges)&&Object.values(project.project_edges).reduce((n,x)=>n+x.length,0)===274);
  const seen=new Set();for(const n of project.old_modules.concat(project.new_modules)){C("topological exact imports "+n.module,eq(project.project_edges[n.module],n.imports.filter(x=>x.startsWith("P196.")))&&n.imports.filter(x=>x.startsWith("P196.")).every(d=>seen.has(d)));seen.add(n.module);}
  C("old/new disjoint complete graph",seen.size===140&&targets.every(t=>!union.order.includes(t.module)));
  C("full type inventory module order",eq(inventory.modules.map(t=>t.module),targets.map(t=>t.module))&&inventory.new_module_count===7&&inventory.new_endpoint_count===16);
  C("current source schema allowlist",allow.schema==="p196-next-seven-source-review-schema-allowlist-v1"&&eq(allow.allowed,["p196-independent-source-api-review-v1"]));
  for(const [index,t] of targets.entries()){
    const local=p=>p.slice(input.prefix.length+1),body=files[local(t.source_path)],audit=files[local(t.audit_path)],review=JSON.parse(files[t.original_source_review.local_file]),api=J("source-api/"+t.module.split(".").at(-1)+"/API_BINDINGS.json");
    C(t.module+" source complete pin",eq(H(body),{bytes:t.source_bytes,sha256:t.source_sha256,git_blob:t.source_git_blob}));
    C(t.module+" original audit complete pin",eq(H(audit),{bytes:t.audit_bytes,sha256:t.audit_sha256,git_blob:t.audit_git_blob}));
    C(t.module+" actual current review pin",eq(H(files[t.original_source_review.local_file]),pick(t.original_source_review,["bytes","sha256","git_blob"])));
    C(t.module+" selected genuine standard status",review.schema==="p196-independent-source-api-review-v1"&&review.status==="SOURCE_API_PASS_NATIVE_PENDING"&&review.checks_failed===0&&review.native_acceptance===false&&eq(review.blockers,[]));
    C(t.module+" current review snapshot",review.reviewed_commit===t.review_snapshot_commit&&allow.reviewed_snapshot_commit_per_module[t.module]===t.review_snapshot_commit);
    C(t.module+" exact reviewed endpoints",eq(review.endpoints,t.endpoints)&&review.module===t.module);
    C(t.module+" exact numeric imported type count",Number.isInteger(review.explicit_imported_types)&&review.explicit_imported_types===t.endpoints.length&&t.explicit_imported_types===t.endpoints.length);
    for(const role of ["source","audit"]){
      const aliases=role==="source"?["source_origin_commit","source_snapshot","source_origin"]:["audit_origin_commit","audit_snapshot","audit_origin"],values=aliases.filter(k=>k in review).map(k=>review[k]),entry=review[role];
      if("commit" in entry)values.push(entry.commit);
      C(t.module+" "+role+" strict actual origin aliases",values.length>0&&values.every(x=>x===t[role+"_origin_commit"]));
      C(t.module+" "+role+" strict actual path/size/hash",entry.path===t[role+"_origin_path"]&&entry.bytes===t[role+"_bytes"]&&entry.sha256===t[role+"_sha256"]);
      const blobs=["git_blob","git_blob_sha1"].filter(k=>k in entry).map(k=>entry[k]);C(t.module+" "+role+" all Git aliases",blobs.length>0&&blobs.every(x=>x===t[role+"_git_blob"]));
    }
    const pubs={};for(const m of body.matchAll(/^theorem ([A-Za-z0-9_]+)\b/gm)){const end=body.indexOf(":=",m.index+m[0].length);pubs[t.module+"."+m[1]]=body.slice(m.index+m[0].length,end);}
    const examples=[...audit.matchAll(/^example\b/gm)],expanded={};examples.forEach((m,i)=>{const end=audit.indexOf(":=",m.index+m[0].length);expanded[t.endpoints[i]]=audit.slice(m.index+m[0].length,end);});
    C(t.module+" exact complete public/example endpoint set",eq(Object.keys(pubs),t.endpoints)&&examples.length===t.endpoints.length);
    for(const ep of t.endpoints){
      C(ep+" exact raw source type",pubs[ep]===review.raw_public_types[ep]&&pubs[ep]===api.raw_public_types[ep]);
      C(ep+" exact raw imported type",expanded[ep]===review.raw_expanded_types[ep]&&expanded[ep]===api.raw_expanded_types[ep]);
      C(ep+" full source/imported type equality",pubs[ep].trim()===expanded[ep].trim()&&pubs[ep].trim()===review.full_public_types[ep]&&expanded[ep].trim()===review.full_expanded_types[ep]);
      C(ep+" inventory complete full types",inventory.modules[index].full_public_types[ep]===pubs[ep].trim()&&inventory.modules[index].full_expanded_types[ep]===expanded[ep].trim());
      const order=review.argument_order[ep];C(ep+" exact caller vector",eq(typeof order==="string"?order.split(/\s+/):order,t.argument_order[ep])&&review.explicit_argument_counts[ep]===t.explicit_argument_counts[ep]);
    }
    C(t.module+" imports literal",eq([...body.matchAll(/^import (.+)$/gm)].map(m=>m[1]),t.imports)&&eq([...audit.matchAll(/^import (.+)$/gm)].map(m=>m[1]),[t.module]));
    C(t.module+" compile/audit axiom commands complete",eq([...body.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),t.source_axiom_commands)&&eq([...audit.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),t.endpoints));
    C(t.module+" sequential audit slot",local(t.audit_path)==="sources/ImportedAudit"+(index+1)+".lean.txt");
  }
  const controller=files["prepare_next_history_gate.py"],restorer=files["restore_received_zero_arm_incoming.py"];
  const parseAssignment=(name)=>{const a=controller.indexOf(name+"="),open=controller[a+name.length+1],close=open==="["?"]":"}",b=controller.indexOf("\n"+close+"\n",a)+2;return JSON.parse(controller.slice(a+name.length+1,b));};
  const inputPins=parseAssignment("INPUT_PINS");C("current86 executable input pins",Object.keys(inputPins).length===86);
  for(const [p,v] of Object.entries(inputPins))C("input pin "+p,eq(pin(p),v));
  C("current expected seven modules",eq(parseAssignment("EXPECTED_MODULES"),targets.map(t=>t.module)));
  C("current expected16 endpoints",eq(parseAssignment("EXPECTED_ENDPOINTS"),targets.flatMap(t=>t.endpoints)));
  const descriptor=canonical(targets).replace(/[^\x00-\x7f]/g,c=>"\\u"+c.charCodeAt(0).toString(16).padStart(4,"0"));
  C("target descriptor current SHA",controller.includes('TARGET_DESCRIPTOR_SHA="'+H(descriptor).sha256+'"'));
  C("readiness literal true only current actual data",controller.includes("RECOVERY_INPUTS_READY=True")&&scope.origin_cache_snapshot_binding_pending===false);
  for(const list of ["CONTROL_FILES","EXECUTABLE_INPUT_FILES"]){const names=parseAssignment(list);C(list+" exists and unique",names.length===new Set(names).size&&names.every(p=>typeof files[p]==="string"));C(list+" no accepted target compilation copy",!names.includes("sources/ZeroArmIncomingObstructions.lean.txt"));C(list+" new received installer/plan/case",["PROVIDER_UNION133.json","restore_received_zero_arm_incoming.py","EXTRA_RECEIVED_ZERO_ARM_INCOMING_PLAN.json","received-zero-arm-incoming-groups/run-52385031878/CASE.json"].every(p=>names.includes(p)));}
  for(const [p,frames] of Object.entries(input.textFrames))inversePair(p,base[input.baselinePathFor[p]||p],files[p],frames);
  const defs=t=>{const ms=[...t.matchAll(/^(?:def [A-Za-z_]\w*\(|class [A-Za-z_]\w*:)/gm)];return Object.fromEntries(ms.map((m,i)=>[m[0],t.slice(m.index,i+1<ms.length?ms[i+1].index:t.length)]));};
  const oldDefs=defs(base["prepare_next_history_gate.py"]),newDefs=defs(controller);C("all28 controller declaration blocks",Object.keys(oldDefs).length===28&&eq(Object.keys(oldDefs),Object.keys(newDefs)));
  C("23 literal controller blocks",Object.keys(oldDefs).filter(k=>oldDefs[k]===newDefs[k]).length===23);
  const methods=t=>{const body=t.slice(t.indexOf("class NativeGate:"),t.indexOf("\ndef execute():")),ms=[...body.matchAll(/^    def [A-Za-z_]\w*\(/gm)];return Object.fromEntries(ms.map((m,i)=>[m[0],body.slice(m.index,i+1<ms.length?ms[i+1].index:body.length)]));};
  const om=methods(base["prepare_next_history_gate.py"]),nm=methods(controller);C("five of seven literal native methods",Object.keys(om).length===7&&Object.keys(om).filter(k=>om[k]===nm[k]).length===5);
  C("entire5290 strict stage literal",om["    def stage("]===nm["    def stage("]&&H(nm["    def stage("]).bytes===5290);
  C("complete14690 received validator literal",files["validate_received_originals.py"]===base["validate_received_originals.py"]&&pin("validate_received_originals.py").bytes===14690);
  for(const p of Object.keys(base).filter(p=>/^restore_.*\.py$/.test(p)))C("literal inherited restorer "+p,files[p]===base[p]);
  for(const literal of ['FLAGS=["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"]','CAP=8*1024**3','BUDGET=1200','ALLOWED={"propext","Classical.choice","Quot.sound"}','FREEZE_FIELDS={"status","source_commit","activation_base","root_control_review","independent_control_review"}'])C("literal protocol "+literal,controller.includes(literal)&&base["prepare_next_history_gate.py"].includes(literal));
  C("exact21 native stages and7 accepted targets",controller.includes("len(self.receipts)==21 and len(self.accepted)==7"));
  C("exact16 full imported types",controller.includes('"endpoint_count":16,"explicit_imported_types":16'));
  C("one process per stage",controller.includes('"strict_compilations":7,"official_same_object_replays":7,"native_processes":21'));
  C("accepted266 source/object files preserved",controller.includes('"old_source_object_files_unchanged":266'));
  const caseObject=J("received-zero-arm-incoming-groups/run-52385031878/CASE.json"),d=input.custody.descriptor;
  C("new CASE byte-literal received authority",eq(pin("received-zero-arm-incoming-groups/run-52385031878/CASE.json"),pick(d.case_origin,["bytes","sha256","git_blob"])));
  C("new CASE exact old132 object map",caseObject.original_old_module_count===132&&Object.keys(caseObject.expected_old_objects).length===132&&eq(d.expected_old_objects,caseObject.expected_old_objects));
  C("original partition retained",eq(d.original_partition,caseObject.original_partition)&&eq(plan.groups[0].original_partition,caseObject.original_partition));
  C("new plan exact schema/status",plan.schema==="p196-next-return-received-zero-arm-incoming-restoration-plan-v1"&&plan.status==="VERIFIED_RECEIVED_MEMBERS");
  C("new plan132 plus1 pair boundary",plan.provider_count_before===132&&plan.provider_count_after===133&&plan.source_object_files_before===264&&plan.source_object_files_added===2&&plan.source_object_files_after===266);
  C("new plan all three complete pins",eq(plan.base_union_pin,pin("PROVIDER_UNION132.json"))&&eq(plan.complete_union_pin,pin("PROVIDER_UNION133.json"))&&eq(plan.validator_pin,pin("validate_received_originals.py")));
  C("new plan exact one group10 members",plan.groups.length===1&&plan.groups[0].selected_member_count===10&&eq(plan.module_order,[zero]));
  C("new restorer three shared members preserved",restorer.includes("member_count = 3 + 7 * len(modules)"));
  C("new restorer three receipts per module preserved",restorer.includes('descriptor["original_stage_receipts"] == 3 * len(modules)'));
  C("new restorer exact1/10 completion",restorer.includes("len(restored) == 1 and selected_members == 10"));
  for(const k of ["original_endpoint_requests","accepted_proof_replays","native_processes","canonical_keys_created","trace_files_created","ref_mutations"])C("new installer zero "+k,plan[k]===0);
  C("new preparation no intake claim",plan.production_intake_performed_by_this_preparation===false);
  for(const e of oldCache.entries){const now=cache.entries.find(x=>x.original_commit===e.original_commit&&x.original_path===e.original_path);C("literal inherited cache address "+e.original_commit+":"+e.original_path,!!now&&eq({...now,cache_path:e.cache_path},e));}
  for(const [commit,data] of Object.entries(oldCache.original_api_commits))C("literal inherited original commit "+commit,eq(cache.original_api_commits[commit],data));
  C("cache exact unique addresses",cache.entries.length===new Set(cache.entries.map(e=>e.original_commit+":"+e.original_path)).size);
  C("cache every current prefix",cache.entries.every(e=>e.cache_path===input.prefix+"/origin-cache/"+e.original_commit+"/"+e.original_path));
  C("cache actual counts self-consistent",cache.scope.addresses===cache.entries.length&&cache.scope.original_commits===Object.keys(cache.original_api_commits).length&&cache.scope.opaque_binary_entries===cache.entries.filter(e=>e.content_kind==="opaque_binary").length);
  C("source/adapter/current schema aligned",files["source_review_contract.py"].includes(allow.schema)&&controller.includes(allow.schema));
  const cb=J("ORIGIN_CACHE_BINDING.json");C("cache adapter binding status aligned",cb.status==="ACTUAL_DATA_SNAPSHOT_BOUND"&&files["git_origin_cache.py"].includes('"ACTUAL_DATA_SNAPSHOT_BOUND"'));
  C("cache actual prefix aligned",cb.cache_prefix===input.prefix+"/origin-cache"&&files["git_origin_cache.py"].includes('CACHE_PREFIX = "'+cb.cache_prefix+'"'));
  C("cache actual DATA origin binding",cb.snapshot_commit===input.data.commit&&cb.snapshot_tree===input.data.tree&&cb.manifest_origin.commit===input.data.commit&&eq(pick(cb.manifest_origin,["bytes","sha256","git_blob"]),pin("GIT_ORIGIN_CACHE_MANIFEST.json")));
  const rc=J("CONTROL_REVIEW_CONTRACT.json");C("current control fixed schema",rc.required_report_schema==="p196-next-seven-return-frontier-control-review-v1"&&controller.includes(rc.required_report_schema));
  C("current controls seven/sixteen/21/133",rc.new_module_count===7&&rc.new_endpoint_count===16&&rc.new_native_stages===21&&rc.old_module_count===133);
  C("current author excluded from controls",rc.excluded_runtime_author_agent==="/root/verification_access"&&rc.distinct_reviewer_strings_required===true);
  C("current89 complete control roles",Object.keys(rc.roles).length===89&&Object.values(rc.roles).every(r=>eq(pick(r,["bytes","sha256","git_blob"]),pin(r.path.slice(input.prefix.length+1)))));
  for(const key of ["base132_restoration_preserved","received_zero_arm_incoming_ready","accepted_zero_arm_incoming_import_only"])C("required current control claim "+key,rc.required_literals[key]===true&&controller.includes('review["'+key+'"] is True'));
  const failed=checks.filter(c=>!c.pass);return{schema:"p196-next-seven-return-frontier-author-source-checks-v1",status:failed.length?"FAIL":"PASS",checks_passed:checks.length-failed.length,checks_failed:failed.length,checks,failed};
};
