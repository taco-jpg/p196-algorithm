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
  const scope=J("scope.json"),union=J("PROVIDER_UNION138.json"),oldUnion=JSON.parse(base["PROVIDER_UNION133.json"]),project=J("PROJECT_CLOSURE.json"),inventory=J("FULL_TYPE_INVENTORY.json"),allow=J("SOURCE_REVIEW_SCHEMA_ALLOWLIST.json"),plan=J("EXTRA_RECEIVED_RETURN_FRONTIER_FIVE_PLAN.json"),cache=J("GIT_ORIGIN_CACHE_MANIFEST.json"),oldCache=JSON.parse(base["GIT_ORIGIN_CACHE_MANIFEST.json"]);
  const acceptedModules=["ZeroArmHighSecondChainObstruction","OneFiveTwelveNineIncoming","TenThirteenEightReturnObstruction","TenThirteenSixteenReturnFrontier","TenThirteenSevenFourthSeventeenLowerBound"].map(n=>"P196.Actual196NongrowthAdjacency."+n),targets=scope.targets;
  C("scope current fixed schema",scope.schema==="p196-next-two-return-frontier-fixed-scope-v1");
  C("scope fixed two modules three endpoints six stages",scope.new_module_count===2&&scope.new_endpoint_count===3&&scope.new_native_stages===6&&targets.length===2&&targets.flatMap(t=>t.endpoints).length===3);
  C("scope actual138 import-only providers",scope.old_module_count===138&&scope.provider_union_count===138&&scope.portable_provider_ready_count===138);
  C("scope unarmed",scope.status==="PREPARED_CURRENT_CONTROLS_PENDING"&&["source_commit","activation_base","root_control_review","independent_control_review"].every(k=>scope[k]===null));
  C("scope receiving complete",scope.received_return_frontier_five_restoration_binding_pending===false&&eq(scope.pending138_dependencies,[]));
  C("accepted five absent from targets",targets.every(t=>!acceptedModules.includes(t.module)));
  C("literal baseline133 provider rows",eq(union.providers.slice(0,133),oldUnion.providers)&&eq(union.order.slice(0,133),oldUnion.order));
  C("only accepted five providers appended",union.providers.length===138&&eq(union.order.slice(133),acceptedModules)&&eq(union.providers.slice(133).map(p=>p.module),acceptedModules));
  C("actual138 union counts",union.provider_count===138&&union.ready_provider_count===138&&union.source_object_files===276&&union.ready_source_object_files===276);
  C("Root current custody admission declared",union.root_custody_admission_confirmed===true&&eq(union.custody_admission_origin,input.custody.admission_origin));
  for(const [index,module] of acceptedModules.entries()){
    const row=union.providers[133+index],member=input.custody.descriptor.carrier.members;
    C(module+" actual source/object pair admitted",eq(pick(row.source,["bytes","sha256","git_blob"]),pick(member[module+"/source"],["bytes","sha256","git_blob"]))&&eq(row.object,member[module+"/object"]));
    C(module+" import-only standalone authority",row.accepted_key===null&&row.acceptance_kind==="ORIGINAL_STANDALONE_ACCEPTANCE_RECEIVED_GIT"&&row.restoration==="received_return_frontier_five"&&row.accepted_proof_replay_allowed===false);
    C(module+" original acceptance record exact",eq(row.acceptance.record,input.custody.descriptor.accepted_records[index]));
  }
  C("project exact counts",project.old_module_count===138&&project.new_module_count===2&&project.new_endpoint_count===3&&project.new_native_stages===6);
  C("project full seven-field old projection",eq(project.old_modules,union.providers.map(n=>pick(n,["module","imports","source","object","restoration","accepted_key","acceptance_kind"]))));
  C("project current target projection",eq(project.new_modules,targets.map(n=>pick(n,["module","imports","endpoints"]))));
  C("project full140-node order literal",eq(project.project_order,JSON.parse(base["PROJECT_CLOSURE.json"]).project_order)&&project.project_order.length===140);
  C("project274 edges literal",eq(project.project_edges,JSON.parse(base["PROJECT_CLOSURE.json"]).project_edges)&&Object.values(project.project_edges).reduce((n,x)=>n+x.length,0)===274);
  const seen=new Set();for(const n of project.old_modules.concat(project.new_modules)){C("topological exact imports "+n.module,eq(project.project_edges[n.module],n.imports.filter(x=>x.startsWith("P196.")))&&n.imports.filter(x=>x.startsWith("P196.")).every(d=>seen.has(d)));seen.add(n.module);}
  C("old/new disjoint complete graph",seen.size===140&&targets.every(t=>!union.order.includes(t.module)));
  C("full type inventory module order",eq(inventory.modules.map(t=>t.module),targets.map(t=>t.module))&&inventory.new_module_count===2&&inventory.new_endpoint_count===3);
  C("current source schema allowlist",allow.schema==="p196-next-two-source-review-schema-allowlist-v1"&&eq(allow.allowed,["p196-independent-source-api-review-v1"]));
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
  const controller=files["prepare_next_history_gate.py"],restorer=files["restore_received_return_frontier_five.py"];
  const parseAssignment=(name)=>{const a=controller.indexOf(name+"="),open=controller[a+name.length+1],close=open==="["?"]":"}",b=controller.indexOf("\n"+close+"\n",a)+2;return JSON.parse(controller.slice(a+name.length+1,b));};
  const inputPins=parseAssignment("INPUT_PINS");C("current90 executable input pins",Object.keys(inputPins).length===90);
  for(const [p,v] of Object.entries(inputPins))C("input pin "+p,eq(pin(p),v));
  C("current expected two modules",eq(parseAssignment("EXPECTED_MODULES"),targets.map(t=>t.module)));
  C("current expected three endpoints",eq(parseAssignment("EXPECTED_ENDPOINTS"),targets.flatMap(t=>t.endpoints)));
  const descriptor=canonical(targets).replace(/[^\x00-\x7f]/g,c=>"\\u"+c.charCodeAt(0).toString(16).padStart(4,"0"));
  C("target descriptor current SHA",controller.includes('TARGET_DESCRIPTOR_SHA="'+H(descriptor).sha256+'"'));
  C("readiness literal true only current actual data",controller.includes("RECOVERY_INPUTS_READY=True")&&scope.origin_cache_snapshot_binding_pending===false);
  for(const list of ["CONTROL_FILES","EXECUTABLE_INPUT_FILES"]){const names=parseAssignment(list);C(list+" exists and unique",names.length===new Set(names).size&&names.every(p=>typeof files[p]==="string"));C(list+" no accepted target compilation copy",acceptedModules.every(module=>!names.includes("sources/"+module.split(".").at(-1)+".lean.txt")));C(list+" new received installer/plan/case",["PROVIDER_UNION138.json","restore_received_return_frontier_five.py","EXTRA_RECEIVED_RETURN_FRONTIER_FIVE_PLAN.json","received-return-frontier-five-groups/run-52400079200/CASE.json"].every(p=>names.includes(p)));}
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
  C("exact six native stages and two accepted targets",controller.includes("len(self.receipts)==6 and len(self.accepted)==2"));
  C("exact three full imported types",controller.includes('"endpoint_count":3,"explicit_imported_types":3'));
  C("one process per stage",controller.includes('"strict_compilations":2,"official_same_object_replays":2,"native_processes":6'));
  C("accepted276 source/object files preserved",controller.includes('"old_source_object_files_unchanged":276'));
  const caseObject=J("received-return-frontier-five-groups/run-52400079200/CASE.json"),d=input.custody.descriptor;
  C("new CASE byte-literal received authority",eq(pin("received-return-frontier-five-groups/run-52400079200/CASE.json"),pick(d.case_origin,["bytes","sha256","git_blob"])));
  C("new CASE exact historical133 object map",caseObject.original_old_module_count===133&&Object.keys(caseObject.expected_old_objects).length===133&&eq(d.expected_old_objects,caseObject.expected_old_objects));
  C("original partition retained",eq(d.original_partition,caseObject.original_partition)&&eq(plan.groups[0].original_partition,caseObject.original_partition));
  C("new plan exact schema/status",plan.schema==="p196-next-return-received-return-frontier-five-restoration-plan-v1"&&plan.status==="VERIFIED_RECEIVED_MEMBERS");
  C("new plan133 plus5 pair boundary",plan.provider_count_before===133&&plan.provider_count_after===138&&plan.source_object_files_before===266&&plan.source_object_files_added===10&&plan.source_object_files_after===276);
  C("new plan all three complete pins",eq(plan.base_union_pin,pin("PROVIDER_UNION133.json"))&&eq(plan.complete_union_pin,pin("PROVIDER_UNION138.json"))&&eq(plan.validator_pin,pin("validate_received_originals.py")));
  C("new plan exact one group38 members",plan.groups.length===1&&plan.groups[0].selected_member_count===38&&eq(plan.module_order,acceptedModules));
  C("new restorer three shared members preserved",restorer.includes("member_count = 3 + 7 * len(modules)"));
  C("new restorer three receipts per module preserved",restorer.includes('descriptor["original_stage_receipts"] == 3 * len(modules)'));
  C("new restorer exact5/38 completion",restorer.includes("len(restored) == 5 and selected_members == 38"));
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
  const rc=J("CONTROL_REVIEW_CONTRACT.json");C("current control fixed schema",rc.required_report_schema==="p196-next-two-return-frontier-control-review-v1"&&controller.includes(rc.required_report_schema));
  C("current controls two/three/six/138",rc.new_module_count===2&&rc.new_endpoint_count===3&&rc.new_native_stages===6&&rc.old_module_count===138);
  C("current author excluded from controls",rc.excluded_runtime_author_agent==="/root/verification_access"&&rc.distinct_reviewer_strings_required===true);
  C("current93 complete control roles",Object.keys(rc.roles).length===93&&Object.values(rc.roles).every(r=>eq(pick(r,["bytes","sha256","git_blob"]),pin(r.path.slice(input.prefix.length+1)))));
  for(const key of ["base133_restoration_preserved","received_return_frontier_five_ready","accepted_return_frontier_five_import_only"])C("required current control claim "+key,rc.required_literals[key]===true&&controller.includes('review["'+key+'"] is True'));

  C("fixed seven-to-two chronological partition",eq(input.formalResult.verified_accepted_modules,acceptedModules)&&input.formalResult.accepted_module_count===5&&input.formalResult.accepted_endpoint_count===13);
  C("actual custody matches saved derived acceptance",eq(d.accepted_records,input.formalResult.accepted));
  C("actual selected five receipt and member counts",d.selected_member_count===38&&d.original_stage_receipts===15&&eq(d.module_order,acceptedModules));
  C("prepared and received CASE body literal",files["received-return-frontier-five-groups/run-52400079200/CASE.json"]===input.custody.case_text);
  for(const [index,p]of caseObject.providers.entries()){
    C(p.module+" complete direct import set",eq(Object.keys(p.direct_dependency_pins).sort(),p.imports.slice().sort()));
    for(const dep of p.imports){
      const prior=union.providers.find(row=>row.module===dep);
      C(p.module+" exact source/object dependency "+dep,!!prior&&union.order.indexOf(dep)<133+index&&["source","object"].every(role=>eq(p.direct_dependency_pins[dep][role],pick(prior[role],["bytes","sha256"]))));
    }
    C(p.module+" three original PASS stages",p.accepted_record.stage_receipts.length===3&&p.accepted_record.stage_receipts.every(x=>x.status==="PASS"));
  }
  C("new restorer actual immutable pins",restorer.includes("PLAN_PIN = "+JSON.stringify(pin("EXTRA_RECEIVED_RETURN_FRONTIER_FIVE_PLAN.json")))&&restorer.includes("COMPLETE_UNION_PIN = "+JSON.stringify(pin("PROVIDER_UNION138.json"))));
  C("metadata fixed 1MiB cap holds for new unions/CASE/descriptor",pin("PROVIDER_UNION138.json").bytes<=1048576&&pin("received-return-frontier-five-groups/run-52400079200/CASE.json").bytes<=1048576&&input.custody.descriptor_origin.bytes<=1048576);
  C("data-only measured byte caps",plan.limits.max_object_bytes===Math.max(...caseObject.providers.map(p=>p.object.bytes))&&plan.limits.max_metadata_bytes===1048576&&plan.limits.max_total_bytes===16777216&&plan.measured_selected_and_descriptor_bytes<=plan.limits.max_total_bytes);
  C("cache641 plus42 actual addresses",oldCache.entries.length===641&&cache.entries.length===683&&cache.entries.filter(e=>e.content_kind==="opaque_binary").length===60);
  const readerCounts=files["git_origin_cache.py"].match(/ADDRESS_COUNT, ORIGIN_COUNT, OPAQUE_COUNT = (\d+), (\d+), (\d+)/);
  C("cache reader exact dynamic counts",!!readerCounts&&Number(readerCounts[1])===cache.entries.length&&Number(readerCounts[2])===Object.keys(cache.original_api_commits).length&&Number(readerCounts[3])===60);
  for(const proof of input.newCacheProofs){
    const o=proof.origin,e=cache.entries.find(e=>e.original_commit===o.commit&&e.original_path===o.path);
    C("new cache exact leaf "+o.commit+":"+o.path,!!e&&e.original_root_tree===proof.commit.tree.sha&&eq(e.original_path_chain,proof.original_path_chain)&&eq(e.original_leaf,proof.original_leaf)&&e.expected.bytes===o.bytes&&e.expected.git_blob_sha1===o.git_blob&&e.expected.sha256===o.sha256);
    C("new cache content boundary "+o.commit+":"+o.path,proof.content_kind==="opaque_binary"?proof.body===undefined&&e.snapshot_author_payload_reads===0:typeof proof.body==="string"&&eq(H(proof.body),pick(o,["bytes","sha256","git_blob"])));
  }
  C("all42 new actual cache records bound",input.newCacheProofs.length===42);
  C("current role-name mapping matches controller",Object.entries(rc.roles).every(([name,r])=>controller.includes('"'+name+'": "'+r.path.slice(input.prefix.length+1)+'"')));
  C("data-only current controls remain pending",rc.reviewed_commit===null&&rc.source_identity_binding_pending===true&&rc.current_approval===false);
  C("received candidate objects not falsely accepted",targets.every(t=>!d.module_order.includes(t.module))&&scope.source_api_review==="SOURCE_API_PASS_NATIVE_PENDING");

  const failed=checks.filter(c=>!c.pass);return{schema:"p196-next-two-return-frontier-author-source-checks-v1",status:failed.length?"FAIL":"PASS",checks_passed:checks.length-failed.length,checks_failed:failed.length,checks,failed};
};
