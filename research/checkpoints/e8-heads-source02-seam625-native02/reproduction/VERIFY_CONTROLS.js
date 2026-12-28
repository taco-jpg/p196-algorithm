function verifyHeadsNative02(v,H,G){
 const checks=[];const same=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b));
 const C=(name,pass,detail=null)=>checks.push({name,pass:!!pass,detail});
 const pin=(name,text,want)=>C(name,same(G.textPin(text),want),{actual:G.textPin(text),expected:want});
 const x=v.generator_inputs,d=v.derived,o=JSON.parse(d.outer),old=JSON.parse(x.baseline_outer),fp=JSON.parse(x.frozen_plan),ad=JSON.parse(x.actual_admission),fr=JSON.parse(x.freeze),ia=JSON.parse(x.input_admission),ip=JSON.parse(x.input_plan),req=JSON.parse(x.required102),parts=JSON.parse(x.parts),pack=JSON.parse(x.pack_receipt),api=v.API;
 const parser=eval("("+v.parser+")");
 const regenerated=eval("("+v.generator+")")(x,H,G);C("full deterministic generation",same(regenerated,d));
 for(const role of["wrapper","packer","assembler","transport","workflow"]){
  const before=x["baseline_"+role],after=d[role],gs=d.groups[role];let s=before;
  for(const g of gs){const poss=[];let z=0;while((z=s.indexOf(g.before,z))>=0){poss.push(z);z+=g.before.length;}
   C(role+" forward "+g.name,same(poss,g.offsets_utf16)&&poss.length===g.occurrences&&g.before!==g.after);
   s=s.split(g.before).join(g.after);
  }
  C(role+" complete forward bytes",s===after);pin(role+" selected full pin",after,d.pins[role]);
  for(const g of [...gs].reverse()){
   let delta=0;const afterOffsets=g.offsets_utf16.map(z=>{const r=z+delta;delta+=g.after.length-g.before.length;return r;});
   for(const z of afterOffsets)C(role+" reverse region "+g.name+"@"+z,s.slice(z,z+g.after.length)===g.after);
   for(const z of afterOffsets.reverse())s=s.slice(0,z)+g.before+s.slice(z+g.after.length);
  }
  C(role+" complete reverse bytes",s===before);
 }
 let jo=JSON.parse(x.baseline_outer);for(const g of d.groups.outer){const keys=g.path.split("."),leaf=keys.pop();let at=jo;for(const k of keys)at=at[k];C("outer before "+g.path,same(at[leaf],g.before));at[leaf]=g.after;}
 C("outer complete forward",same(jo,o));
 for(const g of [...d.groups.outer].reverse()){const keys=g.path.split("."),leaf=keys.pop();let at=jo;for(const k of keys)at=at[k];C("outer reverse "+g.path,same(at[leaf],g.after));if(g.before_exists)at[leaf]=g.before;else delete at[leaf];}
 C("outer complete reverse",same(jo,old));pin("outer complete bytes",d.outer,d.pins.outer);
 for(const c of api.controls){const before=c.role==="diagnostic"?v.diagnostic:x["baseline_"+c.role],after=c.role==="diagnostic"?v.diagnostic:d[c.role],aa=parser(before,G),bb=parser(after,G);
  C(c.role+" complete declaration count",aa.length===bb.length&&aa.length===c.definitions.length);
  for(let i=0;i<aa.length;i++){const a=aa[i],b=bb[i],r=c.definitions[i],label=c.role+"."+a.name+"@"+a.start_utf16;
   C(label+" exact before API",same(r.before,a));C(label+" exact after API",same(r.after,b));
   C(label+" exact header",a.header===b.header&&r.header_unchanged);
   C(label+" exact complete body status",r.definition_unchanged===(a.definition===b.definition));
   C(label+" signature containment",b.start_utf16<=b.header_end_utf16&&b.header_end_utf16<=b.end_utf16&&after.slice(b.start_utf16,b.header_end_utf16)===b.header);
  }
 }
 const tops=api.controls.flatMap(c=>c.definitions.filter(z=>z.indent===0).map(z=>({role:c.role,...z})));
 C("all65 public function signatures",tops.length===65&&tops.every(z=>z.header_unchanged));
 C("only four literal-bound bodies changed",same(tops.filter(z=>!z.definition_unchanged).map(z=>z.role+"."+z.name),["wrapper.common","wrapper.restore","wrapper.package","assembler.main"]));
 for(const helper of api.unchanged_complete_helpers){const text=v.helper_texts[helper.source.git_blob];pin("unchanged complete helper "+helper.source.git_blob,text,helper.source);C("helper declarations "+helper.source.git_blob,same(parser(text,G),helper.declarations));}
 C("executed current assembler byte exact",d.assembler===x.assembler);C("established b190 transport byte exact",d.transport===x.transport);
 const equalFields=["base_commit","compiler_sha256","checker_sha256","checker_source_commit","controller_sha256","utility_sha256"];
 for(const k of equalFields)C("unchanged proof authority "+k,o.proof[k]===old.proof[k]);
 C("all outer limits unchanged",same(o.limits,old.limits));C("runtime artifact unchanged",same(o.runtime_artifact,old.runtime_artifact));C("base transport unchanged",same(o.intake_transport.archive,old.intake_transport.archive));
 C("SOURCE02 target only",same(fp.target_order,o.proof.target_order)&&fp.target_order.length===1&&fp.target_order[0]===ad.source_module);
 C("exact endpoint cardinality",o.proof.target_count===1&&o.proof.endpoint_count===3&&same(o.proof.endpoint_counts,[3]));
 const target=fp.modules[fp.target_order[0]];
 C("target uncompiled",ad.compiled===false&&ad.native_acceptance===null&&ad.new_kernel_credit===0);
 C("source pin unchanged",same(G.textPin(v.source),ad.source)&&same(G.textPin(v.source),x.pins.source));
 C("source API full identity",same(v.source_API.source,x.pins.source));
 C("three endpoint names exact",same(target.endpoints,ad.public_endpoints.map(p=>p.endpoint))&&same(target.endpoints,v.source_API.printed_endpoints)&&target.endpoints.length===3);
 C("single direct accepted Seam import",same(target.imports,["P196.NeutralNineCap.EightBulkPhaseSevenLeftCropSeam"]));
 C("source imports exact",same(v.source_API.imports,v.source.split("\n").filter(s=>s.startsWith("import ")).map(s=>s.slice(7))));
 C("source options exact",same(target.options,v.source_API.options));
 for(const q of v.source_API.declarations){C("source declaration header "+q.name,v.source.slice(q.start_utf16,q.type_end_utf16)===q.header);C("source declaration body "+q.name,v.source.slice(q.start_utf16,q.end_utf16)===q.definition);}
 for(const q of api.source_contract.public_types)C("exact current public type "+q.name,v.source.slice(q.start_utf16,q.type_end_utf16)===q.type&&same(G.textPin(q.type),q.type_pin));
 C("source genuine reused exactly",same(v.source_genuine.source,x.pins.source)&&same(v.source_genuine.API,x.pins.source_API));
 C("same source pin in frozen module",target.sha256===x.pins.source.sha256&&target.bytes===x.pins.source.bytes);
 C("exact native source LOCAL metadata",o.proof.source_commit===fr.source_commit&&o.proof.source_tree===fr.source_tree&&fr.source_commit===ad.actual_local_source.source_commit&&fr.source_tree===ad.actual_local_source.source_tree);
 C("bundle prerequisite distinct from historical plan base",o.proof.base_commit===fr.bundle_base&&fr.bundle_base==="d788998ed6ac44d7ec5c3549ab48990e47ec417d"&&fp.base_commit==="8a4befbde3cb808e83ac470d0ae6cdf4e139331d"&&fr.parent_commit==="8e23fccf16d0e1326d8f7c7d0a2a8791f3c67d65");
 C("exact frozen plan",same(G.textPin(x.frozen_plan),ad.actual_source_plan)&&o.proof.plan_sha256===ad.actual_source_plan.sha256&&o.proof.plan_bytes===ad.actual_source_plan.bytes&&o.proof.plan_path===fr.source_plan.path);
 C("exact bundle binding",o.proof.source_bundle.sha256===ad.actual_source_bundle.sha256&&o.proof.source_bundle.bytes===ad.actual_source_bundle.bytes);
 C("actual map625",Object.keys(v.actual_map).length===625&&ia.actual.pairs===625);
 C("actual input contract",same(o.accepted_input,fp.native_input)&&same(o.accepted_input,{pairs:625,modules_sha256:ia.actual.map.sha256,intake_receipt_sha256:ia.actual.receipt.sha256,source_plan_sha256:ia.actual.plan.sha256}));
 pin("actual map full body",v.actual_map_text,ia.actual.map);pin("actual receipt full body",v.actual_receipt_text,ia.actual.receipt);
 C("receipt exact input",v.actual_receipt.pairs===625&&v.actual_receipt.modules_sha256===ia.actual.map.sha256&&v.actual_receipt.source_plan_sha256===ia.actual.plan.sha256);
 C("required102 cardinality",req.record_count===102&&Object.keys(req.records).length===102&&req.topological_order.length===102&&new Set(req.topological_order).size===102);
 const position=new Map(req.topological_order.map((n,i)=>[n,i]));
 for(const name of req.topological_order){const record=req.records[name];C("complete accepted record "+name,same(record,v.actual_map[name]));
  for(const dep of record.imports.filter(s=>s.startsWith("P196.")))C("dependency before consumer "+name+" <- "+dep,position.has(dep)&&position.get(dep)<position.get(name));
 }
 const closure=new Set();function visit(name){if(closure.has(name))return;const r=v.actual_map[name];if(!r)throw Error("missing actual import "+name);closure.add(name);for(const dep of r.imports.filter(s=>s.startsWith("P196.")))visit(dep);}
 for(const dep of target.imports)visit(dep);
 C("exact import DAG closure102",same([...closure].sort(),req.topological_order.slice().sort()));
 C("required metadata set equals frozen stage",same(req.topological_order.slice().sort(),fp.heads_source02_seam625_staging.accepted_dependency_names.slice().sort()));
 C("accepted targets excluded from new cohort",!fp.target_order.some(n=>n in v.actual_map));
 C("current10d matches input and result",fp.intake_sha256===x.pins.input_validator.sha256&&fp.required_result_intake.sha256===x.pins.input_validator.sha256&&ip.intake_sha256===x.pins.input_validator.sha256);
 for(const key of["intake_path","intake_sha256","utility_path","utility_sha256","legacy_intake_path","legacy_intake_sha256","runtime","limits"])C("input/current exact "+key,same(fp[key],ip[key]));
 C("original failed-master Seam status preserved",ip.status==="ORIGINAL_SEAM_PASSED_PREFIX_FROM_FAILED_NATIVE_BATCH_INPUT_PLAN"&&ip.transport_artifact.master_status==="failed"&&ip.transport_artifact.accepted_target_order.length===1);
 C("no pending imports/no same cohort",fp.scope.pending_external_source_dependencies.length===0&&fp.scope.same_cohort_imports.length===0);
 for(let i=0;i<465;i++)C("original evidence preserved "+i,same(fp.evidence[i],v.baseline_frozen_plan.evidence[i]));
 for(let i=0;i<21;i++)C("original support preserved "+i,same(fp.support_files[i],v.baseline_frozen_plan.support_files[i]));
 C("original supplements preserved",same(fp.supplements,v.baseline_frozen_plan.supplements));
 C("strict runtime version",same(fp.runtime,ip.runtime)&&fp.runtime.compiler_sha256===o.proof.compiler_sha256&&fp.runtime.checker_sha256===o.proof.checker_sha256);
 const helperPaths={intake_after_scalar_moving622_v1:"10d04259e9d39a12044dc69171236eac33c12ceb",intake_after_scalar_moving622_df79_history:"df79cd16ec1e326832c9e4a311bfd2c4f0b54cce",intake_after_scalar_moving622_c458_history:"c45838dcea434ff52728e78acfd5a5039999550d"};
 for(const [name,id]of Object.entries(helperPaths)){const path="research/ci/e8_prefix_certificate_recovery/"+name+".py",row=fp.heads_source02_seam625_staging.source_control_installations.find(z=>z.path===path),orig=v.graft_audit.recursive.tree.find(e=>e.path==="original_output/freeze/changed_files/"+path);
 C("admitted source helper "+name,!!row&&!!orig&&orig.sha===id&&orig.size===row.bytes&&G.textPin(v.helper_texts[id]).sha256===row.sha256);}
 const ga=v.graft_audit;C("complete377 ordinary metadata graft",ga.graft===ad.original_graft.tree&&ga.file_count===377&&!ga.recursive.truncated&&ga.recursive.tree.filter(e=>e.type==="blob").length===377);
 const dirs=[{path:"",sha:ga.graft},...ga.recursive.tree.filter(e=>e.type==="tree")];
 for(const dir of dirs){const prefix=dir.path?dir.path+"/":"",entries=ga.recursive.tree.filter(e=>e.path.startsWith(prefix)&&!e.path.slice(prefix.length).includes("/")).map(e=>({...e,path:e.path.slice(prefix.length)}));C("original canonical node "+dir.path,G.treeHash(entries)===dir.sha);}
 for(const alias of o.scope.runtime_source_materialization.aliases){const rel=alias.origin_path.slice(ad.original_graft.path.length+1),orig=ga.recursive.tree.find(e=>e.path===rel);C("direct original alias "+alias.path,alias.origin_path.startsWith(ad.original_graft.path+"/")&&!!orig&&orig.sha===alias.pin.git_blob&&orig.size===alias.pin.bytes&&orig.mode===alias.mode);}
 C("exact packed delta",parts.original_member_bytes===o.intake_transport.delta_archive.bytes&&parts.original_member_sha256===o.intake_transport.delta_archive.sha256&&pack.delta_archive_sha256===parts.original_member_sha256&&pack.delta_archive_bytes===parts.original_member_bytes&&pack.delta_manifest_sha256===o.intake_transport.delta_manifest_sha256);
 C("parts count76",parts.parts.length===76&&parts.original_member_git_blob_created===false);
 C("base contract exact",same(pack.accepted_input,o.accepted_input)&&pack.producer_sha256===d.pins.transport.sha256);
 let total=0;for(const [i,p]of parts.parts.entries()){C("packed part contiguous "+i,p.offset===total&&p.bytes>0&&p.bytes<=4194304);total+=p.bytes;}C("packed total bytes",total===parts.original_member_bytes);
 C("all106 checkout consumers exact",same(d.runtime_paths,v.checkout.rows.map(r=>r.path))&&v.checkout.checkout_path_count===106);
 for(const row of v.checkout.rows){C("checkout descriptor "+row.path,row.mode==="100644"&&row.type==="blob"&&/^[a-f0-9]{40}$/.test(row.pin.git_blob)&&/^[a-f0-9]{64}$/.test(row.pin.sha256)&&Number.isInteger(row.pin.bytes));
  if(!(row.path===x.config.workflow||row.path.startsWith(x.config.control_directory+"/"))){const e=v.parent_runtime.leaves[row.path];C("inherited physical leaf "+row.path,!!e&&e.sha===row.pin.git_blob&&e.size===row.pin.bytes&&e.mode===row.mode);}
 }
 for(const [sha,node]of Object.entries(v.parent_runtime.nodes))C("inherited complete tree "+sha,G.treeHash(node.tree)===sha);
 for(const [sha,node]of Object.entries(v.baseline_runtime.nodes))C("executed complete tree "+sha,G.treeHash(node.tree)===sha);
 const budget=[...d.workflow.matchAll(/^\s+timeout-minutes: (\d+)$/gm)].map(m=>+m[1]);C("unchanged job and exact step budgets",budget[0]===360&&budget.slice(1).reduce((a,b)=>a+b,0)===359);
 for(const tok of["permissions:\n  contents: read\n  actions: read","cancel-in-progress: false","fetch-depth: 1","persist-credentials: false","include-hidden-files: true","retention-days: 90","original622_recompiled=False,original622_replayed=False","actions/checkout@11d5960a326750d5838078e36cf38b85af677262","actions/upload-artifact@ea165f8d65b6e75b540449e92b4886f43607fa02","1260s","90s","zstandard==0.25.0"])C("workflow guard "+tok,d.workflow.includes(tok));
 C("workflow branch exact",d.workflow.includes("branches: ["+x.config.branch+"]")&&d.workflow.includes("'refs/heads/"+x.config.branch+"'"));
 C("workflow fixed plan and wrapper hashes",d.workflow.includes(d.pins.outer.sha256)&&d.workflow.includes(d.pins.wrapper.sha256)&&d.workflow.includes(d.pins.packer.sha256));
 C("no obsolete task namespaces",!d.workflow.includes("e8-hosted-seam-heads-left624-01")&&!d.workflow.includes("e8_seam_heads_left624_native01_v1"));
 C("all actual output/result slots null",o.scope.actual_native_result===null&&o.scope.native_context===null&&o.scope.new_gate_invoked===false&&o.scope.new_targets_verified===0);
 C("same source-review public contract",api.source_contract.source_proof_review_repeated===false&&api.source_contract.all_7_source_declarations_unchanged);
 const failures=checks.filter(q=>!q.pass);return{schema:"p196.e8-heads-source02-seam625-native02.static-checks.v1",status:failures.length?"FAIL":"PASS",checks,check_count:checks.length,pass_count:checks.length-failures.length,failures,source_status:"UNCOMPILED",native_invocations:0,original_requests:0,opaque_reads:0,LOCAL_GET:0,ref_actions:0};
}