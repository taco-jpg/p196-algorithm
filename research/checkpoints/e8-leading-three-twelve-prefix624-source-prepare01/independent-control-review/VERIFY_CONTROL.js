async function reviewLeading312Controls(I,read,G,H){
 const rows=[];const canon=x=>JSON.stringify(H.canon(x));const test=(id,ok,detail=null)=>rows.push({id,pass:!!ok,...(detail===null?{}:{detail})});
 const equal=(id,a,b)=>test(id,canon(a)===canon(b),canon(a)===canon(b)?null:{actual:a,expected:b});
 const pp=x=>({git_blob:x.git_blob,sha256:x.sha256,bytes:x.bytes});
 const F={};for(const[k,s]of Object.entries(I.pins)){const text=await read(s.git_blob);equal("pin."+k,G.textPin(text),pp(s));F[k]={text,json:/^\s*[\[{]/.test(text)?JSON.parse(text):null};}
 const T=k=>F[k].text,J=k=>F[k].json;
 const api=J("control_api"),inv=J("inverse"),plan=J("proofplan"),base=J("base_proofplan"),outer=J("outer"),stage=outer.staging,req=J("required"),map=J("input_map"),parent=J("parent_map"),sourceApi=J("source_api"),peer=J("source_review"),ad=J("admission"),prefix=J("prefix_root"),record=J("input_receipt");
 const pyConstants=eval("("+T("constant_parser")+")");
 const cur=pyConstants(T("driver")).values,old=pyConstants(T("base_driver")).values;
 const decls=s=>{
  const starts=[...s.matchAll(/^def ([A-Za-z_][A-Za-z_0-9]*)\(/gm)],tail=s.indexOf("\nif __name__");
  return starts.map((m,i)=>{const end=starts[i+1]?.index??(tail>=m.index?tail:s.length);let depth=0,q=null,esc=false,j=m.index;
   for(;j<end;j++){const c=s[j];if(q){if(esc)esc=false;else if(c==="\\")esc=true;else if(c===q)q=null;}else if(c==="'"||c==='"')q=c;else if("([{".includes(c))depth++;else if(")]}".includes(c))depth--;else if(c===":"&&depth===0)break;}
   return{name:m[1],start:m.index,headerEnd:j+1,end,header:s.slice(m.index,j+1),body:s.slice(m.index,end)};
  });
 };
 let n=0;const parsed={};
 for(const s of api.sources){
  const text=await read(s.source.git_blob),D=decls(text);parsed[s.role]=D;equal("api.source."+s.role,G.textPin(text),pp(s.source));equal("api.names."+s.role,D.map(x=>x.name),s.declarations.map(x=>x.name));
  for(let i=0;i<D.length;i++){n++;const d=D[i],r=s.declarations[i],id="api."+s.role+"."+d.name;
   equal(id+".coordinates",[r.start_utf16,r.header_end_utf16,r.end_utf16],[d.start,d.headerEnd,d.end]);
   test(id+".bounded",d.start<d.headerEnd&&d.headerEnd<=d.end&&d.end<=text.length);
   equal(id+".header",r.header,d.header);equal(id+".body",r.definition,d.body);
   equal(id+".header_pin",r.header_pin,G.textPin(d.header));equal(id+".body_pin",r.definition_pin,G.textPin(d.body));
  }
 }
 equal("api.complete_count",n,376);
 const ds=parsed.current_driver,bs=parsed.executed_baseline_driver,donor=parsed.transport_donor_driver;
 equal("driver.names",ds.map(x=>x.name),bs.map(x=>x.name));equal("driver.count",ds.length,42);
 const changed=[];
 for(let i=0;i<ds.length;i++){const d=ds[i],b=bs[i],r=api.comparison.find(x=>x.name===d.name);
  equal("signature."+d.name,d.header,b.header);equal("comparison."+d.name,r.baseline_equal,d.body===b.body);
  equal("comparison.donor."+d.name,r.donor_equal,d.body===donor[i].body);if(d.body!==b.body)changed.push(d.name);
 }
 equal("changed_exact",changed,["common","intake_plan","original_recovered","restore","validate_static","accepted_metadata","build_actual_specification","validate_primitive_plan","prepare","checked_staging","freeze"]);
 equal("unchanged_bodies",ds.length-changed.length,31);
 const f=name=>ds.find(x=>x.name===name).body;
 equal("inverse.text_counts",inv.text_families.map(x=>x.groups.length),[77,77,31,31,3]);
 for(const fam of inv.text_families){const b=await read(fam.before.git_blob),a=await read(fam.after.git_blob);let bp=0,ap=0,built="";
  equal("inverse.before_pin."+fam.label,G.textPin(b),pp(fam.before));equal("inverse.after_pin."+fam.label,G.textPin(a),pp(fam.after));
  for(const g of fam.groups){const id="inverse."+fam.label+"."+g.index;
   test(id+".order",g.before_start_utf16>=bp&&g.after_start_utf16>=ap);
   equal(id+".old",b.slice(g.before_start_utf16,g.before_end_utf16),g.before);equal(id+".new",a.slice(g.after_start_utf16,g.after_end_utf16),g.after);
   equal(id+".unchanged_gap",b.slice(bp,g.before_start_utf16),a.slice(ap,g.after_start_utf16));
   built+=b.slice(bp,g.before_start_utf16)+g.after;bp=g.before_end_utf16;ap=g.after_end_utf16;
  }
  equal("inverse.tail."+fam.label,b.slice(bp),a.slice(ap));equal("inverse.forward."+fam.label,built+b.slice(bp),a);
  let reverse=a;for(const g of [...fam.groups].reverse())reverse=reverse.slice(0,g.after_start_utf16)+g.before+reverse.slice(g.after_end_utf16);
  equal("inverse.reverse."+fam.label,reverse,b);
 }
 equal("inverse.json_counts",inv.json_families.map(x=>x.roots.length),[9,13,5,15]);
 for(const fam of inv.json_families){const b=JSON.parse(await read(fam.before.git_blob)),a=JSON.parse(await read(fam.after.git_blob)),keys=fam.roots.map(x=>x.key);
  equal("json.changed_roots."+fam.label,[...new Set([...Object.keys(a),...Object.keys(b)])].filter(k=>canon(a[k]??null)!==canon(b[k]??null)).sort(),[...keys].sort());
  const forward=JSON.parse(JSON.stringify(b)),reverse=JSON.parse(JSON.stringify(a));
  for(const g of fam.roots){equal("json.old."+fam.label+"."+g.key,b[g.key]??null,g.before);equal("json.new."+fam.label+"."+g.key,a[g.key]??null,g.after);if(g.after_present)forward[g.key]=g.after;else delete forward[g.key];if(g.before_present)reverse[g.key]=g.before;else delete reverse[g.key];}
  equal("json.forward."+fam.label,forward,a);equal("json.reverse."+fam.label,reverse,b);
 }
 const preserved=["REPO","BASE","BASE_TREE","SOURCE","SOURCE_TREE","SOURCE_PLAN_PATH","SOURCE_PLAN_SHA","SOURCE_PLAN_BYTES","BUNDLE_SHA","BUNDLE_BYTES","B00","UTILITY","LEGACY","BASE_HELPER","INTAKE_STATUS","P6","MIB","LIMITS","PARENT","BASE_ZIP","BASE_MANIFEST","SOURCE_BINDING","NEW_GATE","RESULT_INTAKE","CI","NEW_GATE_PATH","RESULT_INTAKE_PATH","SOURCE_PREFIX","TOOLS_TREE","CATALOG_SHA","VERIFY_SHA","EXPECTED_COUNTS","PLAN_KEYS","INPUT_VALIDATOR_PATH","INPUT_PROFILE","EXPECTED_BASE620","EXPECTED_SCALAR618","ORIGINAL_RUNTIME","ORIGINAL_NATIVE_LIMITS","DEADLINE"];
 for(const k of preserved)equal("preserved.constant."+k,cur[k],old[k]);
 equal("current.constants_count",Object.keys(cur).length,Object.keys(old).length);
 for(const[k,v]of Object.entries({REPO:outer.repository,BRANCH:outer.branch,WORKFLOW:outer.workflow_path,SCHEMA:outer.schema,HELPERS:outer.helpers,ARTIFACTS:outer.artifacts,SOURCE_BINDING:outer.source,ORIGINAL_INTAKE:outer.original_intake,ACCEPTED:outer.accepted_input,STAGING:outer.staging,LIMITS:outer.limits,TARGET_ORDER:plan.target_order,TARGET_BINDINGS:plan.modules,INPUT_PLAN_VALUE:J("input_plan")}))equal("current.literal."+k,cur[k],v);
 equal("runner.identity",[outer.runner.sha256,outer.runner.bytes],[I.pins.driver.sha256,I.pins.driver.bytes]);
 equal("scope.one_target",plan.target_order,["P196.NeutralNineCap.EightBulkThreeTwelvePrefixExclusion"]);
 equal("scope.counts",plan.target_counts,{modules:1,restoration_modules:0,new_proof_modules:1,literal_data_modules:0,printed_endpoints:1,restored_endpoints:0,new_endpoints:1});
 const target=plan.modules[plan.target_order[0]];
 equal("scope.imports",target.imports,["P196.NeutralNineCap.EightBulkFourHeadPrefixClockExclusion"]);
 equal("scope.endpoint",target.endpoints,["NeutralNineCap.EightBulkThreeTwelvePrefixExclusion.returning_phase_eight_three_or_twelve_eighteen_pair_impossible"]);
 equal("scope.same_cohort",stage.same_cohort_imports,[]);
 equal("scope.selected_source",G.textPin(T("source")),pp(I.pins.source));equal("scope.source_review",peer.source,pp(I.pins.source));
 equal("scope.genuine",peer.status,"PASS_GENUINE_SOURCE_API_AND_CUSTODY_UNCOMPILED");
 equal("scope.public_types",peer.public_types,sourceApi.public_types);
 equal("scope.target_source",[target.sha256,target.bytes],[I.pins.source.sha256,I.pins.source.bytes]);
 equal("source.imports",[...T("source").matchAll(/^import (.+)$/gm)].map(x=>x[1]),target.imports);
 equal("source.options",[...T("source").matchAll(/^set_option .+$/gm)].map(x=>x[0]),target.options);
 test("source.no_forbidden_tokens",!/\b(sorry|admit|axiom|native_decide|implemented_by)\b/.test(T("source")));
 for(const d of sourceApi.declarations){const id="source.header."+d.name;test(id+".bounds",d.start_utf16<d.type_end_utf16&&d.type_end_utf16<=d.end_utf16);equal(id+".text",T("source").slice(d.start_utf16,d.type_end_utf16),d.header);equal(id+".body",T("source").slice(d.start_utf16,d.end_utf16),d.definition);}
 equal("input.status",ad.status,"ACCEPTED_ACTUAL624_EXACT_CROP623_PLUS_PREVIOUSLY_ACCEPTED_PREFIX_CLOCK");
 equal("input.counts",[Object.keys(parent).length,Object.keys(map).length,Object.keys(req.records).length],[623,624,102]);
 equal("input.only_addition",Object.keys(map).filter(k=>!Object.hasOwn(parent,k)),[stage.accepted_prefix_module]);
 for(const[k,v]of Object.entries(parent))equal("input.623."+k,map[k],v);
 for(const[k,v]of Object.entries(req.records))equal("input.required."+k,map[k],v);
 const seen=new Set(),active=new Set(),order=[];function visit(k){if(seen.has(k))return;if(active.has(k)||!map[k])throw Error("Invalid closure: "+k);active.add(k);for(const x of map[k].imports)if(x.startsWith("P196."))visit(x);active.delete(k);seen.add(k);order.push(k);}for(const x of target.imports)visit(x);
 equal("input.DFS",order,req.order);equal("input.exact_required",[...seen].sort(),Object.keys(req.records).sort());equal("input.descriptor_names",[...seen].sort(),stage.required_project_dependency_names);
 equal("input.historical101_preserved",J("source_deps").complete_original_required_records.length,101);
 for(const x of J("source_deps").complete_original_required_records)equal("input.historical."+x.module,parent[x.module],x.complete_accepted_record);
 equal("input.sole_dependency_extension",[...new Set([...J("source_deps").complete_original_required_records.map(x=>x.module),stage.accepted_prefix_module])].sort(),[...seen].sort());
 equal("input.accepted_literal",outer.accepted_input,{pairs:624,modules_sha256:I.pins.input_map.sha256,intake_receipt_sha256:I.pins.input_receipt.sha256,source_plan_sha256:I.pins.input_plan.sha256});
 equal("input.root_pins",[ad.actual.map,ad.actual.receipt,ad.actual.plan,ad.actual.required102],[pp(I.pins.input_map),pp(I.pins.input_receipt),pp(I.pins.input_plan),pp(I.pins.required)]);
 equal("input.Prefix_original_record",map[stage.accepted_prefix_module],ad.actual.added_record);
 equal("input.Prefix_source_object",[map[stage.accepted_prefix_module].source_sha256,map[stage.accepted_prefix_module].object_sha256],[prefix.source.sha256,prefix.object.sha256]);
 test("input.Prefix_not_target",!plan.target_order.includes(stage.accepted_prefix_module));
 equal("input.receipt_counts",[record.pairs,record.accepted_target_count,record.reused_existing_pair_count],[624,1,623]);
 equal("input.master_status",record.parent_master_status,"passed");equal("input.exclusions",record.unaccepted_objects_preserved_but_excluded,{});
 equal("input.proof_actions",[record.compilers_invoked,record.checkers_invoked,record.graph_queries_invoked,record.new_mathematical_results_in_this_intake],[0,0,0,0]);
 for(const k of ["runtime","limits","runner_path","runner_sha256","utility_path","utility_sha256"])equal("native_preserved."+k,plan[k],base[k]);
 equal("plan.original465",plan.evidence.slice(0,465),base.evidence.slice(0,465));equal("plan.original21",plan.support_files.slice(0,21),base.support_files.slice(0,21));
 equal("plan.evidence_copies",plan.evidence.slice(465),[...stage.evidence_copies,...stage.actual_metadata].map(x=>({path:x.path,sha256:x.sha256,bytes:x.bytes})));
 equal("plan.support_copies",plan.support_files.slice(21),stage.source_control_bindings.map(x=>({path:x.path,sha256:x.sha256,bytes:x.bytes})));
 equal("plan.counts",[J("static").bundle_file_count,stage.fresh_data_write_count,stage.fresh_write_count,plan.evidence.length,plan.support_files.length],[17,20,28,483,29]);
 const writes=[...stage.source_control_bindings.map(x=>x.path),target.path,cur.NEW_PLAN,...stage.evidence_copies.map(x=>x.path),...stage.actual_metadata.map(x=>x.path)];
 equal("plan.unique_writes",[writes.length,new Set(writes).size],[28,28]);
 const installed=Object.fromEntries(stage.source_control_bindings.map(x=>[x.path,x]));
 equal("helper.install_count",Object.keys(installed).length,8);
 equal("helper.df79",installed[cur.INPUT_VALIDATOR_PATH].sha256,I.pins.df79.sha256);
 const hist=cur.CI+"intake_after_scalar_moving622_c458_history.py";
 equal("helper.c458",installed[hist].sha256,I.pins.c458.sha256);
 test("helper.adjacent_history",hist.slice(0,hist.lastIndexOf("/"))===cur.INPUT_VALIDATOR_PATH.slice(0,cur.INPUT_VALIDATOR_PATH.lastIndexOf("/")));
 test("helper.install_before_intake",f("restore").indexOf("install_input_controls(c)")<f("restore").indexOf("intake_plan(c)")&&f("restore").indexOf("intake_plan(c)")<f("restore").indexOf("original_recovered(c,"));
 test("helper.recovered_not_main",f("original_recovered").includes("helper.recovered(accepted, old_plan, utility)")&&!f("original_recovered").includes("helper.main("));
 test("helper.bound_fresh_controls",f("install_input_controls").includes('git_status(c, "fixed622-controls-fresh") == {}')&&f("install_input_controls").includes('copy_file(source, c["source_repo"] / relative(item["path"]))'));
 equal("helper.transport",outer.helpers.delta_content.sha256,I.pins.transport.sha256);
 const checkout=J("checkout"),wf=T("workflow"),paths=[...wf.matchAll(/^            \/([^\n]+)$/gm)].map(x=>x[1]);
 equal("checkout.exact_order",paths,checkout.exact_paths);equal("checkout.unique",[paths.length,new Set(paths).size],[121,121]);
 const required=new Map(),add=(x,why)=>required.set(x,[...(required.get(x)||[]),why]);
 add(cur.WORKFLOW,"workflow");add(outer.runner.path,"runner");add(cur.C11+"/plan.json","wrapper plan");add(cur.STATIC_INPUTS.path,"static manifest");add(outer.source.bundle.path,"opaque base source");
 for(const x of Object.values(outer.helpers))add(x.path,"helper");for(const x of Object.values(outer.artifacts))add(x.parts_manifest.path,"parts manifest");add(outer.original_intake.plan.path,"actual input plan");
 for(const x of stage.source_control_bindings)add(x.control_path,"source controller install");
 for(const x of J("static").bundle_files)add(cur.INPUT_CHECKPOINT+"/"+x.path,"runtime source/authority bundle");
 for(const x of J("static").maintenance_files)add(cur.C11+"/"+x.path,"maintenance evidence");
 const baseParts=J("base_parts"),parts=J("parts");
 for(const x of baseParts.parts)add(outer.artifacts.base.parts_manifest.path.replace(/PARTS.json$/,"")+x.path,"base part");
 for(const x of parts.parts)add(x.path,"Prefix624 part");
 equal("checkout.all_consumers",[...required.keys()].sort(),[...paths].sort());
 equal("parts.count",parts.parts.length,67);equal("parts.archive",[parts.original_member_bytes,parts.original_member_sha256],[cur.DELTA_ZIP.bytes,cur.DELTA_ZIP.sha256]);
 equal("parts.created",parts.original_member_git_blob_created,false);
 let size=0;for(const[x,r]of parts.parts.entries()){equal("parts.offset."+x,r.offset,size);size+=r.bytes;test("parts.path."+x,r.path.startsWith(outer.artifacts.delta.parts_manifest.path.replace(/PARTS.json$/,"")));}
 equal("parts.total",size,cur.DELTA_ZIP.bytes);
 for(const x of [...Object.values(outer.helpers),outer.runner,outer.original_intake.plan,cur.STATIC_INPUTS,...stage.source_control_bindings.map(x=>({path:x.control_path,sha256:x.sha256,bytes:x.bytes})),...J("static").bundle_files.map(x=>({...x,path:cur.INPUT_CHECKPOINT+"/"+x.path})),...J("static").maintenance_files.map(x=>({...x,path:cur.C11+"/"+x.path}))]){
  const r=I.current_leaf_pins[x.path];test("consumer.binding."+x.path,!!r&&r.sha256===x.sha256&&r.bytes===x.bytes);
 }
 test("workflow.plan_guard",wf.includes(I.pins.outer.sha256));test("workflow.checkout_guard",wf.includes("path: e8-leading-three-twelve-prefix624-checkout")&&f("common").includes('controls / "e8-leading-three-twelve-prefix624-checkout"'));
 test("workflow.first_attempt",wf.includes("assert os.environ['GITHUB_RUN_ATTEMPT']=='1'")&&f("common").includes('os.environ.get("GITHUB_RUN_ATTEMPT") == "1"'));
 test("workflow.no_proof_commands",!/\blake (build|env lean)|lean4checker|download-artifact/.test(wf));
 equal("workflow.timeouts",[...wf.matchAll(/^\s*timeout-minutes: (.+)$/gm)].map(x=>x[1]),[...T("base_wf").matchAll(/^\s*timeout-minutes: (.+)$/gm)].map(x=>x[1]));
 equal("workflow.actions",[...wf.matchAll(/^\s*uses: (.+)$/gm)].map(x=>x[1]),[...T("base_wf").matchAll(/^\s*uses: (.+)$/gm)].map(x=>x[1]));
 equal("workflow.shell_limits",[...wf.matchAll(/timeout --signal=[^\n]+?(?= python3)/g)].map(x=>x[0]),[...T("base_wf").matchAll(/timeout --signal=[^\n]+?(?= python3)/g)].map(x=>x[0]));
 test("workflow.read_permissions",wf.includes("permissions:\n  contents: read\n  actions: read\n"));
 test("workflow.all_outcomes_required",["RESTORE_OUTCOME","PREPARE_OUTCOME","FREEZE_OUTCOME","ARCHIVE_OUTCOME","RECEIPT_OUTCOME"].every(x=>wf.includes('test "$'+x+'" = success')));
 equal("pending.freeze",[checkout.actual_new_source_commit,checkout.actual_new_source_tree,checkout.actual_new_source_bundle,J("descriptor").actual_source_freeze,J("descriptor").native_result],[null,null,null,null,null]);
 return{schema:"p196.e8-leading312-independent-control-checks.v1",status:rows.every(x=>x.pass)?"PASS":"FAIL",count:rows.length,failed:rows.filter(x=>!x.pass),checks:rows,consumer_paths:[...required].map(([path,consumers])=>({path,consumers})),original_requests:0,opaque_body_reads:0,compiler_calls:0,ref_writes:0,runtime_actions:0};
}
