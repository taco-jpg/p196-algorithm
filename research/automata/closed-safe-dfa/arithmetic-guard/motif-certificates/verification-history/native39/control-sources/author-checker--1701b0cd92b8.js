function checkNative39Packet(input,baseH){
 const checks=[],findings=[],memo=new Map(),H={...baseH,textPin:s=>{if(!memo.has(s))memo.set(s,baseH.textPin(s));return memo.get(s);}};
 const E=(name,a,b)=>{const pass=H.equal(a,b);checks.push({name,pass});if(!pass)findings.push({name});},T=(n,x)=>E(n,!!x,true);
 const W=k=>{const w=input.documents[k];if(!w)throw Error("Missing static wrapper "+k);return w;},D=k=>JSON.parse(W(k).raw),R=k=>W(k).raw;
 const json=v=>JSON.stringify(v,null,2)+"\n",once=(s,x)=>s.split(x).length-1;
 const route=s=>s.replace(/native38(?![0-9])/g,"native39").replace(/NATIVE38(?![0-9])/g,"NATIVE39").replace(/Native38(?![0-9])/g,"Native39");
 const functionText=(s,n)=>{const start=s.indexOf("def "+n+"(");if(start<0)throw Error("Missing Python definition "+n);const tail=s.slice(start),next=/\n(?:def|class) /.exec(tail);return next?tail.slice(0,next.index):tail;};
 E("input.schema",input.schema,"P196_FINITE196_NATIVE39_COMPLETE_STATIC_INPUT_V1");
 for(const [role,w]of Object.entries(input.documents)){E("whole."+role,H.textPin(w.raw),w.pin);T("whole.complete."+role,typeof w.raw==="string"&&Number.isSafeInteger(w.pin.bytes));}
 const m=D("manifest"),old=D("prior_manifest"),controller=R("controller"),oldController=R("prior_controller"),inv=D("controls_inverse");
 E("subject.controller",W("controller").pin.git_blob,"ccc994a7e17415c68ddb8bd3ab3f0c9517aa95df");
 E("subject.manifest",W("manifest").pin.git_blob,"83c9073f215236cd82bf77551be30ace8cae495d");
 E("predecessor.controller",W("prior_controller").pin.git_blob,"aaa13a5c341e06f18dccea4ea6a696ebca93dd35");
 E("predecessor.manifest",W("prior_manifest").pin.git_blob,"3853121ac95cb98a3ac86d5300a0cd61964cf0ee");
 const authorityMap=D("authority_input_map"),authorityInput={schema:"P196_NATIVE39_AUTHORITY_INPUT_V1",documents:{},baseline:D("authority_baseline").baseline,document_baseline_roles:authorityMap.document_baseline_roles,selected_targets:authorityMap.selected_targets,tuple_map:authorityMap.selected_tuple_map};
 for(const role of Object.keys(authorityMap.documents)){const w=W(input.groups.authority[role]);E("authority.catalog."+role,w.pin,authorityMap.documents[role]);authorityInput.documents[role]=w;}
 const authorityFunction=new Function(R("authority_validator")+";return validateNative39AuthorityComponent;")();
 const authorityResult=authorityFunction(authorityInput,H,R("authority_block"),R("authority_builder"));
 E("authority.result_pin",H.textPin(json(authorityResult)),W("authority_checks").pin);
 E("authority.closed",[authorityResult.comparisons,authorityResult.findings],[1054,[]]);
 for(const c of authorityResult.checks)T("authority."+c.name,c.pass);
 E("authority.component.pins",[D("authority_component").builder,D("authority_component").block,D("authority_component").baseline,D("authority_component").input_map,D("authority_component").validator,D("authority_component").checks],[W("authority_builder").pin,W("authority_block").pin,W("authority_baseline").pin,W("authority_input_map").pin,W("authority_validator").pin,W("authority_checks").pin]);
 const targetInput={};for(const [role,key]of Object.entries(input.groups.targets))targetInput[role]={...W(key),data:D(key)};
 const targetFunction=new Function(R("targets_builder")+";return buildNative39TargetPacket;")();
 const targetResult=targetFunction(targetInput,H);
 E("targets.regeneration",H.textPin(json(targetResult)),W("targets").pin);
 E("targets.closed",[targetResult.comparisons,targetResult.findings],[785,[]]);
 for(const c of targetResult.checks)T("targets."+c.name,c.pass);
 E("targets.frozen",m.build_order,targetResult.targets);E("counts.frozen",m.counts,targetResult.counts);
 E("counts.exact",m.counts,{copied_providers:203,copied_object_bytes:113548136,new_sources:6,source_bytes:67060,drivers:6,driver_bytes:9904,public_types:11,ordered_audits:11});
 E("target.packet_reference",m.current_parent_qualification,W("targets").pin);
 for(let i=0;i<6;i++){E("source.full."+i,W("source_"+i).pin,m.build_order[i].source);E("driver.full."+i,W("driver_"+i).pin,m.build_order[i].public_type_audit.source);}
 const controlsInput={prior_controller:W("prior_controller"),prior_manifest:{...W("prior_manifest"),data:old},prior_authority_block:W("prior_authority_block"),historical_authority_block:W("historical_authority_block"),prior_workflow:W("prior_workflow"),prior_publisher:W("prior_publisher"),manifest:{...W("manifest"),data:m},authority_block:W("authority_block"),authority_physical_block:W("authority_physical_block")};
 const controlFunction=new Function(R("controls_builder")+";return buildNative39Controls;")(),built=controlFunction(controlsInput,H);
 for(const role of ["controller","workflow","publisher"]){E("controls.rebuild."+role,built[role].raw,R(role));E("controls.identity."+role,built[role].pin,W(role).pin);}
 E("controls.full_inverse",inv,{schema:"P196_FINITE196_NATIVE39_COMPLETE_CONTROL_INVERSE_V1",controller:built.inverse,workflow:built.workflow_inverse,publisher:built.publisher_inverse});
 let forward=oldController;
 for(const [i,s]of inv.controller.regions.entries()){
   E("inverse.forward_before."+i,H.textPin(forward),s.before_identity);
   for(let j=s.occurrences.length-1;j>=0;j--){const pos=s.occurrences[j];E("inverse.forward_region."+i+"."+j,forward.slice(pos,pos+s.before.length),s.before);forward=forward.slice(0,pos)+s.after+forward.slice(pos+s.before.length);}
   E("inverse.forward_after."+i,H.textPin(forward),s.after_identity);
 }
 E("inverse.forward_whole",forward,controller);
 let reverse=controller;
 for(let i=inv.controller.regions.length-1;i>=0;i--){const s=inv.controller.regions[i];E("inverse.reverse_before."+i,H.textPin(reverse),s.after_identity);for(let j=s.occurrences.length-1;j>=0;j--){const pos=s.occurrences[j]+j*(s.after.length-s.before.length);E("inverse.reverse_region."+i+"."+j,reverse.slice(pos,pos+s.after.length),s.after);reverse=reverse.slice(0,pos)+s.before+reverse.slice(pos+s.after.length);}E("inverse.reverse_after."+i,H.textPin(reverse),s.before_identity);}
 E("inverse.reverse_whole",reverse,oldController);
 E("inverse.region_count",inv.controller.regions.length,9);
 const mi=D("manifest_inverse");E("manifest.inverse.before",mi.before_utf8,R("prior_manifest"));E("manifest.inverse.after",mi.after_utf8,R("manifest"));E("manifest.inverse.identities",[mi.before,mi.after],[W("prior_manifest").pin,W("manifest").pin]);
 const literalFunctions=["require","sha","blobsha","check","save","strings","transport_event","request","download","imports_of","install_runtime","audits","api_json","get_blob","content_at","invoke_original_guard","import_type_audit","install_fresh_object","identity","encode_json","select_path","emit_cloud_files","publish_blob"];
 for(const name of literalFunctions)E("literal.function."+name,functionText(controller,name),functionText(oldController,name));
 for(const name of ["write_api","activation_guard","main","preserve_current_evidence"])E("routing_only.function."+name,functionText(controller,name),route(functionText(oldController,name)));
 E("restore_qualified.copy_only",functionText(controller,"restore_qualified"),route(functionText(oldController,"restore_qualified")).replace("COPIED_ACTUAL198_EXISTING_SCOPE_NO_REEXECUTION","COPIED_ACTUAL203_EXISTING_SCOPE_NO_REEXECUTION"));
 const anchor='    available = {p["module"] for p in providers}';
 E("generic.intake.literal",controller.slice(controller.indexOf(anchor),controller.indexOf("\ndef restore_qualified")),oldController.slice(oldController.indexOf(anchor),oldController.indexOf("\ndef restore_qualified")));
 E("runtime.native311_literal_count",once(controller,"native311-runtime-"),once(oldController,"native311-runtime-"));
 E("runtime.constants",m.runtime,old.runtime);for(const key of ["official_sdk_modules","sdk_provenance","limits","preservation","native33_zero_entry_history","native35_zero_entry_history","native36_zero_entry_history","controller_syntax_preflight"])E("literal.manifest."+key,m[key],old[key]);
 for(const [key,p]of Object.entries(old.baseline))E("historical.baseline."+key,m.baseline[key],p);
 const oldAuthority=D("historical_authority_adapter");let historical=R("prior_authority_block");for(const row of oldAuthority.replacements){E("historical.freeze_count."+row.before,once(historical,row.before),row.count);historical=historical.split(row.before).join(row.after);}
 E("historical.block.rebuild",historical,R("historical_authority_block"));
 E("historical.preload_once",once(controller,'    prior_manifest38 = json.loads(get_blob(m["baseline"]["native38_original_manifest"]))\n'),1);
 E("historical.block.once",once(controller,R("historical_authority_block")),1);
 E("authority.block.once",once(controller,R("authority_block")),1);
 T("authority.order",controller.indexOf(R("historical_authority_block"))<controller.indexOf(R("authority_block"))&&controller.indexOf(R("authority_block"))<controller.indexOf(R("authority_physical_block"))&&controller.indexOf(R("authority_physical_block"))<controller.indexOf(anchor));
 E("historical.manifest.pin",m.baseline.native38_original_manifest,W("prior_manifest").pin);
 for(const [role,p]of Object.entries(authorityInput.baseline))E("authority.manifest_role."+role,m.baseline[role],p);
 const providers=JSON.parse(authorityInput.documents.providers203.raw),current=JSON.parse(authorityInput.documents.current1146.raw);
 E("current.literal_consumption",m.current_consumption,{authority:authorityInput.documents.current1146.pin,count:1146,excluded_source_ids:current.excluded_source_ids});
 E("prior198.literal_prefix",providers.providers.slice(0,198),JSON.parse(authorityInput.documents.prior_providers198.raw).providers);
 E("authority.provider_count",providers.providers.length,203);
 E("held.not_in_provider_union",providers.providers.filter(x=>["5576d54f0f3993679455ff7969753b19bb5c1b36","a0a9b2125dd89e8891420cf595988be8e808435e"].includes(x.source.git_blob)).length,0);
 E("routing.current",[m.schema,m.checkpoint_root,m.workflow_path,m.activation_path],["P196_FINITE196_NATIVE39_MANIFEST_V1","research/checkpoints/494839-finite196-native39",".github/workflows/research-494839-finite196-native39-once.yml","research/checkpoints/494839-finite196-native39/ACTIVATE.json"]);
 const ph=D("physical_readback");E("physical.closed",[ph.status,ph.mismatches,ph.commit,ph.paths,ph.checks.length],["ALL_PATHS_MATCH",0,"ee6f4d294a0c48823374ce05a67e537c81bdd369",52,52]);
 for(const x of ph.checks)T("physical.matched."+x.path,x.matched===true);
 E("physical.baseline_pin",m.baseline.native38_adoption_checkpoint_readback,W("physical_readback").pin);
 for(const [file,role]of Object.entries({"ACTUAL203.json":"actual203","CURRENT1146.json":"current1146","ADOPTION.json":"native38_adoption","RATIFICATION.json":"native38_ratification"})){const path="research/checkpoints/494839-finite196-native38/adopter/"+file;E("physical.authority."+file,ph.checks.find(x=>x.path===path)?.sha,m.baseline[role].git_blob);}
 for(const [role,pair]of Object.entries({workflow:inv.workflow,publisher:inv.publisher})){E("whole_inverse.before."+role,pair.before_utf8,R("prior_"+role));E("whole_inverse.after."+role,pair.after_utf8,R(role));E("whole_inverse.pins."+role,[pair.before,pair.after],[W("prior_"+role).pin,W(role).pin]);}
 T("publisher.uppercase_controller",R("publisher").includes('root+"/CONTROLLER.py"'));T("publisher.uppercase_manifest",R("publisher").includes('root+"/MANIFEST.json"'));
 T("publisher.literal_release_gate",R("publisher").includes('release.status!=="ROOT_RELEASED_FIXED_FRESH_SOURCE_NATIVE_BATCH"'));
 T("workflow.exact_controller_pin",R("workflow").includes(JSON.stringify(W("controller").pin)));
 T("workflow.ast_parse_compile",R("workflow").includes('ast.parse(source_text, filename="CONTROLLER.py", mode="exec")')&&R("workflow").includes('compile(parsed, "CONTROLLER.py", "exec", dont_inherit=True)'));
 E("workflow.response_budget",built.inverse.bootstrap_response_bound.current,2097152);
 T("workflow.response_fits",4*Math.ceil(W("controller").pin.bytes/3)+65536<=2097152);
 const gateInput={prior_input:{...W("prior_gate_input"),data:D("prior_gate_input")},prior_actual_receipt:W("prior_gate_receipt"),prior_workflow:W("prior_gate_workflow"),authority_input_map:{...W("authority_input_map"),data:authorityMap},controller:W("controller"),manifest:{...W("manifest"),data:m},checker:W("gate_source"),extras:{}};
 for(const [role,key]of Object.entries({controls_inverse:"controls_inverse",authority_component:"authority_component",authority_builder:"authority_builder",authority_block:"authority_block",authority_physical_block:"authority_physical_block",authority_input_map:"authority_input_map",authority_baseline:"authority_baseline",targets:"targets",tuples:"tuple_batch",authority_checkpoint_readback:"physical_readback"}))gateInput.extras[role]=W(key);
 const gateFunction=new Function(R("gate_builder")+";return buildNative39DataGate;")(),gate=gateFunction(gateInput,H);
 E("gate.input.rebuild",gate.input.raw,R("gate_input"));E("gate.workflow.rebuild",gate.workflow.raw,R("gate_workflow"));E("gate.inverse.rebuild",gate.inverse,D("gate_inverse"));E("gate.interface.rebuild",gate.interface,D("gate_interface"));
 E("gate.checker.literal",W("gate_source").pin.git_blob,"7f95d310cd158f7b22ca43396bb70e9f56bef589");
 const spec=D("gate_input"),cat=new Map(spec.documents.map(x=>[x.pin.git_blob,x.pin])),oldSpec=D("prior_gate_input");
 E("gate.catalog.count",spec.document_count,398);E("gate.catalog.bytes",spec.document_bytes,46106998);
 E("gate.catalog.identity_count",cat.size,spec.document_count);E("gate.catalog.bytes_sum",spec.documents.reduce((s,x)=>s+x.pin.bytes,0),spec.document_bytes);
 for(const [i,row]of oldSpec.documents.entries()){E("gate.historical.pin."+i,spec.documents[i].pin,row.pin);E("gate.historical.roles."+i,spec.documents[i].roles.slice(0,row.roles.length),row.roles);}
 for(const [role,p]of Object.entries(authorityMap.documents))E("gate.authority."+role,cat.get(p.git_blob),p);
 for(const role of new Set([...controller.matchAll(/get_blob\(m\["baseline"\]\["([^"]+)"\]\)/g)].map(x=>x[1])))E("gate.baseline."+role,cat.get(m.baseline[role].git_blob),m.baseline[role]);
 for(const t of m.build_order)for(const [label,p]of Object.entries({source:t.source,driver:t.public_type_audit.source,API:t.api,peer:t.peer}))E("gate.target."+t.index+"."+label,cat.get(p.git_blob),p);
 E("gate.case_count",spec.cases.length,1);E("gate.case",[spec.cases[0].controller,spec.cases[0].manifest,spec.cases[0].expected_counts,spec.cases[0].expected_consumed_count,spec.cases[0].expected.outcome],[W("controller").pin,W("manifest").pin,m.counts,1146,"RETURNED"]);
 E("gate.current",[spec.current_authority.providers,spec.current_authority.current_exclusions,spec.current_authority.held205_required],[203,1146,false]);
 E("gate.uninvoked.interface",D("gate_interface").status,"PREPARED_UNINVOKED_ROOT_OWNED");T("gate.forbidden_entries.zero",Object.values(D("gate_interface").forbidden_entries).every(x=>x===0));
 T("gate.bound_catalog_unchanged",R("gate_workflow").includes('spec["document_count"] <= 400')&&R("gate_workflow").includes('spec["document_bytes"] <= 80 * 1024**2'));
 T("gate.child_without_token",R("gate_workflow").includes('child_environment.pop("GITHUB_TOKEN", None)'));
 T("gate.exact_source_pin",R("gate_workflow").includes("CHECKER_PIN = "+JSON.stringify(W("gate_source").pin)));
 T("gate.exact_input_pin",R("gate_workflow").includes("INPUT_PIN = "+JSON.stringify(W("gate_input").pin)));
 E("gate.closed_previous",[D("prior_gate_receipt").status,D("prior_gate_receipt").require_evaluations,D("prior_gate_receipt").unvisited_sites,D("prior_gate_receipt").findings],["COMPLETE_EXACT_DATA_VALIDATION_PASSED_CLOSED",2470,0,[]]);
 E("independent.integration_comparisons",D("authority_integration_checks").comparison_count,129);E("independent.integration_findings",D("authority_integration_checks").findings,[]);
 return {schema:"P196_FINITE196_NATIVE39_COMPLETE_STATIC_CHECKS_V1",status:findings.length?"FINDINGS":"PASS",comparisons:checks.length,findings,checks,subject:{controller:W("controller").pin,manifest:W("manifest").pin,workflow:W("workflow").pin,publisher:W("publisher").pin},counts:m.counts,current_authority:203,current_consumption:1146,held205_required:false,whole_wrappers:Object.keys(input.documents).length,whole_bytes:Object.values(input.documents).reduce((s,w)=>s+w.pin.bytes,0),execution:{pure_static_only:true,Python_data_gate:0,native:0,source:0,type:0,provider_restore:0,observer:0,adopter:0,publisher:0,original_endpoints:0,refs:0}};
}