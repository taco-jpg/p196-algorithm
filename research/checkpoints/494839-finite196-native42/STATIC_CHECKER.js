function checkNative42TransportSuccessor(d,H){
 const checks=[],findings=[],ok=(name,value)=>{const pass=!!value;checks.push({check:name,pass});if(!pass)findings.push({check:name});},J=x=>JSON.parse(x.raw),eq=(a,b)=>H.equal(a,b);
 const required=["old_controller","controller","old_manifest","manifest","old_workflow","workflow","old_publisher","publisher","inverse","prior_static_checks","prior_gate_result","failure","activation","transport_checker","transport_input","transport_workflow","transport_interface","semantic_peer","original_result","original_inventory"];
 for(const k of required)ok("Whole immutable wrapper "+k,!!d[k]&&eq(H.textPin(d[k].raw),d[k].pin));
 if(findings.length)return{schema:"P196_NATIVE42_TRANSPORT_SUCCESSOR_STATIC_V1",comparisons:checks.length,checks,findings};
 const old=d.old_controller.raw,cur=d.controller.raw,inv=J(d.inverse),m=J(d.manifest),prior=J(d.prior_static_checks),gate=J(d.prior_gate_result);
 ok("Exact old controller",d.old_controller.pin.git_blob==="1c86cdf1cfa439be7fcdd242d039b3bf88d0b7b9");
 ok("Exact corrected controller",d.controller.pin.git_blob==="1633ba07cced23aa32f4491d12778960dd374425");
 ok("Manifest byte literal",d.old_manifest.raw===d.manifest.raw&&d.manifest.pin.git_blob==="adc1ed6db6300590a67071d5c074a47da2d7fe9e");
 ok("Complete inverse before identity",eq(inv.controller.before,d.old_controller.pin));
 ok("Complete inverse after identity",eq(inv.controller.after,d.controller.pin));
 const expectedRegions=["module_prefix","content_at","write_api","activation_guard","main","preserve_current_evidence"];
 ok("Only six exact changed regions",eq(inv.controller.regions.map(x=>x.name),expectedRegions));
 let fwd="",back="",b=0,a=0;
 for(const r of inv.controller.regions){
  ok(r.name+" old whole extent",old.slice(r.before_start_utf16,r.before_end_utf16)===r.before);
  ok(r.name+" current whole extent",cur.slice(r.after_start_utf16,r.after_end_utf16)===r.after);
  ok(r.name+" before identity",eq(H.textPin(r.before),r.before_identity));
  ok(r.name+" after identity",eq(H.textPin(r.after),r.after_identity));
  fwd+=old.slice(b,r.before_start_utf16)+r.after;b=r.before_end_utf16;
  back+=cur.slice(a,r.after_start_utf16)+r.before;a=r.after_end_utf16;
 }
 fwd+=old.slice(b);back+=cur.slice(a);
 ok("Whole forward reconstruction",fwd===cur);ok("Whole inverse reconstruction",back===old);
 const defmap=raw=>{const hits=[...raw.matchAll(/^(?:def|class) ([A-Za-z_][A-Za-z_0-9]*)[(:]/gm)];return Object.fromEntries(hits.map((h,i)=>[h[1],raw.slice(h.index,i+1<hits.length?hits[i+1].index:raw.indexOf("\nif __name__",h.index)>-1?raw.indexOf("\nif __name__",h.index):raw.length)]));};
 const of=defmap(old),nf=defmap(cur),changed=new Set(expectedRegions.filter(x=>x!=="module_prefix"));
 ok("Same function and class names",eq(Object.keys(of),Object.keys(nf)));
 for(const name of Object.keys(of))if(!changed.has(name))ok("Literal complete implementation "+name,of[name]===nf[name]);
 ok("Literal complete validate_inputs pin",eq(H.textPin(of.validate_inputs),inv.validate_inputs.identity)&&of.validate_inputs===nf.validate_inputs);
 ok("Prior complete static retained",prior.comparisons===3516&&prior.findings.length===0);
 ok("Prior actual full predicate gate retained",d.prior_gate_result.pin.git_blob==="3d80c61a0837eecdddd68a95c0a125e0f58a5135"&&gate.findings.length===0);
 ok("No duplicate predicate run requested",inv.validate_inputs.duplicate_predicate_evaluation_requested===false&&inv.validate_inputs.require_evaluations===4381&&inv.validate_inputs.sites===1307);
 const route=s=>s.replace(/native41(?![0-9])/g,"native42").replace(/Native41(?![0-9])/g,"Native42").replace(/NATIVE41(?![0-9])/g,"NATIVE42");
 for(const n of ["write_api","main","preserve_current_evidence"])ok(n+" only exact output route",route(of[n])===nf[n]);
 const expectedGuard=route(of.activation_guard).replace(/\bACTIVATION_PATH\b/g,"EXECUTION_ACTIVATION_PATH").replace(/\bCHECKPOINT_ROOT\b/g,"EXECUTION_CHECKPOINT_ROOT").replace(/\bWORKFLOW_PATH\b/g,"EXECUTION_WORKFLOW_PATH");
 ok("Activation guard only explicit execution route",expectedGuard===nf.activation_guard);
 const prefix=inv.controller.regions[0],addition='EXECUTION_WORKFLOW_PATH=".github/workflows/research-494839-finite196-native42-once.yml"\nEXECUTION_CHECKPOINT_ROOT="research/checkpoints/494839-finite196-native42"\nEXECUTION_ACTIVATION_PATH=EXECUTION_CHECKPOINT_ROOT+"/ACTIVATE.json"\n';
 const expectedPrefix=prefix.before.replace("MANIFEST_PIN=",addition+"MANIFEST_PIN=").replace('("p196-finite196-native41-"','("p196-finite196-native42-"').replace('("finite196-native41-inputs-"','("finite196-native42-inputs-"');
 ok("Prefix exact execution declarations and output paths",prefix.after===expectedPrefix);
 for(const line of ['WORKFLOW_PATH=".github/workflows/research-494839-finite196-native41-once.yml"','CHECKPOINT_ROOT="research/checkpoints/494839-finite196-native41"','ACTIVATION_PATH=CHECKPOINT_ROOT+"/ACTIVATE.json"'])
  ok("Frozen manifest identity declaration "+line,cur.split("\n").includes(line));
 for(const name of ["EXECUTION_WORKFLOW_PATH","EXECUTION_CHECKPOINT_ROOT","EXECUTION_ACTIVATION_PATH"]){
  const outside=cur.replace(prefix.after,"").replace(nf.activation_guard,"");
  ok(name+" absent from validation and remaining implementations",!outside.includes(name));
 }
 ok("Content reader exact reviewed whole function",H.textPin(nf.content_at).git_blob==="2c6dc0b96b9cbd304537369bf7dc28f700f936ee");
 for(const piece of ['doc.get("path")==path','type(size) is int and 0<=size<=64*1024**2','elif encoding=="none":','doc.get("content")==""','"/repos/"+REPO+"/git/blobs/"+key','4*((size+2)//3)+1024*1024','blob.get("sha")==key and blob.get("size")==size','validate=True','len(raw)==size and blobsha(raw)==key'])
  ok("Exact bounded reader clause "+piece,nf.content_at.includes(piece));
 ok("No arbitrary URL or automatic retry in fallback",!nf.content_at.includes("download_url")&&!/\b(?:while|for)\b/.test(nf.content_at));
 ok("Original full-pin downstream controller check retained",nf.activation_guard.includes('check(content_at(EXECUTION_CHECKPOINT_ROOT + "/CONTROLLER.py", a["stage_commit"]),\n        a["controller"], "Prepared controller")'));
 ok("Numeric runtime literal",eq([...old.matchAll(/native311-runtime-/g)].map(x=>x[0]),[...cur.matchAll(/native311-runtime-/g)].map(x=>x[0]))&&of.install_runtime===nf.install_runtime);
 const expectedWorkflow=route(d.old_workflow.raw).replace(JSON.stringify(d.old_controller.pin),JSON.stringify(d.controller.pin));
 ok("Workflow exact fresh route and controller pin",expectedWorkflow===d.workflow.raw);
 ok("Workflow full AST and compile before native step",d.workflow.raw.includes('compile(parsed, "CONTROLLER.py", "exec", dont_inherit=True)'));
 ok("Publisher route-only derivative",route(d.old_publisher.raw)===d.publisher.raw);
 ok("Publisher exact fresh entry",d.publisher.raw.startsWith("async function activateFinite196Native42(){"));
 for(const field of ["CONTROLLER.py","MANIFEST.json","ROOT_RELEASE.json"])ok("Canonical publisher path "+field,d.publisher.raw.includes(field));
 const frozen={copied_providers:211,copied_object_bytes:120604416,new_sources:6,source_bytes:98195,drivers:6,driver_bytes:13666,public_types:19,ordered_audits:19};
 ok("Frozen six counts",eq(m.counts,frozen));
 ok("Frozen six targets",m.build_order.length===6);
 ok("Retained exact six source identities",eq(m.build_order.map(t=>t.source.git_blob),["9e7bf7114a9bd4e491359a79dbbd82b9a3c5e1bf","e86d09fba5bdea516679a243ba87e8d25156a1bd","bbc9134b4a2bbf0dbccfaf3c81218bfa85d64b4e","fd08f0e3b755b5b7fc9236ea6e03cf5097a33c1c","445d52dfd105f995f017da5082bd09c272e3063e","d9229c80caa3f744f070d78c7d75a7b9be20d6c0"]));
 const failure=J(d.failure),activation=J(d.activation);
 ok("Exact measured pre-validation failure",failure.message==="Prepared stage file"&&eq(failure.consumed_markers,[])&&failure.traceback.includes("activation_guard")&&failure.traceback.includes("content_at"));
 ok("Original published activation binds old subjects",eq(activation.controller,d.old_controller.pin)&&eq(activation.manifest,d.manifest.pin)&&activation.stage_commit==="be64ecc7dba8e9a4793262302cc0210603a711bd");
 const originalResult=J(d.original_result),inventory=J(d.original_inventory);
 ok("Actual original result exact subjects",eq(originalResult.controller,d.old_controller.pin)&&eq(originalResult.manifest,d.manifest.pin)&&eq(originalResult.inventory,d.original_inventory.pin));
 ok("Actual original sole failure member",inventory.file_count===1&&inventory.total_bytes===1143&&eq(inventory.files,[{path:"CONTROLLER_FAILURE.json",pin:d.failure.pin}]));
 ok("Result and inventory exact original route",originalResult.run_id===53289161123&&inventory.run_id===53289161123&&originalResult.head==="760eb845c3f6718937ae1630773763734cc45d65"&&inventory.head===originalResult.head);
 const orderedCalls=["activation_guard()","validate_inputs()","restore_qualified(m, providers, imports)","install_runtime(m)","invoke_original_guard("];
 ok("Original main enters failed guard before every native/data phase",orderedCalls.every((x,i)=>of.main.indexOf(x)>=0&&(i===0||of.main.indexOf(orderedCalls[i-1])<of.main.indexOf(x))));
 const spec=J(d.transport_input),inter=J(d.transport_interface),peer=J(d.semantic_peer);
 ok("Transport input seven complete immutable wrappers",spec.documents.length===7&&spec.document_count===7&&spec.document_bytes===3241653);
 for(const r of spec.documents){const map={old_controller:"old_controller",corrected_controller:"controller",frozen_manifest:"manifest",original_activation:"activation",original_failure:"failure",control_inverse:"inverse",prior_validation_result:"prior_gate_result"};ok("Exact transport role "+r.role,eq(r.pin,d[map[r.role]].pin));}
 ok("Transport selected functions exact",eq(spec.scope.selected_functions_only,["require","sha","blobsha","check","identity","request","api_json","content_at"]));
 ok("Exact transport fixture commits",spec.fixtures[0].commit==="760eb845c3f6718937ae1630773763734cc45d65"&&spec.fixtures[1].commit==="be64ecc7dba8e9a4793262302cc0210603a711bd");
 ok("Exact transport fixture full identities",eq(spec.fixtures[0].pin,d.activation.pin)&&eq(spec.fixtures[1].pin,d.old_controller.pin));
 ok("Small and large fixture sizes",spec.fixtures[0].pin.bytes===1248&&spec.fixtures[1].pin.bytes===1101688);
 ok("Transport workflow pins checker and input",d.transport_workflow.raw.includes(JSON.stringify(d.transport_checker.pin))&&d.transport_workflow.raw.includes(JSON.stringify(d.transport_input.pin)));
 ok("Transport workflow route and result marker",d.transport_workflow.raw.includes("494839-native42-transport-validation/ACTIVATE.json")&&d.transport_workflow.raw.includes("P196_NATIVE42_TRANSPORT_VERIFICATION_RESULT"));
 ok("Transport interface exact subjects",eq(inter.checker,d.transport_checker.pin)&&eq(inter.input,d.transport_input.pin)&&eq(inter.workflow,d.transport_workflow.pin)&&eq(inter.corrected_controller,d.controller.pin));
 ok("Transport preparation unentered",inter.actual_gate_invocations===0&&inter.root_is_sole_actual_invoker===true);
 ok("No fixture module or native entry installed",d.transport_checker.raw.includes('nodes.append(node)')&&d.transport_checker.raw.includes('"main", "validate_inputs", "activation_guard"')&&d.transport_checker.raw.includes('exec(compile(ast.Module(body=nodes, type_ignores=[])'));
 ok("Actual network bounded to three allowlisted GETs",d.transport_checker.raw.includes('len(NETWORK) == 3 and set(opener.cache) == set(allowed)')&&d.transport_checker.raw.includes('req.get_method() == "GET" and req.data is None'));
 ok("Exact old rejection uses actual cached metadata",d.transport_checker.raw.includes('opener.live = False')&&d.transport_checker.raw.includes('observed_error == failure["message"]'));
 ok("Whole raw HTTP and decoded fixtures preserved",inter.actual_transport_plan.raw_response_evidence_files===3&&inter.actual_transport_plan.complete_decoded_fixture_files===2);
 ok("Independent transport/caller peer retained",peer.comparisons===54&&peer.findings.length===0);
 return{schema:"P196_NATIVE42_TRANSPORT_SUCCESSOR_STATIC_V1",status:findings.length?"FINDINGS":"CLOSED_PREPARATION_PENDING_ACTUAL_TRANSPORT_AND_ROOT_RELEASE",comparisons:checks.length,checks,findings,subject:{controller:d.controller.pin,manifest:d.manifest.pin,workflow:d.workflow.pin,publisher:d.publisher.pin},retained_full_static:{checks:d.prior_static_checks.pin,comparisons:3516},retained_actual_predicate_gate:{result:d.prior_gate_result.pin,sites:1307,evaluations:4381},actual_calls:0,qualification:"Pure whole-text inverse, exact narrow transport/caller and frozen-subject checks. No Python, native or actual transport invocation."};
}