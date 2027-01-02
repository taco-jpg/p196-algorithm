function native26RootDerivative(before,rules,schema,H){
 let source=before;
 for(const rule of rules){if(typeof rule.before!=="string"||rule.before.length===0)throw Error("Empty substitution");let at=0,count=0;
  while((at=source.indexOf(rule.before,at))>=0){source=source.slice(0,at)+rule.after+source.slice(at+rule.before.length);at+=rule.after.length;count++;}
  if(count===0||(rule.once&&count!==1))throw Error("Substitution count "+rule.label+" "+count);
 }
 return{source};
}
function checkNative25ZeroEntry(d,H){
 const checks=[],eq=(n,a,b)=>{const pass=H.equal(a,b);checks.push({name:n,pass});if(!pass)throw Error(n)},yes=(n,b)=>eq(n,!!b,true),c=d.closure.data,o=d.observation.data,m=d.oldManifest.data,p=d.oldPlan.data;
 for(const[k,w]of Object.entries(d.documents))eq("Whole immutable "+k,H.textPin(w.raw),w.pin);
 eq("Root closure schema",c.schema,"P196_NATIVE25_ROOT_ZERO_ENTRY_CLOSURE_V1");eq("Root closure status",c.status,"ROOT_CLOSED_ORIGINAL_TRANSPORT_FAILURE_ZERO_SOURCE_ENTRY");eq("Root closure findings",c.findings,[]);
 eq("Original origin",c.origin,p.expected_run);
 for(const[k,w]of Object.entries({observer:d.oldObserver,plan:d.oldPlan,observer_peer:d.observerPeer,observation:d.observation,observer_receipt:d.observerReceipt,inventory:d.inventory,original_result:d.result,custody:d.custody,member_readback:d.memberReadback,failure:d.failure,physical_readback:d.evidenceReadback}))eq("Root closure "+k,c[k],w.pin);
 eq("Exact unchanged authority",c.unchanged_authority,{providers:d.providers.pin,current:d.current.pin,adoption:d.adoption.pin,ratification:d.ratification.pin});
 eq("Exact original execution",c.execution,{publisher_invocations:1,actual_native_activations:1,actual_observer_invocations:1,complete_observer_results:1,original_job_log_requests:1,actual_adopter_invocations:0,prior_source_or_type_replays:0,old_original_endpoint_requests:0});
 eq("Exact zero-entry counts",c.counts,{selected_sources:5,consumed_sources:0,source_compiler_invocations:0,imported_type_compiler_invocations:0,admitted_sources:0,rejected_sources:0,explicit_uninvoked_sources:5,unresolved_sources:0,original_members:12,original_member_bytes:146979});
 eq("Actual zero-entry observation status",o.status,"VERIFIED_PRE_ENTRY_FAILURE_ZERO_SOURCE_ENTRY");eq("Actual observation plan",o.plan,d.oldPlan.pin);eq("Actual observation findings",o.findings,[]);
 eq("Original observation origin",[o.run_id,o.job_id,o.head],[53210162018,164776929222,"0cef8340a0993190040656e2c4911c0b01500be8"]);
 eq("Actual absence of admission and completed restore",[o.complete_batch,o.restored_providers,o.selected_sources,o.admitted_candidates,o.admitted_source_count,o.admitted_full_types,o.admitted_ordered_audits,o.all_current_members_read,o.current_member_count],[false,0,5,[],0,0,0,true,12]);
 const states=m.build_order.map(t=>({index:t.index,module:t.module,source:t.source,status:"EXPLICIT_UNINVOKED",consumed:false}));
 eq("Exact original five untouched identities",o.source_dispositions,states);eq("Root exact five untouched identities",c.source_dispositions,states);
 eq("Original transport failure",[d.failure.data.error_type,d.failure.data.message,d.failure.data.consumed_markers,d.failure.data.automatic_retry_allowed],["HTTPError","HTTP Error 500: Internal Server Error",[],false]);
 yes("Original failure located in object restore",d.failure.data.traceback.includes("restore_qualified")&&d.failure.data.traceback.includes('get_blob(p["object"])'));
 eq("Complete original member count",d.inventory.data.files.length,12);yes("No compiler objects in original evidence",d.inventory.data.files.every(f=>!f.path.endsWith(".olean")));
 eq("Full current-member readback",[d.memberReadback.data.status,d.memberReadback.data.member_count,d.memberReadback.data.total_bytes],["ALL_CURRENT_MEMBER_BYTES_MATCH",12,146979]);
 eq("Full physical evidence",[d.evidenceReadback.data.status,d.evidenceReadback.data.mismatches,d.evidenceReadback.data.commit],["ALL_PATHS_MATCH",0,c.physical_checkpoint.commit]);
 eq("Actual164 exact baseline",d.providers.pin,m.baseline.actual164);eq("Current1084 exact baseline",d.current.pin,m.current_consumption.authority);
 eq("Actual baseline sizes",[d.providers.data.providers.length,d.providers.data.providers.reduce((n,r)=>n+r.object.bytes,0),d.current.data.count],[164,84910496,1084]);
 for(const t of m.build_order)yes("Still-unconsumed source "+t.module,!d.current.data.excluded_source_ids.includes(t.source.git_blob));
 eq("Previous Root control peer",d.priorControlPeer.data.status,"CLOSED_COMPACT_FINITE196_NATIVE25_CONTROL");eq("Previous Root control findings",d.priorControlPeer.data.findings,[]);
 for(const[k,w]of Object.entries({controller:d.oldController,manifest:d.oldManifest,workflow:d.oldWorkflow,publisher:d.oldPublisher}))eq("Previous Root closed "+k,d.priorControlPeer.data.subject[k],w.pin);
 return{schema:"P196_NATIVE26_ZERO_ENTRY_INPUT_CHECKS_V1",status:"ALL_EXACT_ZERO_ENTRY_AND_UNCHANGED_AUTHORITY_CHECKS_PASS",comparisons:checks.length,findings:[],checks,states};
}
function deriveNative26Recovery(d,H,D){
 const checked=checkNative25ZeroEntry(d,H),m=JSON.parse(JSON.stringify(d.oldManifest.data));
 m.schema="P196_FINITE196_NATIVE26_MANIFEST_V1";m.checkpoint_root="research/checkpoints/494839-finite196-native26";m.workflow_path=".github/workflows/research-494839-finite196-native26-once.yml";m.activation_path=m.checkpoint_root+"/ACTIVATE.json";
 Object.assign(m.baseline,{native25_zero_entry_closure:d.closure.pin,native25_zero_entry_observation:d.observation.pin,native25_zero_entry_failure:d.failure.pin,native25_zero_entry_member_readback:d.memberReadback.pin,native25_zero_entry_observer_peer:d.observerPeer.pin,native25_zero_entry_checkpoint:d.closure.data.physical_checkpoint.commit,native25_zero_entry_checkpoint_readback:d.evidenceReadback.pin});
 m.qualification+=" Native25 stopped on an original HTTP500 while restoring an already qualified provider object. Its exact awaited observer and Root closure prove all five sources explicitly uninvoked, zero source/type/compiler entry and zero consumption. Native26 is a separate Root-reviewed and Root-activated batch for the same still-unconsumed five sources. Actual164/current1084 remain literal, with Native24 data evaluations2/completions2/distinct-result1 preserved. No automatic retry, original Native25 route replay or empty Native25 adoption is created.";
 const manifestRaw=JSON.stringify(m,null,2)+"\n",manifestPin=H.textPin(manifestRaw),py=v=>v===null?"None":typeof v==="boolean"?(v?"True":"False"):typeof v==="string"?JSON.stringify(v):typeof v==="number"?String(v):Array.isArray(v)?"["+v.map(py).join(",")+"]":"{"+Object.entries(v).map(([k,x])=>JSON.stringify(k)+":"+py(x)).join(",")+"}";
 const block='    zero25 = json.loads(get_blob(m["baseline"]["native25_zero_entry_closure"]))\n    require(zero25 == '+py(d.closure.data)+', "Exact Root-closed original Native25 zero-entry history; authority unchanged")\n';
 const ctl=D.exactTextDerivative(d.oldController.raw,[{label:"Fresh current runtime namespace",before:"native25",after:"native26"},{label:"Fresh current schema namespace",before:"NATIVE25",after:"NATIVE26"},{label:"Exact recovery manifest",before:d.oldController.raw.match(/^MANIFEST_PIN=.+$/m)[0],after:"MANIFEST_PIN="+JSON.stringify(manifestPin),once:true},{label:"Separate full original zero-entry closure",before:'    require(m["counts"] == EXPECTED_COUNTS, "Frozen complete batch counts")',after:block+'    require(m["counts"] == EXPECTED_COUNTS, "Frozen complete batch counts")',once:true}],"P196_NATIVE26_WHOLE_CONTROLLER_INVERSE_V1",H);
 const workflow=D.exactTextDerivative(d.oldWorkflow.raw,[{label:"Fresh first-only workflow namespace",before:"native25",after:"native26"},{label:"Exact current controller bootstrap",before:d.oldWorkflow.raw.match(/^          pin=.+$/m)[0],after:"          pin="+JSON.stringify(H.textPin(ctl.source)),once:true}],"P196_NATIVE26_WHOLE_WORKFLOW_INVERSE_V1",H);
 const publisher=D.exactTextDerivative(d.oldPublisher.raw,[{label:"New explicit publisher entry",before:"Native25",after:"Native26"},{label:"Fresh activation state and paths",before:"native25",after:"native26"},{label:"Fresh activation schema",before:"NATIVE25",after:"NATIVE26"}],"P196_NATIVE26_WHOLE_PUBLISHER_INVERSE_V1",H);
 const defs=s=>{const a=[...s.matchAll(/^def (\w+)\(/gm)];return Object.fromEntries(a.map((v,i)=>[v[1],s.slice(v.index,i+1<a.length?a[i+1].index:s.length)]));},old=defs(d.oldController.raw),cur=defs(ctl.source),functions=Object.keys(old).map(name=>({name,literal:old[name]===cur[name],before:H.textPin(old[name]),after:H.textPin(cur[name])}));
 for(const name of ["invoke_original_guard","import_type_audit","install_fresh_object","install_runtime","audits","get_blob"])if(old[name]!==cur[name])throw Error("Inherited proof/runtime/object gate changed: "+name);
 const mark='    available = {p["module"] for p in providers}';
 if(old.validate_inputs.slice(old.validate_inputs.indexOf(mark))!==cur.validate_inputs.slice(cur.validate_inputs.indexOf(mark)))throw Error("Source/type intake loop changed");
 if(!H.equal(m.build_order,d.oldManifest.data.build_order)||!H.equal(m.current_consumption,d.oldManifest.data.current_consumption)||!H.equal(m.counts,d.oldManifest.data.counts))throw Error("Fixed cohort or unchanged authority changed");
 return{manifest:m,manifestRaw,manifestPin,controller:ctl,workflow,publisher,functions,zero_entry_block:block,zero_entry_checks:checked,native_invocations:0,observer_invocations:0,adopter_invocations:0,original_endpoint_requests:0,activation_or_ref_actions:0};
}
function checkNative26RecoveryPacket(d,H,D){
 const b=deriveNative26Recovery(d,H,D),checks=[...b.zero_entry_checks.checks],eq=(name,a,z)=>checks.push({name,pass:H.equal(a,z)}),yes=(name,v)=>eq(name,!!v,true),m=d.primary.manifest.data,old=d.oldManifest.data;
 for(const[k,w]of Object.entries(d.primary))eq("Whole current "+k,H.textPin(w.raw),w.pin);
 eq("Reconstructed manifest",d.primary.manifest.raw,b.manifestRaw);eq("Reconstructed controller",d.primary.controller.raw,b.controller.source);eq("Reconstructed workflow",d.primary.workflow.raw,b.workflow.source);eq("Reconstructed publisher",d.primary.publisher.raw,b.publisher.source);
 eq("Unchanged five-source complete tuples",m.build_order,old.build_order);eq("Unchanged complete public-type audit map",m.public_type_audits_by_module,old.public_type_audits_by_module);
 for(const k of ["counts","current_consumption","runtime","official_sdk_modules","sdk_provenance","limits","preservation","source_checkpoints","current_parent_qualification"])eq("Exact retained manifest field "+k,m[k],old[k]);
 for(const[k,v]of Object.entries(old.baseline))eq("Exact retained baseline "+k,m.baseline[k],v);
 eq("No fabricated Native25 adoption",Object.keys(m.baseline).filter(k=>/^native25_adoption$|^actual165$|^current1085$/.test(k)),[]);
 eq("Exact new baseline keys",Object.keys(m.baseline).filter(k=>!(k in old.baseline)).sort(),["native25_zero_entry_closure","native25_zero_entry_observation","native25_zero_entry_failure","native25_zero_entry_member_readback","native25_zero_entry_observer_peer","native25_zero_entry_checkpoint","native25_zero_entry_checkpoint_readback"].sort());
 eq("Only six primary identity fields differ",Object.keys(old).filter(k=>!H.equal(old[k],m[k])).sort(),["schema","checkpoint_root","workflow_path","activation_path","baseline","qualification"].sort());
 eq("Exact source types audits and unchanged providers",m.counts,{copied_providers:164,copied_object_bytes:84910496,new_sources:5,source_bytes:70465,drivers:5,driver_bytes:6728,public_types:12,ordered_audits:12});
 for(const[name,w]of Object.entries(d.inverses)){
  const inv=w.data;eq(name+" whole inverse bytes",H.textPin(w.raw),w.pin);let f=inv.before_utf8;
  for(const e of inv.ordered_edits){eq(name+" forward span "+checks.length,f.slice(e.at_utf16,e.at_utf16+e.before.length),e.before);f=f.slice(0,e.at_utf16)+e.after+f.slice(e.at_utf16+e.before.length);}
  eq(name+" complete forward",f,inv.after_utf8);eq(name+" complete after identity",H.textPin(f),inv.after);let r=inv.after_utf8;
  for(const e of [...inv.ordered_edits].reverse()){eq(name+" reverse span "+checks.length,r.slice(e.at_utf16,e.at_utf16+e.after.length),e.after);r=r.slice(0,e.at_utf16)+e.before+r.slice(e.at_utf16+e.after.length);}
  eq(name+" complete inverse",r,inv.before_utf8);eq(name+" complete before identity",H.textPin(r),inv.before);
 }
 eq("All29 exact function identities",b.functions.length,29);eq("24 literal function bodies",b.functions.filter(x=>x.literal).length,24);
 eq("Only five namespace or zero-entry metadata functions differ",b.functions.filter(x=>!x.literal).map(x=>x.name).sort(),["write_api","activation_guard","validate_inputs","main","preserve_current_evidence"].sort());
 for(const f of b.functions.filter(x=>x.literal))eq("Literal inherited function "+f.name,f.before,f.after);
 const defs=s=>{const a=[...s.matchAll(/^def (\w+)\(/gm)];return Object.fromEntries(a.map((v,i)=>[v[1],s.slice(v.index,i+1<a.length?a[i+1].index:s.length)]));},before=defs(d.oldController.raw),after=defs(d.primary.controller.raw),mark='    available = {p["module"] for p in providers}';
 eq("Full source/type intake loop literal",after.validate_inputs.slice(after.validate_inputs.indexOf(mark)),before.validate_inputs.slice(before.validate_inputs.indexOf(mark)));
 yes("Only separate closed zero-entry history is inserted",after.validate_inputs.includes(b.zero_entry_block));
 const ctl=d.primary.controller.raw,wf=d.primary.workflow.raw,pub=d.primary.publisher.raw;
 yes("Frozen manifest pin",ctl.includes("MANIFEST_PIN="+JSON.stringify(d.primary.manifest.pin)));yes("Same consumption count",ctl.includes("CURRENT_CONSUMED_COUNT=1084"));
 yes("Whole new history identity",ctl.includes('m["baseline"]["native25_zero_entry_closure"]'));
 yes("Historical Native24 data recovery remains literal",ctl.includes('"actual_adopter_invocations": 2')||ctl.includes('"actual_adopter_invocations":2'));
 yes("First run and attempt workflow",wf.includes("github.run_attempt == 1 && github.run_number == 1"));
 yes("Exact bootstrap controller",wf.includes("pin="+JSON.stringify(d.primary.controller.pin)));
 yes("Always preserve current evidence",wf.includes("if: always()")&&wf.includes("actions/upload-artifact@v4"));
 yes("Exact current temp path",wf.includes('p196-finite196-native26-controller.py").write_bytes(raw)')&&wf.includes('python3 "$RUNNER_TEMP/p196-finite196-native26-controller.py"'));
 yes("Publisher actual-parent absent activation",pub.includes('x.name==="ACTIVATE.json"')&&pub.includes("parent_sha:head")&&pub.includes("stage_commit:head"));
 yes("Publisher nonforced expected-head CAS",pub.includes("expected_sha:head")&&pub.includes("force:false"));
 yes("Flat release consumer literal",pub.includes(d.flat_release.predicate_utf8));
 for(const k of ["flat_pass","nested_rejected","missing_rejected","wrong_workflow_rejected","fixture_only","literal_predicate_preserved"])eq("Exact flat-release fixture "+k,d.flat_release[k],true);
 yes("Publisher syntax only",(()=>{try{new Function(pub);return true;}catch{return false;}})());
 const findings=checks.filter(x=>!x.pass);
 return{schema:"P196_NATIVE26_COMPLETE_RECOVERY_CONTROL_CHECKS_V1",status:findings.length?"FINDINGS":"ALL_EXACT_STATIC_CHECKS_PASS",comparisons:checks.length,findings,checks,actual_native_invocations:0,actual_observer_invocations:0,actual_adopter_invocations:0,original_endpoint_requests:0,publisher_invocations:0,ref_actions:0};
}

function reviewNative26Root(d,I,H){
 const D={exactTextDerivative:native26RootDerivative},r=checkNative26RecoveryPacket(d,H,D),base=r.comparisons,eq=(name,a,b)=>r.checks.push({name:"ROOT "+name,pass:H.equal(a,b)}),ck=(n,v)=>eq(n,!!v,true);
 for(const[k,w]of Object.entries(d.primary)){eq("interface "+k,I.subject[k],w.pin);eq("inverse current whole "+k,[d.inverses[k].data.after_utf8,d.inverses[k].data.after],[w.raw,w.pin]);}
 for(const[k,n]of [["controller","oldController"],["manifest","oldManifest"],["workflow","oldWorkflow"],["publisher","oldPublisher"]])eq("inverse original whole "+k,[d.inverses[k].data.before_utf8,d.inverses[k].data.before],[d[n].raw,d[n].pin]);
 const E=d.inverses.controller.data.ordered_edits;
 eq("exact16 controller regions",E.length,16);
 eq("six lower identities",E.slice(0,6).map(e=>[e.before,e.after]),Array.from({length:6},()=>["native25","native26"]));
 eq("eight upper identities",E.slice(6,14).map(e=>[e.before,e.after]),Array.from({length:8},()=>["NATIVE25","NATIVE26"]));
 eq("manifest constant",E[14].after,"MANIFEST_PIN="+JSON.stringify(d.primary.manifest.pin));
 const py=v=>v===null?"None":typeof v==="boolean"?(v?"True":"False"):typeof v==="string"?JSON.stringify(v):typeof v==="number"?String(v):Array.isArray(v)?"["+v.map(py).join(",")+"]":"{"+Object.entries(v).map(([k,x])=>JSON.stringify(k)+":"+py(x)).join(",")+"}";
 const oldline='    require(m["counts"] == EXPECTED_COUNTS, "Frozen complete batch counts")',block='    zero25 = json.loads(get_blob(m["baseline"]["native25_zero_entry_closure"]))\n    require(zero25 == '+py(d.closure.data)+', "Exact Root-closed original Native25 zero-entry history; authority unchanged")\n';
 eq("unchanged insertion anchor",E[15].before,oldline);eq("complete exact closure inserted",E[15].after,block+oldline);
 const funcs=s=>{const ms=[...s.matchAll(/^def (\w+)\(/gm)];return Object.fromEntries(ms.map((m,i)=>[m[1],s.slice(m.index,i+1<ms.length?ms[i+1].index:s.length)]));},old=funcs(d.oldController.raw),cur=funcs(d.primary.controller.raw);
 for(const name of ["require","sha","blobsha","check","save","strings","transport_event","request","download","imports_of","install_runtime","audits","api_json","get_blob","content_at","invoke_original_guard","import_type_audit","install_fresh_object","identity","encode_json","select_path","emit_cloud_files","publish_blob","restore_qualified"])eq("literal inherited gate "+name,cur[name],old[name]);
 eq("validator exact old plus closed history",cur.validate_inputs,old.validate_inputs.replaceAll("native25","native26").replaceAll("NATIVE25","NATIVE26").replace(oldline,block+oldline));
 eq("publisher only namespace changes",d.primary.publisher.raw,d.oldPublisher.raw.replaceAll("native25","native26").replaceAll("Native25","Native26").replaceAll("NATIVE25","NATIVE26"));
 const m=d.primary.manifest.data,prior=d.oldManifest.data;
 eq("all five complete source API peer driver rows literal",m.build_order,prior.build_order);
 eq("unchanged current parent qualification",m.current_parent_qualification,prior.current_parent_qualification);
 eq("no new consumption",m.current_consumption,prior.current_consumption);
 eq("twelve complete type audits",m.build_order.map(x=>[x.public_type_audit.public_type_count,x.audits.length]),[[2,2],[3,3],[2,2],[2,2],[3,3]]);
 eq("authority unchanged tuple",d.closure.data.unchanged_authority,{providers:d.providers.pin,current:d.current.pin,adoption:d.adoption.pin,ratification:d.ratification.pin});
 eq("zero-entry source fate",d.closure.data.source_dispositions,m.build_order.map(x=>({index:x.index,module:x.module,source:x.source,status:"EXPLICIT_UNINVOKED",consumed:false})));
 eq("one original observer and no adopter",[d.closure.data.execution.actual_observer_invocations,d.closure.data.execution.complete_observer_results,d.closure.data.execution.actual_adopter_invocations,d.closure.data.execution.original_job_log_requests],[1,1,0,1]);
 eq("peer consumer",I.root_peer_required,{status:"CLOSED_COMPACT_FINITE196_NATIVE26_CONTROL",subject:Object.fromEntries(Object.entries(d.primary).map(([k,w])=>[k,w.pin])),findings:[]});
 eq("activation source type audit counts",[I.activation_contract.source_count,I.activation_contract.full_public_type_count,I.activation_contract.ordered_audit_count],[5,12,12]);
 ck("first new run only",I.activation_contract.automatic_retry_allowed===false&&d.primary.workflow.raw.includes("github.run_attempt == 1 && github.run_number == 1"));
 ck("nonforced actual-parent publication",d.primary.publisher.raw.includes("expected_sha:head")&&d.primary.publisher.raw.includes("force:false")&&d.primary.publisher.raw.includes('status!=="ALL_PATHS_MATCH"'));
 ck("only new ACTIVATE mutation",d.primary.publisher.raw.includes('const entries=[{path:root+"/ACTIVATE.json",mode:"100644",type:"blob",sha:ap.git_blob}]'));
 for(const k of ["controller","manifest","workflow"])eq("flat release "+k,I.root_release_required[k],d.primary[k].pin);
 eq("flat release status",I.root_release_required.status,"ROOT_RELEASED_FIXED_FRESH_SOURCE_NATIVE_BATCH");
 r.schema="P196_NATIVE26_ROOT_RECOVERY_CONTROL_CHECKS_V1";r.comparisons=r.checks.length;r.independent_root_checks=r.comparisons-base;r.findings=r.checks.filter(x=>!x.pass);r.status=r.findings.length?"FINDINGS":"ALL_EXACT_STATIC_CHECKS_PASS";return r;
}
