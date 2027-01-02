function checkNative45ExecutionOnly(I,H){
 const checks=[],findings=[];
 const eq=(a,b)=>H.equal(a,b);
 const need=(v,label)=>{checks.push({label,pass:!!v});if(!v)findings.push(label);};
 const names=Object.keys(I.documents).sort(),d={};
 for(const k of names){const w=I.documents[k];need(eq(H.textPin(w.raw),w.pin),"whole input "+k);d[k]=w;}
 const j=k=>JSON.parse(d[k].raw),c=d.controller.raw,o=d.prior_controller.raw,m=j("manifest"),iv=j("inverse"),route=j("routing_inverse");
 need(eq(iv.before,d.prior_controller.pin)&&eq(iv.after,d.controller.pin),"inverse whole subjects");
 need(eq(iv.frozen_manifest,d.manifest.pin),"frozen manifest exact");
 need(iv.regions.length===13,"exact thirteen route regions");
 let f=o;for(const r of iv.regions){need(f.slice(r.start_utf16,r.start_utf16+r.before.length)===r.before,"forward "+r.name);f=f.slice(0,r.start_utf16)+r.after+f.slice(r.start_utf16+r.before.length);}
 need(f===c,"whole forward");
 let b=c;for(const r of [...iv.regions].reverse()){need(b.slice(r.start_utf16,r.start_utf16+r.after.length)===r.after,"reverse "+r.name);b=b.slice(0,r.start_utf16)+r.before+b.slice(r.start_utf16+r.after.length);}
 need(b===o,"whole reverse");
 const ft=(s,n)=>{const start=s.indexOf("\ndef "+n+"(")+1;if(!start)throw Error(n);const end=s.indexOf("\ndef ",start);return s.slice(start,end<0?s.length:end);};
 const literal=["require","sha","blobsha","identity","check","save","imports_of","get_blob","select_path","validate_inputs","content_at","install_runtime","invoke_original_guard","import_type_audit","install_fresh_object","restore_qualified","audits"];
 for(const n of literal)need(ft(c,n)===ft(o,n),"literal function "+n);
 const proofNames=["REPO","WORKFLOW_PATH","CHECKPOINT_ROOT","ACTIVATION_PATH","MANIFEST_PIN","EXPECTED_COUNTS","CURRENT_CONSUMED_COUNT","EXPECTED_RUNTIME","OFFICIAL_SDK_MODULES"];
 for(const n of proofNames){const re=new RegExp("^"+n+"=.*$","m");need(c.match(re)?.[0]===o.match(re)?.[0],"literal proof constant "+n);}
 need(c.includes('EXECUTION_WORKFLOW_PATH=".github/workflows/research-494839-finite196-native45-once.yml"'),"fresh execution workflow");
 need(c.includes('EXECUTION_CHECKPOINT_ROOT="research/checkpoints/494839-finite196-native45"'),"fresh execution checkpoint");
 need((c.match(/native311-runtime-/g)||[]).length===(o.match(/native311-runtime-/g)||[]).length,"numeric311 runtime unchanged");
 need(ft(c,"activation_guard")===ft(o,"activation_guard").replaceAll("NATIVE44","NATIVE45"),"literal activation consumer only namespace");
 need(eq(route.workflow.before,d.prior_workflow.pin)&&eq(route.workflow.after,d.workflow.pin),"workflow inverse subjects");
 need(route.workflow.before_utf8===d.prior_workflow.raw&&route.workflow.after_utf8===d.workflow.raw,"workflow complete inverse bodies");
 need(d.workflow.raw===d.prior_workflow.raw.replaceAll("native44","native45").replaceAll("NATIVE44","NATIVE45").replace(JSON.stringify(d.prior_controller.pin),JSON.stringify(d.controller.pin)),"workflow only fresh routes and controller pin");
 need(eq(route.publisher.before,d.prior_publisher.pin)&&eq(route.publisher.after,d.publisher.pin),"publisher inverse subjects");
 need(route.publisher.before_utf8===d.prior_publisher.raw&&route.publisher.after_utf8===d.publisher.raw,"publisher complete inverse bodies");
 const pub=d.publisher.raw,start=pub.indexOf('if(name==="peer"){'),end=pub.indexOf('return{name,path,pin:got};',start);
 need(start>0&&end>start,"bounded publisher peer consumer");
 const peerGuard=pub.slice(start,end);
 for(const token of ['peer.status!=="CLOSED_COMPACT_FINITE196_NATIVE45_CONTROL"','!peer.subject','controller:load("finite196_native45_controller_pin")','manifest:load("finite196_native45_manifest_pin")','workflow:load("finite196_native45_workflow_pin")','H.equal(peer.subject[k],bindings[k])','!Array.isArray(peer.findings)||peer.findings.length!==0'])need(peerGuard.includes(token),"publisher peer gate "+token);
 need(pub.indexOf(peerGuard)<pub.indexOf('IO.put("finite196_native45_activation"'),"peer check precedes first activation put");
 need((pub.slice(0,start)+pub.slice(end)).replaceAll("Native45","Native44").replaceAll("native45","native44").replaceAll("NATIVE45","NATIVE44")===d.prior_publisher.raw,"publisher remainder literal except routes");
 need(pub.includes('release.status!=="ROOT_RELEASED_FIXED_FRESH_SOURCE_NATIVE_BATCH"'),"flat release guard retained");
 const gr=j("gate_receipt"),g=j("gate_result"),z=j("zero44"),fail=j("failure44"),p=j("peer44");
 need(eq(gr.controller,d.prior_controller.pin)&&eq(gr.manifest,d.manifest.pin),"actual passed validation subject");
 need(eq(gr.result,d.gate_result.pin),"whole actual data result");
 need(gr.status==="ACTUAL_COMPLETE_DATA_VALIDATION_PASS"&&gr.closed===true,"actual validation closed");
 need(gr.require_evaluations===6998&&gr.require_sites===2326&&gr.unvisited_require_sites===0&&gr.failed_require_evaluations===0&&gr.cache_misses===0,"actual full predicates complete");
 need(gr.source_compiler_invocations===0&&gr.type_compiler_invocations===0&&gr.native_controller_invocations===0,"data gate no native invocation");
 need(g.status==="PASS_COMPLETE_PINNED_VALIDATION"&&g.findings.length===0,"whole data result pass");
 need(g.cases.length===1&&eq(g.cases[0].controller,d.prior_controller.pin)&&eq(g.cases[0].manifest,d.manifest.pin),"actual data case exact original controller and frozen manifest");
 need(eq(z.controller,d.prior_controller.pin)&&eq(z.manifest,d.manifest.pin)&&eq(z.peer,d.peer44.pin),"closed44 exact control origin");
 need(eq(z.failure,d.failure44.pin),"closed44 exact failure");
 need(z.status==="CLOSED_ACTIVATION_METADATA_FAILURE_ALL_TEN_SOURCES_UNENTERED","closed44 no-entry status");
 need(fail.message==="Independent executable control peer"&&fail.consumed_markers.length===0,"measured original failure");
 need(p.status==="DISTINCT_STATIC_REVIEW_CLOSED_PENDING_DATA_ONLY_PYTHON_GATE"&&p.status!=="CLOSED_COMPACT_FINITE196_NATIVE44_CONTROL","old peer status reproduced as incompatible");
 need(eq(p.subject.controller,d.prior_controller.pin)&&eq(p.subject.manifest,d.manifest.pin)&&eq(p.subject.workflow,d.prior_workflow.pin)&&p.findings.length===0,"all other old peer fields exact");
 for(const k of ["complete_validation_calls_in_native","source_compiler_invocations","imported_type_compiler_invocations","provider_restores","runtime_installs","consumed_markers"])need(z.actual[k]===0,"closed44 zero "+k);
 need(z.unentered_sources.length===m.build_order.length&&m.build_order.length===10,"all ten unentered retained");
 for(let i=0;i<m.build_order.length;i++){const r=m.build_order[i],q=z.unentered_sources[i];need(r.module===q.module,"same subject "+i);need(eq(r.source,q.source),"same source "+i);need(eq(r.public_type_audit.source,q.driver),"same full-type driver "+i);}
 need(m.counts.public_types===33&&m.counts.ordered_audits===33&&m.counts.source_bytes===87839&&m.counts.driver_bytes===19981,"same complete type/audit counts");
 need(m.counts.copied_providers===221&&m.counts.copied_object_bytes===127649712&&z.authority_unchanged.source_exclusions===1171,"same actual authority counts");
 need(eq(z.data_gate_pass_retained,d.gate_receipt.pin),"closed44 retains genuine passed data gate");
 return{schema:"P196_NATIVE45_EXECUTION_ONLY_STATIC_RESULT_V1",status:findings.length?"FINDINGS":"PASS_EXACT_EXECUTION_ROUTE_SUCCESSOR",controller:d.controller.pin,manifest:d.manifest.pin,validation_function:H.textPin(ft(c,"validate_inputs")),comparisons:checks.length,checks,findings,whole_documents:names.length,whole_document_bytes:names.reduce((n,k)=>n+d[k].pin.bytes,0),retained_actual_gate:d.gate_result.pin,closed_zero_entry44:d.zero44.pin,actual_invocations:0};
}