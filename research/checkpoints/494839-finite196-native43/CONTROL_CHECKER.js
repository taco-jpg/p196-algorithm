function checkFinite196Native43Controls(input,H){
 const d=input.documents,checks=[],findings=[];
 const eq=(a,b)=>H.equal(a,b),test=(name,ok)=>{checks.push({name,ok:!!ok});if(!ok)findings.push(name);},J=k=>JSON.parse(d[k].raw),pin=k=>d[k].pin;
 for(const k of Object.keys(d).sort())test("whole pinned document "+k,eq(H.textPin(d[k].raw),d[k].pin));
 const old=d.prior_controller.raw,cur=d.controller.raw,m=J("manifest"),pm=J("prior_manifest"),inv=J("controller_inverse");
 const fn=(s,n)=>{const a=s.indexOf("def "+n+"(");if(a<0)throw Error(n);const b=s.indexOf("\ndef ",a+5);return s.slice(a,b<0?undefined:b);};
 const repl=(s)=>s.replace(/native42(?![0-9])/g,"native43").replace(/NATIVE42(?![0-9])/g,"NATIVE43");
 let f=old;for(const[rn,r]of inv.regions.entries()){test("inverse forward region "+rn,f.slice(r.start_utf16,r.start_utf16+r.before.length)===r.before);f=f.slice(0,r.start_utf16)+r.after+f.slice(r.start_utf16+r.before.length);}
 test("whole forward controller",f===cur);let b=cur;for(const r of [...inv.regions].reverse()){test("inverse backward "+r.name,b.slice(r.start_utf16,r.start_utf16+r.after.length)===r.after);b=b.slice(0,r.start_utf16)+r.before+b.slice(r.start_utf16+r.after.length);}test("whole reverse controller",b===old);
 test("exact seventeen regions",inv.regions.length===17);test("whole inverse identities",eq(inv.before,pin("prior_controller"))&&eq(inv.after,pin("controller"))&&eq(inv.manifest,pin("manifest")));
 for(const n of ["require","sha","blobsha","check","save","strings","transport_event","request","download","imports_of","install_runtime","audits","api_json","get_blob","content_at","invoke_original_guard","import_type_audit","install_fresh_object","identity","encode_json","select_path","emit_cloud_files","publish_blob"])test("literal function "+n,fn(old,n)===fn(cur,n));
 test("activation namespace only",repl(fn(old,"activation_guard"))===fn(cur,"activation_guard"));
 test("restore origin label only",fn(old,"restore_qualified").replace("COPIED_ACTUAL211_EXISTING_SCOPE_NO_REEXECUTION","COPIED_ACTUAL214_EXISTING_SCOPE_NO_REEXECUTION")===fn(cur,"restore_qualified"));
 test("main output namespace only",repl(fn(old,"main"))===fn(cur,"main"));test("preservation output namespace only",repl(fn(old,"preserve_current_evidence"))===fn(cur,"preserve_current_evidence"));
 test("publication user agent only",repl(fn(old,"write_api"))===fn(cur,"write_api"));
 const ov=fn(old,"validate_inputs"),cv=fn(cur,"validate_inputs"),generic='    available = {p["module"] for p in providers}';
 test("complete generic intake gate literal",ov.slice(ov.indexOf(generic))===cv.slice(cv.indexOf(generic)));
 for(const [role,field]of [["authority_block","block"],["physical_block","physical_checkpoint_block"],["selection_block","fixed_selection_block"]]){test("whole inserted "+role,cv.split(d[role].raw).length===2);test("manifest "+role,eq(m.authority_component[field],pin(role)));}
 const pre='    prior_manifest41 = json.loads(get_blob(m["baseline"]["native42_original_manifest"]))\n';
 test("exact frozen proof manifest preload",cv.split(pre).length===2&&cv.indexOf(pre)<cv.indexOf('    providers41 ='));
 test("frozen original proof manifest pin",eq(m.baseline.native42_original_manifest,pin("prior_manifest")));
 test("seven old selection freezes",inv.historical_selection_freezes.length===7&&inv.historical_selection_freezes.every(r=>r.count===1));
 const sr=inv.regions.find(r=>r.name==="freeze exact historical selection and add actual214 authority");let frozen=sr.before;for(const r of inv.historical_selection_freezes){test("unique frozen reference "+r.before,frozen.split(r.before).length===2);frozen=frozen.replace(r.before,r.after);}
 test("complete authority and selection composition",sr.after===frozen+d.authority_block.raw+d.physical_block.raw+d.selection_block.raw);
 test("literal native311 runtime",fn(cur,"install_runtime")===fn(old,"install_runtime")&&cur.includes("/native311-runtime-")&&!cur.includes("/native431-runtime-"));
 const expectedCounts={copied_providers:214,copied_object_bytes:123699920,new_sources:9,source_bytes:98758,drivers:9,driver_bytes:20137,public_types:23,ordered_audits:23};
 test("exact count table",eq(m.counts,expectedCounts));test("manifest route",m.schema==="P196_FINITE196_NATIVE43_MANIFEST_V1"&&m.checkpoint_root==="research/checkpoints/494839-finite196-native43"&&m.workflow_path===".github/workflows/research-494839-finite196-native43-once.yml"&&m.activation_path===m.checkpoint_root+"/ACTIVATE.json");
 test("controller current manifest",cur.includes("MANIFEST_PIN="+JSON.stringify(pin("manifest"))));test("controller counts",cur.includes("EXPECTED_COUNTS="+JSON.stringify(expectedCounts)));test("current exclusions constant",cur.includes("\nCURRENT_CONSUMED_COUNT=1163\n"));
 for(const k of ["runtime","official_sdk_modules","sdk_provenance","limits","preservation"])test("unchanged manifest "+k,eq(m[k],pm[k]));
 for(const[k,v]of Object.entries(pm.baseline))test("historical baseline literal "+k,eq(m.baseline[k],v));
 const nb=J("authority_baseline");for(const[k,v]of Object.entries(nb))test("current authority role "+k,eq(m.baseline[k],v));
 for(const k of Object.keys(pm).filter(k=>k.startsWith("historical_")||/zero_entry_history$/.test(k)))test("retained historical manifest "+k,eq(m[k],pm[k]));
 for(const [field,suffix]of [["current_parent_qualification","current_parent_qualification"],["current_source_metadata_adjuncts","source_metadata_adjuncts"],["authority_component","authority_component"],["qualification","qualification"],["validation_data_preflight","complete_validation_preflight"],["source_packet_checkpoint","source_packet_checkpoint"]])test("frozen old41 metadata "+field,eq(m["historical_native41_"+suffix],pm[field]));
 const providers=J("providers214").providers,prior=J("providers211").providers,current=J("current1163"),adopt=J("adoption42");
 test("actual provider counts",providers.length===214&&prior.length===211);for(let i=0;i<211;i++)test("complete first211 row "+i,eq(providers[i],prior[i]));
 test("actual total object bytes",providers.reduce((a,p)=>a+p.object.bytes,0)===123699920);
 test("actual42 three additions",adopt.source_and_type_admissions.length===3&&adopt.provider_count_after_admission===214);
 test("actual42 nine complete types",adopt.source_and_type_admissions.reduce((s,r)=>s+r.public_types,0)===9&&adopt.source_and_type_admissions.every(r=>r.public_types===r.ordered_source_audits.length&&r.public_types===r.ordered_type_audits.length));
 test("actual current1163",current.count===1163&&current.excluded_source_ids.length===1163&&eq(m.current_consumption,{authority:pin("current1163"),count:1163,excluded_source_ids:current.excluded_source_ids}));
 const fixed=J("fixed_nine");test("fixed nine exact whole rows",eq(fixed.build_order,m.build_order)&&eq(fixed.counts,m.counts));
 const available=new Set(providers.map(p=>p.module)),selected=new Set(),consumed=new Set(current.excluded_source_ids);
 const imports=s=>[...s.matchAll(/^import\s+([A-Za-z0-9_.]+)\s*$/gm)].map(x=>x[1]);
 const audits=(s,ns)=>[...s.matchAll(/^#print axioms\s+([^\s]+)/gm)].map(x=>x[1].includes(".")?x[1]:ns+"."+x[1]);
 const select=(o,path)=>path.reduce((v,k)=>v[k],o);
 const explicitBinderType=decl=>{const proof=decl.indexOf(" := by");if(proof<0)return null;const header=decl.slice(0,proof).replace(/^theorem\s+\S+\s*/,"");const at=header.indexOf(" :\n");if(at<0||header.indexOf(" :\n",at+1)>=0)return null;return "∀ "+header.slice(0,at)+","+header.slice(at+2);};
 let fullTypes=0,fullAudits=0,sb=0,db=0;
 for(let i=0;i<m.build_order.length;i++){
  const t=m.build_order[i],s=d["source_"+i],driver=d["driver_"+i],api=J("API_"+i),peer=J("peer_"+i),pt=t.public_type_audit;
  test("target index role "+i,t.index===i&&t.role==="new_guard_source"&&t.peer_identity_layout==="SUBJECT");
  test("target fresh source "+i,!consumed.has(t.source.git_blob)&&!available.has(t.module)&&!selected.has(t.source.git_blob));
  test("source driver pin "+i,eq(t.source,s.pin)&&eq(pt.source,driver.pin));test("API peer pin "+i,eq(t.api,pin("API_"+i))&&eq(t.peer,pin("peer_"+i)));
  test("canonical paths "+i,t.relative_source===t.module.replace(/\./g,"/")+".lean"&&pt.relative_source===t.module.replace(/\./g,"/")+"ImportedPublicTypes.lean");
  test("source imports "+i,eq(imports(s.raw),t.imports));test("driver one import "+i,eq(imports(driver.raw),[t.module]));
  test("topological import closure "+i,t.imports.every(x=>available.has(x)||m.official_sdk_modules.includes(x)));
  test("API complete identities "+i,api.subject.module===t.module&&eq(api.subject.source,t.source)&&eq(api.subject.driver,pt.source));
  test("whole source and driver text "+i,select(api,t.api_source_text_path)===s.raw&&select(api,t.api_driver_text_path)===driver.raw);
  test("distinct peer current identity "+i,peer.status===t.peer_status&&eq(select(peer,t.peer_findings_check.path),t.peer_findings_check.expected)&&eq(peer.subject.source,t.source)&&eq(peer.subject.driver,pt.source)&&eq(peer.subject.API,t.api));
  test("complete public type count "+i,api.public_types.length===pt.public_type_count);
  test("audit alias or literal exact "+i,eq(select(api,t.api_ordered_audits_path),t.audits));
  test("full source and driver audit text "+i,eq(audits(s.raw,t.namespace),t.audits)&&eq(audits(driver.raw,t.namespace),t.audits)&&eq(pt.audits,t.audits));
  test("forbidden proof tokens absent "+i,!/\b(?:sorry|admit|native_decide)\b|^\s*(?:axiom|constant)\b/m.test(s.raw+"\n"+driver.raw));
  test("one complete driver map "+i,eq(m.public_type_audits_by_module[t.module],pt));
  test("driver full example count "+i,(driver.raw.match(/^example\b/gm)||[]).length===pt.public_type_count);
  for(const [j,p]of api.public_types.entries()){test("full reviewed type "+i+"/"+j,typeof p.complete_source_type==="string"&&p.complete_source_type.length>0&&(s.raw.includes(p.complete_source_type)||explicitBinderType(s.raw.slice(p.source_start_utf16,p.source_end_utf16))===p.complete_source_type));test("full imported example "+i+"/"+j,typeof p.complete_imported_example==="string"&&driver.raw.includes(p.complete_imported_example));test("reviewed audit owner "+i+"/"+j,t.audits[j]===p.qualified_name);}
  selected.add(t.source.git_blob);available.add(t.module);fullTypes+=api.public_types.length;fullAudits+=t.audits.length;sb+=s.pin.bytes;db+=driver.pin.bytes;
 }
 test("nine complete sources",m.build_order.length===9&&selected.size===9);test("all source/type/audit byte totals",fullTypes===23&&fullAudits===23&&sb===98758&&db===20137);
 test("truthful Caps token",m.build_order[6].peer_status==="CLOSED_STATIC_COMPLETE_API_NATIVE_PENDING");test("truthful Sign token",m.build_order[7].peer_status==="CLOSED_COMPLETE_SOURCE_API_NATIVE_PENDING");
 for(const p of providers.slice(211))test("admitted42 copied only "+p.module,!m.build_order.some(t=>t.module===p.module||t.source.git_blob===p.source.git_blob));

 const q=J("supplier_qualification");test("current supplier pin",eq(m.current_parent_qualification,pin("supplier_qualification")));
 test("whole supplier summary",q.schema==="P196_NATIVE43_ACTUAL214_SUPPLIER_QUALIFICATION_V1"&&q.status==="CHECKED_METADATA_ONLY_ACTUAL214_SUPPLIER_JOIN"&&q.comparisons===1166&&q.findings.length===0&&q.checks.length===1166&&q.checks.every(r=>r.ok===true));
 test("supplier exact authority",eq(q.current_authority,{providers:pin("providers214"),current:pin("current1163"),adoption:pin("adoption42"),ratification:pin("ratification42")}));
 test("supplier counts",eq(q.counts,{subjects:9,full_types:23,axiom_audits:23,unique_suppliers:48,qualified_joins:335,pending_joins:11}));
 const aliasQuals=[J("audit_alias_qualification"),J("returned_alias_qualification")],ars=aliasQuals.flatMap(x=>x.subjects),aliasByModule=new Map(ars.map(a=>[a.module,a]));
 for(const s of q.suppliers){test("qualified complete owner "+s.module,s.authority.git_blob===pin("providers214").git_blob&&eq(s.record,providers[s.path[1]])&&s.path[0]==="providers"&&s.path.length===2);test("owner identity "+s.module,eq(H.textPin(JSON.stringify(s.record,null,2)+"\n"),s.record_identity));}
 let nq=0,np=0;for(const [i,s]of q.subjects.entries()){const t=m.build_order[i],ar=aliasByModule.get(t.module);test("supplier selected source "+i,s.index===i&&s.module===t.module&&eq(s.source,t.source)&&eq(s.driver,t.public_type_audit.source));
 test("supplier primary preserved "+i,eq(s.primary_API,ar?ar.original_API:t.api)&&eq(s.primary_peer,ar?ar.original_peer:t.peer)&&s.primary_peer_status===t.peer_status);
 test("supplier full type/audit count "+i,s.full_types===t.public_type_audit.public_type_count&&s.axiom_audits===t.audits.length&&eq(s.ordered_axiom_audit_names,t.audits)&&s.source_driver_API_changes===0);
 for(const a of s.qualified_suppliers){const p=providers[a.path[1]];test("qualified exact owner "+i+"/"+a.module,eq(a.authority,pin("providers214"))&&a.path[0]==="providers"&&a.path.length===2&&a.module===p.module&&eq(a.source,p.source)&&eq(a.object,p.object)&&a.current_status==="QUALIFIED_ACTUAL214");nq++;}
 for(const a of s.pending_selected_suppliers){const p=q.subjects[a.selected_index];test("pending exact prior selected owner "+i+"/"+a.module,a.selected_index<i&&a.module===p.module&&eq(a.source,p.source)&&eq(a.driver,p.driver)&&eq(a.API,p.primary_API)&&eq(a.peer,p.primary_peer)&&a.peer_status===p.primary_peer_status&&a.source_status==="SOURCE_ONLY_UNCOMPILED");np++;}
 }
 test("complete supplier partition",nq===335&&np===11);
 for(const a of ars){const key=a.name,oa=J(key+"_API_before"),na=J(key+"_API_after"),op=J(key+"_peer_before"),np=J(key+"_peer_after");const rest=Object.fromEntries(Object.entries(na).filter(([k])=>k!==a.added_field));
 test("audit alias only field "+key,a.added_field==="native43_ordered_axiom_audit_names"&&!(a.added_field in oa)&&eq(rest,oa));
 test("audit names exact command projection "+key,eq(oa.ordered_axiom_audits,a.commands)&&eq(na[a.added_field],a.names)&&eq(a.commands,a.names.map(n=>"#print axioms "+n)));
 test("audit original independent peer retained "+key,eq(np.retained_whole_source_type_API_peer,pin(key+"_peer_before"))&&eq(np.retained_original_API,pin(key+"_API_before"))&&eq(np.whole_API_inverse,pin(key+"_inverse")));
 test("audit exact source driver and statuses "+key,eq(op.subject.source,np.subject.source)&&eq(op.subject.driver,np.subject.driver)&&op.status===np.status&&op.findings.length===0&&np.findings.length===0);
 test("audit API current identity "+key,eq(op.subject.API,pin(key+"_API_before"))&&eq(np.subject.API,pin(key+"_API_after")));
 const inv=J(key+"_inverse");test("audit inverse full identity "+key,eq(inv.before,pin(key+"_API_before"))&&eq(inv.after,pin(key+"_API_after")));
 }
 test("three audit companions exact",ars.length===3&&m.build_order.filter(t=>t.api_ordered_audits_path[0]==="native43_ordered_axiom_audit_names").length===3);
 test("Root authority peer closes actual component",J("authority_peer").findings.length===0);
 test("Root audit peers present",J("audit_alias_root_peer").findings.length===0&&J("returned_alias_root_peer").findings.length===0);
 const rb=J("physical_authority_readback");test("physical actual214 checkpoint",rb.commit==="995736be2f7000e5702855ff42afca3d725180ab"&&rb.status==="ALL_PATHS_MATCH"&&rb.paths===88&&rb.mismatches===0&&rb.checks.every(r=>r.matched));
 test("manifest physical authority",m.baseline.native42_adoption_checkpoint===rb.commit&&eq(m.baseline.native42_adoption_checkpoint_readback,pin("physical_authority_readback")));
 for(const[k,n]of [["providers214","PROVIDERS"],["current1163","CURRENT"],["adoption42","ADOPTION"],["ratification42","ROOT_RATIFICATION"]])test("physical authority path "+k,rb.checks.some(r=>r.path==="research/checkpoints/494839-finite196-native42/adopter/"+n+".json"&&r.sha===pin(k).git_blob&&r.matched));
 let wf=repl(d.prior_workflow.raw).replace("Copy211 exact","Copy214 exact").replace(JSON.stringify(pin("prior_controller")),JSON.stringify(pin("controller")));
 test("exact native workflow derivation",wf===d.workflow.raw);
 test("native bootstrap whole AST and compile",wf.includes('ast.parse(source_text, filename="CONTROLLER.py", mode="exec")')&&wf.includes('compile(parsed, "CONTROLLER.py", "exec", dont_inherit=True)'));
 test("bounded bootstrap complete controller fits",Math.ceil(pin("controller").bytes/3)*4+Math.ceil(pin("controller").bytes/57)*2+4096<2097152);
 const pub=d.prior_publisher.raw.replace(/Native42(?![0-9])/g,"Native43").replace(/native42(?![0-9])/g,"native43").replace(/NATIVE42(?![0-9])/g,"NATIVE43");
 test("exact publisher namespace derivation",pub===d.publisher.raw);
 test("correct publisher entry and canonical file paths",pub.startsWith("async function activateFinite196Native43()")&&pub.includes("CONTROLLER.py")&&pub.includes("MANIFEST.json"));
 const gate=J("gate_input"),oldGate=J("prior_gate_input"),gi=J("gate_interface");
 test("one fresh complete Python case",gate.cases.length===1&&gate.cases[0].name==="fresh_native43_full_validation"&&eq(gate.cases[0].controller,pin("controller"))&&eq(gate.cases[0].manifest,pin("manifest"))&&eq(gate.cases[0].expected_counts,m.counts)&&gate.cases[0].expected_consumed_count===1163&&gate.cases[0].expected.outcome==="RETURNED");
 test("literal approved data harness",pin("data_harness").git_blob==="7f95d310cd158f7b22ca43396bb70e9f56bef589");
 test("whole data cache bounded",gate.documents.length===gate.document_count&&new Set(gate.documents.map(r=>r.pin.git_blob)).size===gate.document_count&&gate.documents.reduce((s,r)=>s+r.pin.bytes,0)===gate.document_bytes&&gate.document_bytes<=80*1024**2);
 const catalog=new Map(gate.documents.map(r=>[r.pin.git_blob,r.pin]));for(const r of oldGate.documents)test("retained complete data document "+r.pin.git_blob,eq(catalog.get(r.pin.git_blob),r.pin));
 for(const k of ["controller","manifest","supplier_qualification","providers214","current1163","adoption42","ratification42","physical_authority_readback"])test("new data catalog "+k,eq(catalog.get(pin(k).git_blob),pin(k)));
 for(let i=0;i<9;i++)for(const role of ["source","driver","API","peer"])test("new target catalog "+role+"/"+i,eq(catalog.get(pin(role+"_"+i).git_blob),pin(role+"_"+i)));
 let gw=d.prior_gate_workflow.raw.replace(/Native41(?![0-9])/g,"Native43").replace(/native41(?![0-9])/g,"native43").replace(/NATIVE41(?![0-9])/g,"NATIVE43").replace(JSON.stringify(pin("prior_gate_input")),JSON.stringify(pin("gate_input"))).replace('spec["document_count"] <= 400','spec["document_count"] <= '+gate.document_count);
 test("whole gate workflow narrow derivative",gw===d.gate_workflow.raw);
 test("truthful Python scope",gi.execution_scope.whole_controller_ast_parse===true&&gi.execution_scope.selected_function_ast_compile===true&&gi.execution_scope.complete_controller_compile_without_module_execution===false&&gi.actual_entries===0&&gi.actual_origin===null);
 test("Root actual gate ownership",gate.expected_actual_helper_invocations===1&&gate.expected_extracted_validation_calls===1&&gate.automatic_retry===false&&gate.original_closed_routes_reentered===false);
 return {schema:"P196_NATIVE43_CONTROL_STATIC_CHECKS_V1",status:findings.length?"INVALID_PREPARATION":"CLOSED_STATIC_PREPARATION_PENDING_ROOT_PYTHON_GATE",subject:{controller:pin("controller"),manifest:pin("manifest"),workflow:pin("workflow"),publisher:pin("publisher")},comparisons:checks.length,checks,findings,execution:{native_invocations:0,controller_invocations:0,source_compiler_invocations:0,type_compiler_invocations:0,observer_invocations:0,adopter_invocations:0,Python_predicate_evaluations:0,original_endpoint_requests:0,ref_mutations:0},scope:"Pure static whole-byte and metadata verification. Root must independently review and execute the complete CPython predicate gate before sole native activation."};
}
