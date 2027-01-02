export function checkNative38Packet(d,H){
 const checks=[],findings=[],data={},ok=(label,value)=>{const row={label,ok:!!value};checks.push(row);if(!row.ok)findings.push({check:label});},eq=(a,b)=>H.equal(a,b),P=k=>{if(!data[k])data[k]=JSON.parse(d[k].raw);return data[k];},route=s=>s.replace(/native37(?![0-9])/g,"native38").replace(/NATIVE37(?![0-9])/g,"NATIVE38").replace(/Native37(?![0-9])/g,"Native38");
 for(const [k,w]of Object.entries(d)){const p=H.textPin(w.raw);ok(k+" complete Git identity",p.git_blob===w.pin.git_blob);ok(k+" complete byte count",p.bytes===w.pin.bytes);ok(k+" complete SHA256",p.sha256===w.pin.sha256);}
 const m=P("manifest"),old=P("prior_manifest"),providers=P("auth_providers").providers,current=P("auth_current"),adoption=P("auth_adoption"),ratification=P("auth_ratification"),targets=m.build_order,counts=m.counts;
 ok("Exact new manifest schema",m.schema==="P196_FINITE196_NATIVE38_MANIFEST_V1");
 ok("Exact counts",eq(counts,{copied_providers:198,copied_object_bytes:109550152,new_sources:12,source_bytes:171762,drivers:12,driver_bytes:21834,public_types:26,ordered_audits:26}));
 ok("All inherited baseline bindings literal",Object.keys(old.baseline).every(k=>eq(old.baseline[k],m.baseline[k])));
 for(const k of ["runtime","official_sdk_modules","sdk_provenance","limits","preservation","native33_zero_entry_history","native35_zero_entry_history","native36_zero_entry_history","controller_syntax_preflight"])ok("Retained "+k,eq(m[k],old[k]));
 ok("Historical qualification literal",eq(m.historical_native37_current_parent_qualification,old.current_parent_qualification));
 ok("Historical validation qualification literal",eq(m.historical_native37_validation_data_preflight,old.validation_data_preflight));
 ok("Historical source adjuncts literal",eq(m.historical_native37_source_metadata_adjuncts,old.current_source_metadata_adjuncts));
 ok("New immutable qualification binding",eq(m.current_parent_qualification,d.parent_qualification.pin));
 ok("Current authority record binding",eq(m.baseline.actual198,d.auth_providers.pin)&&eq(m.baseline.current1137,d.auth_current.pin)&&eq(m.baseline.native37_adoption,d.auth_adoption.pin)&&eq(m.baseline.native37_ratification,d.auth_ratification.pin));
 ok("Exact current ledger",eq(m.current_consumption,{authority:d.auth_current.pin,count:1137,excluded_source_ids:current.excluded_source_ids}));
 ok("First195 complete provider rows literal",eq(providers.slice(0,195),P("auth_prior_providers").providers));
 ok("Three admitted rows appended literally",eq(providers.slice(195),adoption.source_and_type_admissions));
 ok("Actual198 object count",providers.length===198&&providers.reduce((n,p)=>n+p.object.bytes,0)===109550152);
 ok("Exact seven consumed exclusion union",eq(current.excluded_source_ids,[...new Set([...P("auth_prior_current").excluded_source_ids,...adoption.consumed.map(r=>r.source.git_blob)])].sort())&&current.excluded_source_ids.length===1137);
 ok("Exact actual37 partition",adoption.source_and_type_admissions.length===3&&adoption.consumed.length===7&&adoption.rejected_sources.length===4&&adoption.uninvoked.length===2&&adoption.unresolved_sources.length===0);
 ok("Explicit uninvoked remain outside current ledger",adoption.uninvoked.every(r=>!current.excluded_source_ids.includes(r.source.git_blob)));
 ok("Exact binary custody outer relation",eq(P("auth_providers").binary_full_readback,{prior195:P("auth_prior_providers").binary_full_readback,native37:adoption.binary_full_readback}));
 ok("Observer source distinct from result",eq(m.baseline.native37_observer,d.auth_observer_source.pin)&&eq(m.baseline.native37_observation,d.auth_observation.pin)&&m.baseline.native37_observer.git_blob!==m.baseline.native37_observation.git_blob);
 ok("Actual compact observer source entry",eq(P("auth_observer_entry").subject.source,m.baseline.native37_observer));
 ok("Actual compact observer result receipt",eq(P("auth_observer_receipt").result,m.baseline.native37_observation));
 ok("Current complete partition observation",P("auth_observation").comparisons===1018&&eq(P("auth_observation").findings,[])&&eq(P("auth_observation").source_dispositions,adoption.source_dispositions));
 const authorityMap=P("authority_input_map"),authorityDocs={};
 for(const [k,p]of Object.entries(authorityMap.documents)){authorityDocs[k]=d["auth_"+k];ok("Authority input map "+k,!!authorityDocs[k]&&eq(authorityDocs[k].pin,p));}
 const emit=Function(d.authority_builder.raw.replace("export function buildNative38Authority","function buildNative38Authority")+";return buildNative38Authority;")();
 const block=emit(authorityDocs);
 ok("Complete generated authority block byte-identical",block===d.authority_block.raw);
 ok("Exact authority component builder/block/input pins",eq(m.authority_component.builder,d.authority_builder.pin)&&eq(m.authority_component.block,d.authority_block.pin)&&eq(m.authority_component.input_map,d.authority_input_map.pin));
 ok("Historical authority peer retained; measured omission separately corrected",P("authority_peer").status==="CLOSED_STATIC_AUTHORITY_COMPONENT_SELECTOR_REVIEW"&&P("authority_peer").comparisons===653&&eq(P("authority_peer").findings,[]));
 const inv=P("controller_inverse"),before=d.prior_controller.raw,after=d.controller.raw;
 function apply(t,op,reverse){const a=reverse?op.after:op.before,b=reverse?op.before:op.after,offsets=reverse?op.offsets_after:op.offsets_before;for(const at of [...offsets].reverse()){ok("Exact inverse region "+op.label+(reverse?" reverse":" forward"),t.slice(at,at+a.length)===a);t=t.slice(0,at)+b+t.slice(at+a.length);}return t;}
 let f=before;for(const op of inv.regions)f=apply(f,op,false);ok("Complete controller reconstructed forward",f===after);
 let r=after;for(const op of [...inv.regions].reverse())r=apply(r,op,true);ok("Complete controller reconstructed backward",r===before);
 ok("Whole controller inverse pins",eq(inv.before,d.prior_controller.pin)&&eq(inv.after,d.controller.pin)&&eq(inv.manifest_after,d.manifest.pin));
 function functions(s){const matches=[...s.matchAll(/^def\s+(\w+)\(/gm)],out={};for(let i=0;i<matches.length;i++)out[matches[i][1]]=s.slice(matches[i].index,i+1<matches.length?matches[i+1].index:s.length);return out;}
 const bf=functions(before),af=functions(after);
 ok("Complete Python function inventory unchanged",eq(Object.keys(bf),Object.keys(af)));
 for(const name of Object.keys(bf)){if(name==="validate_inputs")continue;let expected=route(bf[name]);if(name==="restore_qualified")expected=expected.replace("COPIED_ACTUAL195_EXISTING_SCOPE_NO_REEXECUTION","COPIED_ACTUAL198_EXISTING_SCOPE_NO_REEXECUTION");ok("Literal function "+name,expected===af[name]);}
 ok("Numeric runtime installation function byte-literal",bf.install_runtime===af.install_runtime&&af.install_runtime.includes('"native311-runtime-"'));
 ok("Active namespace cannot alter numerical311 protocol",!af.install_runtime.includes("native381")&&!af.install_runtime.includes("native371"));
 ok("Prior manifest exact preload before use",after.indexOf('prior_manifest37 = json.loads(get_blob(m["baseline"]["native37_original_manifest"]))')<after.indexOf('prior_manifest37["current_consumption"]'));
 ok("New block complete exactly once",after.split(block).length===2);
 const historical=after.slice(after.indexOf("    zero35 ="),after.indexOf("    # Actual Native37 authority;"));
 for(const field of ["build_order","public_type_audits_by_module","counts","current_consumption"])ok("Historical zero-entry scope isolated "+field,!historical.includes('m["'+field+'"]')&&historical.includes('prior_manifest37["'+field+'"]'));
 ok("Exact controller manifest pin",after.includes("MANIFEST_PIN="+JSON.stringify(d.manifest.pin)));
 ok("Exact current controller constants",after.includes("EXPECTED_COUNTS="+JSON.stringify(counts))&&after.includes("CURRENT_CONSUMED_COUNT=1137"));
 const mi=P("metadata_inverse");let reconstructed=JSON.parse(d.prior_manifest.raw);for(const x of mi.manifest.top_level_changes){ok("Manifest prior complete field "+x.key,eq(reconstructed[x.key]??null,x.before));if(x.after_present)reconstructed[x.key]=x.after;else delete reconstructed[x.key];}ok("Manifest complete forward inverse",eq(reconstructed,m));for(const x of [...mi.manifest.top_level_changes].reverse()){if(x.before_present)reconstructed[x.key]=x.before;else delete reconstructed[x.key];}ok("Manifest complete reverse inverse",eq(reconstructed,old));
 const wf=route(d.prior_workflow.raw).replace("Copy195 exact existing","Copy198 exact existing").replace(JSON.stringify(d.prior_controller.pin),JSON.stringify(d.controller.pin));
 ok("Workflow exact bounded derivative",wf===d.workflow.raw);
 ok("Publisher literal bounded derivative",route(d.prior_publisher.raw)===d.publisher.raw);
 ok("Publisher canonical exact uppercase paths",d.publisher.raw.includes('root+"/CONTROLLER.py"')&&d.publisher.raw.includes('root+"/MANIFEST.json"'));
 ok("Flat Root release gate retained",d.publisher.raw.includes('release.status!=="ROOT_RELEASED_FIXED_FRESH_SOURCE_NATIVE_BATCH"')&&d.publisher.raw.includes("Object.prototype.hasOwnProperty.call(release,k)"));
 ok("Workflow syntax before subject execution",d.workflow.raw.includes('ast.parse(source_text, filename="CONTROLLER.py", mode="exec")')&&d.workflow.raw.includes('compile(parsed, "CONTROLLER.py", "exec", dont_inherit=True)'));
 ok("Controller fits inherited bootstrap JSON bound",Math.ceil(d.controller.pin.bytes/3)*4+Math.ceil(d.controller.pin.bytes/45)*2+2048<1048576);
 const order=["reset","nonreset","twoprefix","capwindow","normalization","resetwindow","rawsplit","rawcap","language","prefix","escape","terminalexit"];
 const qualified=new Map(providers.map((p,i)=>[p.module,{p,i}])),selected=new Map(targets.map(t=>[t.module,t])),available=new Set([...qualified.keys(),...m.official_sdk_modules]);
 const imports=s=>[...s.matchAll(/^import\s+([^\n]+)$/gm)].flatMap(r=>r[1].trim().split(/\s+/)),audits=s=>[...s.matchAll(/^#print axioms\s+(\S+)/gm)].map(r=>r[1]),bad=/\b(?:sorry|admit|native_decide)\b|^\s*(?:axiom|constant)\b/m;
 const parentRows=P("parent_qualification").subjects;
 ok("Fixed twelve sources",targets.length===12&&new Set(targets.map(t=>t.module)).size===12);
 for(let i=0;i<order.length;i++){const k=order[i],t=targets[i],a=P(k+"_api"),peer=P(k+"_peer"),closure=P(k+"_closure"),s=d[k+"_source"],drv=d[k+"_driver"],q=parentRows[i];
 ok(k+" exact current source/API/peer/driver",eq(t.source,s.pin)&&eq(t.api,d[k+"_api"].pin)&&eq(t.peer,d[k+"_peer"].pin)&&eq(t.public_type_audit.source,drv.pin));
 ok(k+" full source and driver literals",a.subject.full_source_utf8===s.raw&&a.subject.full_driver_utf8===drv.raw&&eq(a.subject.source,s.pin)&&eq(a.subject.driver,drv.pin));
 ok(k+" source/driver public schema",a.subject.module===t.module&&t.index===i&&t.role==="new_guard_source"&&t.relative_source===t.module.replaceAll(".","/")+".lean");
 ok(k+" current closed peer",peer.status===t.peer_status&&peer.status==="CLOSED_SOURCE_TYPE_API_REVIEW_PENDING_NATIVE"&&eq(peer.findings,[]));
 for(const [field,pin]of[["source",s.pin],["driver",drv.pin],["API",d[k+"_api"].pin]])ok(k+" peer complete "+field,eq(peer.subject[field],pin));
 ok(k+" literal peer selectors",t.peer_identity_layout==="SUBJECT"&&eq(t.peer_findings_check,{path:["findings"],expected:[]}));
 ok(k+" actual fresh source exclusion",!current.excluded_source_ids.includes(s.pin.git_blob)&&!available.has(t.module));
 ok(k+" topological imports",eq(imports(s.raw),t.imports)&&t.imports.every(n=>available.has(n)));
 ok(k+" driver sole reviewed source import",eq(imports(drv.raw),[t.module]));
 ok(k+" forbidden source/driver tokens absent",!bad.test(s.raw)&&!bad.test(drv.raw));
 ok(k+" complete ordered audits",eq(a.ordered_axiom_audits,t.audits)&&eq(audits(s.raw),t.audits)&&eq(audits(drv.raw),t.audits)&&eq(t.public_type_audit.audits,t.audits));
 ok(k+" every full public type represented",a.public_types.length===t.public_type_audit.public_type_count&&[...drv.raw.matchAll(/^example\b/gm)].length===a.public_types.length);
 for(const ty of a.public_types)ok(k+" complete imported example "+ty.qualified_name,typeof ty.complete_imported_example==="string"&&drv.raw.includes(ty.complete_imported_example));
 ok(k+" full type audit record",eq(m.public_type_audits_by_module[t.module],t.public_type_audit));
 ok(k+" qualification own tuple",q.index===i&&q.module===t.module&&eq(q.source,t.source)&&eq(q.driver,drv.pin)&&eq(q.API,t.api)&&eq(q.peer,t.peer)&&eq(q.historical_closure,d[k+"_closure"].pin));
 let seenQualified=0,seenPending=0;
 for(const n of closure.nodes){ok(k+" complete closure source "+n.module,eq(H.textPin(n.full_source_utf8),n.source));
 if(n.module===t.module){ok(k+" closure exact own source",eq(n.source,t.source)&&n.full_source_utf8===s.raw);continue;}
 const z=qualified.get(n.module);if(z){seenQualified++;ok(k+" qualified source "+n.module,eq(z.p.source,n.source));ok(k+" qualified object "+n.module,eq(z.p.object,n.object));ok(k+" qualified imports "+n.module,eq(z.p.imports,n.imports));if(n.qualification?.record)ok(k+" literal qualified full record "+n.module,eq(z.p,n.qualification.record));
 const row=q.qualified.find(x=>x.module===n.module);ok(k+" current provider index "+n.module,row&&row.provider_index===z.i&&eq(row.whole_provider_record_identity,H.textPin(JSON.stringify(z.p))));
 }else{seenPending++;const parent=selected.get(n.module),row=q.pending_current_selected.find(x=>x.module===n.module);ok(k+" exact reviewed selected parent "+n.module,parent&&row&&eq(parent.source,n.source)&&eq(row.source,parent.source)&&eq(row.API,parent.api)&&eq(row.peer,parent.peer));}}
 ok(k+" complete parent partition",seenQualified===q.qualified.length&&seenPending===q.pending_current_selected.length);available.add(t.module);
 }
 ok("All aggregate source/type counts",targets.reduce((n,t)=>n+t.source.bytes,0)===counts.source_bytes&&targets.reduce((n,t)=>n+t.public_type_audit.source.bytes,0)===counts.driver_bytes&&targets.reduce((n,t)=>n+t.public_type_audit.public_type_count,0)===26&&targets.reduce((n,t)=>n+t.audits.length,0)===26);

 const delta=P("custody_repair_inverse"),repairPeer=P("custody_repair_peer"),failed=P("failed_data_gate_result"),failedInput=P("failed_data_gate_input");
 ok("Narrow independent repair peer closed",repairPeer.status==="CLOSED_STATIC_SELECTOR_REPAIR_REVIEW_NO_EXECUTION"&&repairPeer.comparisons===90&&eq(repairPeer.findings,[]));
 for(const k of ["builder","block","controller","manifest"])ok("Current narrow peer exact "+k,eq(repairPeer.subject[k],d[k==="builder"?"authority_builder":k==="block"?"authority_block":k].pin));
 ok("Measured original failed gate bound",eq(delta.measured_original_result,d.failed_data_gate_result.pin)&&repairPeer.measured_gate_result===d.failed_data_gate_result.pin.git_blob);
 for(const k of ["authority_builder","authority_block"]){
  const row=delta.components.find(x=>x.component===k),region=row.regions[0],text=d[k].raw;
  ok(k+" one exact measured selector region",row.regions.length===1&&text.slice(region.offset_utf16,region.offset_utf16+region.after.length)===region.after&&eq(row.after,d[k].pin));
  const restored=text.slice(0,region.offset_utf16)+region.before+text.slice(region.offset_utf16+region.after.length);
  ok(k+" complete prior bytes restored",eq(H.textPin(restored),row.before));
 }
 const cdelta=delta.components.find(x=>x.component==="controller");
 let original38=d.controller.raw;for(const region of [...cdelta.regions].reverse())original38=apply(original38,region,true);
 ok("Measured original controller complete inverse",eq(H.textPin(original38),cdelta.before)&&eq(cdelta.after,d.controller.pin)&&cdelta.regions.length===2);
 const mdelta=delta.components.find(x=>x.component==="manifest"),originalManifest=JSON.parse(d.manifest.raw);originalManifest.authority_component=mdelta.before_value;
 ok("Only two authority component pins amend manifest",eq(H.textPin(JSON.stringify(originalManifest,null,2)+"\n"),mdelta.before)&&eq(mdelta.after,d.manifest.pin)&&eq(mdelta.after_value,m.authority_component));
 for(const k of delta.unchanged.mathematical_fields)ok("Fixed mathematical or runtime manifest field "+k,eq(originalManifest[k],m[k]));
 ok("Publisher remains wholly unchanged after measured failure",eq(delta.unchanged.publisher,d.publisher.pin));
 const wdelta=delta.components.find(x=>x.component==="workflow"),wregion=wdelta.regions[0],wraw=d.workflow.raw;
 ok("Workflow exact old controller pin restored",wraw.slice(wregion.offset_utf16,wregion.offset_utf16+wregion.after.length)===wregion.after&&eq(H.textPin(wraw.slice(0,wregion.offset_utf16)+wregion.before+wraw.slice(wregion.offset_utf16+wregion.after.length)),wdelta.before));
 const custody=P("auth_custody"),observation=P("auth_observation"),keys=["run","jobs","result","inventory","activation"];
 ok("Measured old custody dictionary predicate is false",!eq(custody.documents,observation.documents));
 ok("Exact five custody document keys",eq(Object.keys(custody.documents).sort(),keys.slice().sort()));
 ok("Exact observer keys add custody only",eq(Object.keys(observation.documents).sort(),keys.concat("custody").sort()));
 for(const k of keys)ok("Shared complete document pin "+k,eq(custody.documents[k],observation.documents[k]));
 ok("Separate custody pin is current exact raw record",eq(observation.documents.custody,d.auth_custody.pin)&&eq(m.baseline.native37_custody,d.auth_custody.pin));
 ok("Whole literal custody equality retained",d.authority_block.raw.includes('require(custody37 == json.loads('+JSON.stringify(JSON.stringify(custody))+') and'));
 ok("Complete current member access",custody.complete_current_member_access===true);
 ok("Adjacent complete member readback unchanged",eq(custody.complete_member_readback,m.baseline.native37_member_readback));
 ok("Adjacent physical checkpoint unchanged",custody.physical_checkpoint===m.baseline.native37_raw_evidence_checkpoint);
 ok("Adjacent physical path readback unchanged",eq(custody.physical_path_readback,m.baseline.native37_raw_evidence_checkpoint_readback));
 ok("Adjacent entire result record unchanged",eq(custody.result_record,{pin:m.baseline.native37_original_result,result:P("auth_original_result")}));
 ok("Adjacent sole log count unchanged",custody.original_job_log_requests===1);
 ok("Adjacent custody compiler counts unchanged",custody.source_compiler_invocations_by_custody===0&&custody.type_compiler_invocations_by_custody===0);
 ok("Measured failed actual data result retained",failed.status==="INVALID_FULL_VALIDATION_EVIDENCE"&&failed.cases.length===1&&failed.cases[0].actual_outcome==="RAISED"&&failed.cases[0].require_evaluations===2008&&failed.cases[0].validate_inputs_unvisited_require_sites.length===23&&failed.cases[0].exception.message==="Exact current custody selectors bind original bytes and sole original log");
 ok("Failed gate original complete catalog retained",failed.documents_whole_read===334&&failed.document_bytes===38282540&&eq(failed.input,d.failed_data_gate_input.pin)&&failedInput.document_count===334);
 ok("Failed gate contained no native or source execution",failed.execution.data_only_checker_invocations===1&&failed.execution.extracted_validate_inputs_invocations===1&&["whole_controller_module_execution","controller_main_invocations","runtime_installs","provider_restores","source_compiler_invocations","imported_type_compiler_invocations","observer_invocations","adopter_invocations","publisher_invocations","original_endpoint_requests"].every(k=>failed.execution[k]===0));
 ok("Fresh gate retains closed failure separately",eq(P("data_gate_input").prior_closed_failed_data_gate.result,d.failed_data_gate_result.pin)&&eq(P("data_gate_input").prior_closed_failed_data_gate.input,d.failed_data_gate_input.pin)&&P("data_gate_input").prior_closed_failed_data_gate.route==="CLOSED_NO_REENTRY");
 ok("Fresh gate evaluates corrected controller only",P("data_gate_input").cases.length===1&&P("data_gate_input").cases[0].name==="fresh_native38_custody_repair_full_validation"&&eq(P("data_gate_input").cases[0].controller,d.controller.pin)&&P("data_gate_input").cases[0].controller.git_blob!==failedInput.cases[0].controller.git_blob);

 const gate=P("data_gate_input"),catalog=new Map(gate.documents.map(r=>[r.pin.git_blob,r.pin]));
 ok("One complete current Python case",gate.cases.length===1&&eq(gate.cases[0].controller,d.controller.pin)&&eq(gate.cases[0].manifest,d.manifest.pin)&&eq(gate.cases[0].expected_counts,counts)&&gate.cases[0].expected_consumed_count===1137&&gate.cases[0].expected.outcome==="RETURNED");
 ok("Full immutable gate catalog accounting",catalog.size===gate.document_count&&gate.document_count===334&&gate.documents.reduce((n,r)=>n+r.pin.bytes,0)===gate.document_bytes&&gate.document_bytes===38285113);
 for(const key of new Set([...after.matchAll(/get_blob\(m\["baseline"\]\["([^"]+)"\]\)/g)].map(x=>x[1])))ok("Complete gate catalog baseline "+key,catalog.has(m.baseline[key].git_blob)&&eq(catalog.get(m.baseline[key].git_blob),m.baseline[key]));
 for(const t of targets)for(const [name,pin]of[["source",t.source],["driver",t.public_type_audit.source],["API",t.api],["peer",t.peer]])ok("Complete gate catalog target "+t.module+" "+name,eq(catalog.get(pin.git_blob),pin));
 ok("No nested10MB actual input in gate catalog",!catalog.has("dd39edea277352865eaf3234fb80898a8d8f1816"));
 ok("Exact gate boundary derivative",d.prior_data_gate_source.raw.replace('"PASS_EXACT_OLD_FAILURE_AND_COMPLETE_CORRECTED_VALIDATION"','"PASS_COMPLETE_PINNED_VALIDATION"')===d.data_gate_source.raw);
 ok("New real Python gate required",m.validation_data_preflight.required===true&&m.validation_data_preflight.before_native_activation===true&&m.validation_data_preflight.JavaScript_static_checks_are_not_Python_predicate_evaluation===true);
 return {schema:"P196_NATIVE38_COMPLETE_STATIC_CONTROL_CHECKS_V1",status:findings.length?"STATIC_FINDINGS":"ALL_IMMUTABLE_STATIC_JOINS_MATCH",comparisons:checks.length,findings,checks,counts,subject:{controller:d.controller.pin,manifest:d.manifest.pin,workflow:d.workflow.pin,publisher:d.publisher.pin},qualification:"Static byte/identity/inverse/contract checks only. Root-owned complete actual CPython validate_inputs evaluation and distinct release remain separate required gates.",execution:{native:0,source:0,type:0,observer:0,adopter:0,publisher:0,original_endpoints:0,refs:0}};
}
