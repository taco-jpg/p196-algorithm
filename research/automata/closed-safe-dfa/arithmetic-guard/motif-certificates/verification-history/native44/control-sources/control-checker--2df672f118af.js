function checkFinite196Native44Controls(input,H){
 const d=input.documents,checks=[],findings=[],eq=(a,b)=>H.equal(a,b),J=k=>JSON.parse(d[k].raw),pin=k=>d[k].pin;
 const test=(name,ok)=>{checks.push({name,ok:!!ok});if(!ok)findings.push(name);};
 for(const k of Object.keys(d).sort())test("whole pinned document "+k,eq(H.textPin(d[k].raw),pin(k)));
 const old=d.prior_controller.raw,cur=d.controller.raw,m=J("manifest"),pm=J("prior_manifest"),inv=J("controller_inverse");
 const fn=(s,n)=>{const a=s.indexOf("def "+n+"(");if(a<0)throw Error(n);const b=s.indexOf("\ndef ",a+5);return s.slice(a,b<0?undefined:b);};
 const route=s=>s.replace(/Native43(?![0-9])/g,"Native44").replace(/native43(?![0-9])/g,"native44").replace(/NATIVE43(?![0-9])/g,"NATIVE44");
 let f=old;for(const[rn,r]of inv.regions.entries()){test("whole inverse forward "+rn,f.slice(r.start_utf16,r.start_utf16+r.before.length)===r.before);f=f.slice(0,r.start_utf16)+r.after+f.slice(r.start_utf16+r.before.length);}test("whole forward controller",f===cur);
 let back=cur;for(const r of [...inv.regions].reverse()){test("whole inverse reverse "+r.name,back.slice(r.start_utf16,r.start_utf16+r.after.length)===r.after);back=back.slice(0,r.start_utf16)+r.before+back.slice(r.start_utf16+r.after.length);}test("whole reverse controller",back===old);
 test("seventeen exact controller regions",inv.regions.length===17);test("inverse identities",eq(inv.before,pin("prior_controller"))&&eq(inv.after,pin("controller"))&&eq(inv.manifest,pin("manifest")));
 for(const n of ["require","sha","blobsha","check","save","strings","transport_event","request","download","imports_of","install_runtime","audits","api_json","get_blob","content_at","invoke_original_guard","import_type_audit","install_fresh_object","identity","encode_json","select_path","emit_cloud_files","publish_blob"])test("literal function "+n,fn(old,n)===fn(cur,n));
 test("activation schema only",fn(old,"activation_guard").replace(/NATIVE43(?![0-9])/g,"NATIVE44")===fn(cur,"activation_guard"));
 test("restore authority label only",fn(old,"restore_qualified").replace("COPIED_ACTUAL214_EXISTING_SCOPE_NO_REEXECUTION","COPIED_ACTUAL221_EXISTING_SCOPE_NO_REEXECUTION")===fn(cur,"restore_qualified"));
 for(const n of ["main","preserve_current_evidence","write_api"])test("output route only "+n,route(fn(old,n))===fn(cur,n));
 const ov=fn(old,"validate_inputs"),cv=fn(cur,"validate_inputs"),anchor='    available = {p["module"] for p in providers}';
 test("complete generic source type and audit gate literal",ov.slice(ov.indexOf(anchor))===cv.slice(cv.indexOf(anchor)));
 const preload='    prior_manifest43 = json.loads(get_blob(m["baseline"]["native43_original_manifest"]))\n';
 test("exact prior43 preload",cv.split(preload).length===2&&cv.indexOf(preload)<cv.indexOf('    providers43 ='));
 test("exact prior43 manifest identity",eq(m.baseline.native43_original_manifest,pin("prior_manifest")));
 test("seven reference kinds eight exact freezes",inv.historical_selection_freezes.length===7&&inv.historical_selection_freezes.reduce((s,r)=>s+r.count,0)===8);
 const selectionRegion=inv.regions.find(r=>r.name==="freeze exact historical selection and add actual221 authority");let frozen=selectionRegion.before;
 for(const r of inv.historical_selection_freezes){test("historical reference multiplicity "+r.before,frozen.split(r.before).length-1===r.count);frozen=frozen.split(r.before).join(r.after);}
 test("complete frozen history and exact inserted blocks",selectionRegion.after===frozen+d.authority_block.raw+d.physical_block.raw+d.selection_block.raw);
 for(const[role,field]of [["authority_block","block"],["physical_block","physical_checkpoint_block"],["selection_block","fixed_selection_block"]]){test("single literal inserted block "+role,cv.split(d[role].raw).length===2);test("manifest exact inserted block "+role,eq(m.authority_component[field],pin(role)));}
 test("literal numeric native311 runtime",fn(cur,"install_runtime")===fn(old,"install_runtime")&&(cur.match(/native311-runtime-/g)||[]).length===4&&!cur.includes("native441-runtime-"));
 const counts={copied_providers:221,copied_object_bytes:127649712,new_sources:10,source_bytes:87839,drivers:10,driver_bytes:19981,public_types:33,ordered_audits:33};
 test("exact fixed counts",eq(m.counts,counts));test("current manifest pin literal",cur.includes("MANIFEST_PIN="+JSON.stringify(pin("manifest"))));test("exact controller counts",cur.includes("EXPECTED_COUNTS="+JSON.stringify(counts)));
 test("exact current consumption constant",cur.includes("\nCURRENT_CONSUMED_COUNT=1171\n"));
 test("native44 manifest route",m.schema==="P196_FINITE196_NATIVE44_MANIFEST_V1"&&m.checkpoint_root==="research/checkpoints/494839-finite196-native44"&&m.workflow_path===".github/workflows/research-494839-finite196-native44-once.yml"&&m.activation_path===m.checkpoint_root+"/ACTIVATE.json");
 for(const k of ["runtime","official_sdk_modules","sdk_provenance","limits","preservation"])test("literal runtime and policy "+k,eq(m[k],pm[k]));
 for(const[k,v]of Object.entries(pm.baseline))test("literal retained baseline "+k,eq(m.baseline[k],v));
 for(const[k,v]of Object.entries(J("authority_baseline")))test("exact current221 baseline "+k,eq(m.baseline[k],v));
 for(const k of Object.keys(pm).filter(k=>k.startsWith("historical_")||k.endsWith("zero_entry_history")))test("literal historical manifest "+k,eq(m[k],pm[k]));
 for(const[field,suffix]of [["current_parent_qualification","current_parent_qualification"],["current_source_metadata_adjuncts","source_metadata_adjuncts"],["authority_component","authority_component"],["qualification","qualification"],["validation_data_preflight","complete_validation_preflight"],["source_packet_checkpoint","source_packet_checkpoint"]])test("retained current43 field "+field,eq(m["historical_native43_"+suffix],pm[field]));
 const providers=J("providers221").providers,prior=J("providers214").providers,current=J("current1171"),adopt=J("adoption43");
 test("actual221 and retained214 counts",providers.length===221&&prior.length===214);for(let i=0;i<214;i++)test("literal whole prior214 row "+i,eq(providers[i],prior[i]));
 test("actual object byte total",providers.reduce((s,p)=>s+p.object.bytes,0)===127649712);
 test("exact actual43 partition",adopt.source_and_type_admissions.length===7&&adopt.provider_count_after_admission===221&&adopt.consumed.length===8&&adopt.rejected_sources.length===1&&adopt.uninvoked.length===1&&adopt.unresolved_sources.length===0);
 test("nineteen actual43 full types",adopt.source_and_type_admissions.reduce((s,a)=>s+a.public_types,0)===19);
 for(const[i,a]of adopt.source_and_type_admissions.entries())test("actual43 appended whole qualification "+i,providers[214+i].module===a.module&&eq(providers[214+i].source,a.source)&&eq(providers[214+i].object,a.object)&&a.ordered_source_audits.length===a.public_types&&eq(a.ordered_source_audits,a.ordered_type_audits));
 test("actual current1171 exact",current.count===1171&&current.excluded_source_ids.length===1171&&eq(m.current_consumption,{authority:pin("current1171"),count:1171,excluded_source_ids:current.excluded_source_ids}));
 const fixed=J("fixed_ten");test("fixed ten literal ordered rows",eq(fixed.build_order,m.build_order)&&eq(fixed.counts,counts));
 const imports=s=>[...s.matchAll(/^import\s+([A-Za-z0-9_.]+)\s*$/gm)].map(x=>x[1]),auditArgs=s=>[...s.matchAll(/^#print axioms\s+([^\s]+)/gm)].map(x=>x[1]);
 const select=(o,path)=>path.reduce((v,k)=>v[k],o),norm=s=>s.replace(/\s+/g," ").trim();
 const quant=h=>{const m=/^(?:theorem|def|abbrev)\s+\S+\s*/.exec(h);if(!m)return null;const tail=h.slice(m[0].length);let depth=0,at=-1;for(let i=0;i<tail.length;i++){if("([{".includes(tail[i]))depth++;else if(")]}".includes(tail[i]))depth--;else if(tail[i]===":"&&depth===0){at=i;break;}}if(at<0)return null;const bind=tail.slice(0,at).trim(),body=tail.slice(at+1).trim();return bind?"∀ "+bind+",\n"+body:body;};
 const available=new Set(providers.map(p=>p.module)),selected=new Set(),excluded=new Set(current.excluded_source_ids);let sb=0,db=0,ptc=0,audc=0;
 for(const[i,t]of m.build_order.entries()){
  const s=d["source_"+i],dr=d["driver_"+i],a=J("API_"+i),p=J("peer_"+i),pt=t.public_type_audit;
  test("fresh exact index and source "+i,t.index===i&&t.role==="new_guard_source"&&!excluded.has(t.source.git_blob)&&!selected.has(t.source.git_blob)&&!available.has(t.module));
  test("exact subject pins "+i,eq([t.source,pt.source,t.api,t.peer],[s.pin,dr.pin,pin("API_"+i),pin("peer_"+i)]));
  test("canonical source and driver paths "+i,t.relative_source===t.module.replace(/\./g,"/")+".lean"&&pt.relative_source===t.module.replace(/\./g,"/")+"ImportedPublicTypes.lean");
  test("source and driver imports "+i,eq(imports(s.raw),t.imports)&&eq(imports(dr.raw),[t.module]));
  test("topological exact imported modules "+i,t.imports.every(x=>available.has(x)||m.official_sdk_modules.includes(x)));
  test("API exact whole source and driver "+i,a.subject.module===t.module&&eq(a.subject.source,t.source)&&eq(a.subject.driver,pt.source)&&select(a,t.api_source_text_path)===s.raw&&select(a,t.api_driver_text_path)===dr.raw);
  test("peer exact per-target status and subject "+i,t.peer_identity_layout==="SUBJECT"&&p.status===t.peer_status&&eq(select(p,t.peer_findings_check.path),t.peer_findings_check.expected)&&eq(p.subject.source,t.source)&&eq(p.subject.driver,pt.source)&&eq(p.subject.API,t.api));
  test("complete type and source audit API "+i,a.public_types.length===pt.public_type_count&&eq(select(a,t.api_ordered_audits_path),t.audits));
  const sourceNames=auditArgs(s.raw).map(n=>n.includes(".")?n:t.namespace+"."+n);
  test("literal qualified driver audit names "+i,eq(sourceNames,t.audits)&&eq(auditArgs(dr.raw),t.audits)&&eq(pt.audits,t.audits));
  test("no prohibited proof declarations "+i,!/\b(?:sorry|admit|native_decide)\b|^\s*(?:axiom|constant)\b/m.test(s.raw+"\n"+dr.raw));
  test("complete #check or example commands "+i,(dr.raw.match(/^(?:#check|example)\b/gm)||[]).length===pt.public_type_count);
  test("single complete imported driver map "+i,eq(m.public_type_audits_by_module[t.module],pt));
  for(const[j,pub]of a.public_types.entries()){
   const typ=pub.complete_source_type,head=pub.complete_source_header;let present=typeof typ==="string"&&typ.length>0&&s.raw.includes(typ);
   if(!present&&typeof head==="string"&&s.raw.includes(head)){const qt=quant(head);present=qt!==null&&norm(qt)===norm(typ);}
   if(!present&&Number.isInteger(pub.source_start_utf16)&&Number.isInteger(pub.source_end_utf16)){let dec=s.raw.slice(pub.source_start_utf16,pub.source_end_utf16);const cut=dec.indexOf(" := by");if(cut>=0)dec=dec.slice(0,cut);const qt=quant(dec);present=qt!==null&&norm(qt)===norm(typ);}
   test("full source type "+i+"/"+j,present);test("full imported type command "+i+"/"+j,typeof pub.complete_imported_example==="string"&&pub.complete_imported_example.length>0&&dr.raw.includes(pub.complete_imported_example));
  }
  available.add(t.module);selected.add(t.source.git_blob);sb+=s.pin.bytes;db+=dr.pin.bytes;ptc+=pt.public_type_count;audc+=t.audits.length;
 }
 test("complete ten source type byte totals",selected.size===10&&sb===87839&&db===19981&&ptc===33&&audc===33);
 const q=J("supplier_qualification");test("exact supplier authority and counts",eq(q.authority,{providers:pin("providers221"),current:pin("current1171"),adoption:pin("adoption43"),ratification:pin("ratification43")})&&q.subjects.length===10&&q.counts.qualified_references===309&&q.counts.reviewed_pending_references===17&&eq(m.current_parent_qualification,pin("supplier_qualification")));
 const qs=J("supplier_checks");test("supplier report 1244 zero",qs.comparisons===1244&&qs.checks.length===1244&&qs.findings.length===0&&qs.checks.every(c=>c.ok===true));
 let nq=0,np=0;
 for(const[i,s]of q.subjects.entries()){
  const t=m.build_order[i];test("supplier exact selected tuple "+i,s.index===i&&s.module===t.module&&eq(s.source,t.source)&&eq(s.driver,t.public_type_audit.source)&&eq(s.API,t.api)&&eq(s.peer,t.peer)&&s.peer_status===t.peer_status&&s.own_status==="SOURCE_ONLY_UNCOMPILED");
  for(const[aidx,a]of s.qualified.entries()){const k=a.qualification.provider_index,p=providers[k];test("whole qualified owner "+i+"/"+aidx,Number.isInteger(k)&&k>=0&&k<221&&eq(a.qualification.authority,pin("providers221"))&&eq(a.qualification.path,["providers",k])&&a.qualification.status==="QUALIFIED_ACTUAL221"&&eq(a.record,p)&&a.module===p.module&&eq(a.source,p.source)&&eq(a.object,p.object));nq++;}
  for(const[aidx,a]of s.pending.entries()){const p=m.build_order[a.selected_index];test("exact earlier selected parent "+i+"/"+aidx,a.selected_index>=0&&a.selected_index<i&&a.status==="REVIEWED_PENDING_NATIVE_SAME_SELECTION"&&a.module===p.module&&eq(a.source,p.source)&&eq(a.driver,p.public_type_audit.source)&&eq(a.API,p.api)&&eq(a.peer,p.peer)&&a.peer_status===p.peer_status);np++;}
  test("whole supplier scope count "+i,s.counts.qualified===s.qualified.length&&s.counts.pending===s.pending.length&&s.counts.own===1&&s.counts.total===s.qualified.length+s.pending.length+1);
 }
 test("complete supplier reference partition",nq===309&&np===17);
 const fc=J("source_companions"),fi=J("source_companion_inverse");test("two source field companions",fc.subject_count===2&&fc.subjects.length===2&&fi.subjects.length===2&&fc.source_and_driver_changes===0&&fc.public_type_and_audit_changes===0);
 for(const[j,a]of fc.subjects.entries()){const before=J(j===0?"returned_boundary_API_before":"seam_API_before"),after=J("API_"+(j===0?6:7)),r=fi.subjects[j];
  test("source companion sole field "+j,a.added_field==="full_source_utf8"&&!("full_source_utf8" in before)&&eq(Object.fromEntries(Object.entries(after).filter(([k])=>k!=="full_source_utf8")),before));
  test("source companion full inverse "+j,eq(r.before.pin,a.original_API)&&eq(r.after.pin,a.selected_API)&&r.before.full_utf8===d[j===0?"returned_boundary_API_before":"seam_API_before"].raw&&r.after.full_utf8===d["API_"+(j===0?6:7)].raw);
 }
 const lc=J("lift_companion"),li=J("lift_driver_inverse");let ld=d.lift_driver_before.raw;
 test("Lift exact old/new driver inverse",eq(li.before,pin("lift_driver_before"))&&eq(li.after,pin("driver_3"))&&li.full_before_utf8===ld&&li.full_after_utf8===d.driver_3.raw&&li.edits.length===14);
 test("Lift scalar indexing equals recorded UTF16",Array.from(ld).length===ld.length&&Array.from(d.driver_3.raw).length===d.driver_3.raw.length);
 for(const[j,e]of li.edits.entries()){test("Lift exact audit edit "+j,ld.slice(e.start_utf16,e.start_utf16+e.before.length)===e.before&&e.before==="#print axioms "+e.name+"\n"&&e.after==="#print axioms "+lc.module+"."+e.name+"\n");ld=ld.slice(0,e.start_utf16)+e.after+ld.slice(e.start_utf16+e.before.length);}
 test("Lift full inverse exact final",ld===d.driver_3.raw);
 const la=J("lift_API_before"),ln=J("API_3"),lp=J("peer_3");test("Lift original full review retained",eq(lp.retained_full_source_type_API_review,pin("lift_peer_before"))&&eq(lp.source_driver_inverse,pin("lift_driver_inverse"))&&eq(lp.complete_metadata_inverse,pin("lift_metadata_inverse")));
 for(let i=0;i<14;i++)test("Lift complete type and command literal "+i,la.public_types[i].complete_source_type===ln.public_types[i].complete_source_type&&la.public_types[i].complete_imported_example===ln.public_types[i].complete_imported_example);
 test("ReturnedCap source and type remain uninvoked original",eq(m.build_order[1].source,pm.build_order[8].source)&&eq(m.build_order[1].public_type_audit.source,pm.build_order[8].public_type_audit.source)&&eq(m.build_order[1].audits,pm.build_order[8].audits));
 const rp=J("peer_1");test("ReturnedCap retained alias and fresh parent",eq(rp.retained_audit_alias_peer,pin("returned_peer_before"))&&eq(rp.current_parent.source,m.build_order[0].source)&&eq(rp.current_parent.driver,m.build_order[0].public_type_audit.source)&&eq(rp.current_parent.API,m.build_order[0].api)&&eq(rp.current_parent.peer,m.build_order[0].peer)&&rp.source_driver_and_public_type_unchanged===true);
 const rb=J("physical_authority_readback");test("physical actual221 authority closed",rb.commit==="7d29c3b0262bcebf095c2b089b667d1136ec4e2b"&&rb.status==="ALL_PATHS_MATCH"&&rb.paths===13&&rb.mismatches===0&&rb.checks.every(c=>c.matched));
 test("exact physical authority manifest",m.baseline.native43_adoption_checkpoint===rb.commit&&eq(m.baseline.native43_adoption_checkpoint_readback,pin("physical_authority_readback")));
 for(const[k,file]of [["providers221","PROVIDERS.json"],["current1171","CURRENT1171.json"],["adoption43","ADOPTION.json"],["ratification43","RATIFICATION.json"]])test("physical authority path "+k,rb.checks.some(c=>c.path==="research/checkpoints/494839-finite196-native43/adopted/"+file&&c.sha===pin(k).git_blob&&c.matched));
 const ri=J("routing_inverse");for(const r of ri.rows){const k=r.name==="data_workflow"?"gate_workflow":r.name,pk="prior_"+k;test("routing inverse full before "+k,r.full_before_utf8===d[pk].raw&&eq(r.before,pin(pk)));test("routing inverse full after "+k,r.full_after_utf8===d[k].raw&&eq(r.after,pin(k)));}
 const wf=route(d.prior_workflow.raw).replace("Copy214 exact existing objects","Copy221 exact existing objects").replace(JSON.stringify(pin("prior_controller")),JSON.stringify(pin("controller")));
 test("exact native workflow derivative",wf===d.workflow.raw);test("bootstrap full parse and compile",wf.includes('ast.parse(source_text, filename="CONTROLLER.py", mode="exec")')&&wf.includes('compile(parsed, "CONTROLLER.py", "exec", dont_inherit=True)'));
 test("bounded complete native bootstrap",4*Math.ceil(pin("controller").bytes/3)+2*Math.ceil(pin("controller").bytes/57)+4096<=ri.native_bootstrap.current_encoded_bound&&ri.native_bootstrap.current_encoded_bound===2097152);
 test("publisher literal namespace successor",route(d.prior_publisher.raw)===d.publisher.raw&&d.publisher.raw.startsWith("async function activateFinite196Native44()")&&d.publisher.raw.includes("/CONTROLLER.py")&&d.publisher.raw.includes("/MANIFEST.json"));
 const gate=J("gate_input"),og=J("prior_gate_input"),gi=J("gate_interface"),catalog=new Map(gate.documents.map(r=>[r.pin.git_blob,r.pin]));
 test("one exact final44 data case",gate.cases.length===1&&gate.cases[0].name==="fresh_native44_full_validation"&&eq(gate.cases[0].controller,pin("controller"))&&eq(gate.cases[0].manifest,pin("manifest"))&&eq(gate.cases[0].expected_counts,counts)&&gate.cases[0].expected_consumed_count===1171&&gate.cases[0].expected.outcome==="RETURNED");
 test("unchanged complete approved checker",pin("data_harness").git_blob==="424020fe9660fabdc394caa1816be8aa7ae6da83");
 test("complete unique pinned data catalog",catalog.size===gate.document_count&&gate.documents.length===570&&gate.document_count===570&&gate.document_bytes===80300969&&gate.documents.reduce((s,r)=>s+r.pin.bytes,0)===gate.document_bytes);
 for(const r of og.documents)test("retained complete data document "+r.pin.git_blob,eq(catalog.get(r.pin.git_blob),r.pin));
 for(const[k,p]of Object.entries(J("authority_input_map").documents))test("whole current authority gate document "+k,eq(catalog.get(p.git_blob),p));
 for(const k of ["controller","manifest","supplier_qualification","supplier_checks","providers221","current1171","adoption43","ratification43","physical_authority_readback","source_companions","lift_companion","lift_driver_inverse","lift_driver_before","returned_boundary_API_before","seam_API_before"])test("new exact gate document "+k,eq(catalog.get(pin(k).git_blob),pin(k)));
 for(let i=0;i<10;i++)for(const r of ["source","driver","API","peer"])test("exact target gate document "+r+"/"+i,eq(catalog.get(pin(r+"_"+i).git_blob),pin(r+"_"+i)));
 let gw=route(d.prior_gate_workflow.raw).replaceAll("native44-data-validation-complete","native44-data-validation").replace(JSON.stringify(pin("prior_gate_input")),JSON.stringify(pin("gate_input"))).replace('spec["document_count"] <= '+og.document_count,'spec["document_count"] <= '+gate.document_count).replace('spec["document_bytes"] <= 80 * 1024**2','spec["document_bytes"] <= '+gate.document_bytes);
 test("complete gate workflow derivative",gw===d.gate_workflow.raw);
 test("truthful data-only execution boundary",gi.execution_scope.whole_controller_ast_parse===true&&gi.execution_scope.selected_function_ast_compile===true&&gi.execution_scope.complete_controller_compile_without_module_execution===false&&gi.actual_entries===0&&gi.actual_origin===null&&gi.actual_result===null&&gi.automatic_retry===false);
 test("Root sole actual gate ownership",gate.expected_actual_helper_invocations===1&&gate.expected_extracted_validation_calls===1&&gate.original_closed_routes_reentered===false&&gate.automatic_retry===false);
 test("Root authority component review retained",J("authority_peer").findings.length===0&&J("authority_checks").comparisons===594&&J("authority_checks").findings.length===0);
 return {schema:"P196_NATIVE44_CONTROL_STATIC_CHECKS_V1",status:findings.length?"INVALID_PREPARATION":"CLOSED_STATIC_PREPARATION_PENDING_ROOT_PYTHON_GATE",subject:{controller:pin("controller"),manifest:pin("manifest"),workflow:pin("workflow"),publisher:pin("publisher")},comparisons:checks.length,checks,findings,execution:{native_invocations:0,controller_invocations:0,source_compiler_invocations:0,type_compiler_invocations:0,observer_invocations:0,adopter_invocations:0,Python_predicate_evaluations:0,original_endpoint_requests:0,ref_mutations:0},scope:"Pure static whole-byte, complete type and exact metadata review. Root independently reviews and performs the full CPython predicate gate before native activation."};
}
