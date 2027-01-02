function checkFinite196Native46Controls(input,H){
 const d=input.documents,checks=[],findings=[],eq=(a,b)=>H.equal(a,b),J=k=>JSON.parse(d[k].raw),pin=k=>d[k].pin;
 const test=(name,ok)=>{checks.push({name,ok:!!ok});if(!ok)findings.push(name);};
 for(const k of Object.keys(d).sort())test("whole pinned document "+k,eq(H.textPin(d[k].raw),pin(k)));
 const old=d.prior_controller.raw,cur=d.controller.raw,m=J("manifest"),pm=J("prior_manifest"),inv=J("controller_inverse");
 const fn=(s,n)=>{const match=new RegExp("^def "+n+"\\(","m").exec(s);if(!match)throw Error(n);const a=match.index,b=s.indexOf("\ndef ",a+5);return s.slice(a,b<0?undefined:b);};
 const route45=s=>s.replace(/Native45(?![0-9])/g,"Native46").replace(/native45(?![0-9])/g,"native46").replace(/NATIVE45(?![0-9])/g,"NATIVE46");
 const route44=s=>s.replace(/Native44(?![0-9])/g,"Native46").replace(/native44(?![0-9])/g,"native46").replace(/NATIVE44(?![0-9])/g,"NATIVE46");
 let f=old;for(const[rn,r]of inv.regions.entries()){test("whole inverse forward "+rn,f.slice(r.start_utf16,r.start_utf16+r.before.length)===r.before);f=f.slice(0,r.start_utf16)+r.after+f.slice(r.start_utf16+r.before.length);}test("whole forward controller",f===cur);
 let back=cur;for(const r of [...inv.regions].reverse()){test("whole inverse reverse "+r.name,back.slice(r.start_utf16,r.start_utf16+r.after.length)===r.after);back=back.slice(0,r.start_utf16)+r.before+back.slice(r.start_utf16+r.after.length);}test("whole reverse controller",back===old);
 test("seventeen exact controller regions",inv.regions.length===17);test("inverse identities",eq(inv.before,pin("prior_controller"))&&eq(inv.after,pin("controller"))&&eq(inv.manifest,pin("manifest")));
 for(const n of ["require","sha","blobsha","check","save","strings","transport_event","request","download","imports_of","install_runtime","audits","api_json","get_blob","content_at","invoke_original_guard","import_type_audit","install_fresh_object","identity","encode_json","select_path","emit_cloud_files","publish_blob"])test("literal function "+n,fn(old,n)===fn(cur,n));
 test("activation schema only",fn(old,"activation_guard").replace(/NATIVE45(?![0-9])/g,"NATIVE46")===fn(cur,"activation_guard"));
 test("restore authority label only",fn(old,"restore_qualified").replace("COPIED_ACTUAL221_EXISTING_SCOPE_NO_REEXECUTION","COPIED_ACTUAL225_EXISTING_SCOPE_NO_REEXECUTION")===fn(cur,"restore_qualified"));
 for(const n of ["main","preserve_current_evidence","write_api"])test("output route only "+n,route45(fn(old,n))===fn(cur,n));
 const ov=fn(old,"validate_inputs"),cv=fn(cur,"validate_inputs"),anchor='    available = {p["module"] for p in providers}';
 test("complete generic source type and audit gate literal",ov.slice(ov.indexOf(anchor))===cv.slice(cv.indexOf(anchor)));
 const preload='    prior_manifest44 = json.loads(get_blob(m["baseline"]["native44_original_manifest"]))\n';
 test("exact frozen44 proof manifest preload",cv.split(preload).length===2&&cv.indexOf(preload)<cv.indexOf('    providers44 ='));
 test("exact original45 proof manifest identity",eq(m.baseline.native44_original_manifest,pin("prior_manifest")));
 test("eight reference kinds eleven exact freezes",inv.historical_selection_freezes.length===8&&inv.historical_selection_freezes.reduce((s,r)=>s+r.count,0)===11);
 const selectionRegion=inv.regions.find(r=>r.name==="freeze exact historical44 proof selection and add actual225 authority");let frozen=selectionRegion.before;
 for(const r of inv.historical_selection_freezes){test("historical reference multiplicity "+r.before,frozen.split(r.before).length-1===r.count);frozen=frozen.split(r.before).join(r.after);}
 test("complete frozen history and exact inserted blocks",selectionRegion.after===frozen+d.authority_block.raw+d.physical_block.raw+d.selection_block.raw);
 for(const[role,field]of [["authority_block","block"],["physical_block","physical_checkpoint_block"],["selection_block","fixed_selection_block"]]){test("single literal inserted block "+role,cv.split(d[role].raw).length===2);test("manifest exact inserted block "+role,eq(m.authority_component[field],pin(role)));}
 test("literal numeric native311 runtime",fn(cur,"install_runtime")===fn(old,"install_runtime")&&fn(cur,"invoke_original_guard")===fn(old,"invoke_original_guard")&&!cur.includes("native461-runtime-"));
 const counts={copied_providers:225,copied_object_bytes:128749088,new_sources:9,source_bytes:86704,drivers:9,driver_bytes:17299,public_types:29,ordered_audits:29};
 test("exact fixed counts",eq(m.counts,counts));test("current manifest pin literal",cur.includes("MANIFEST_PIN="+JSON.stringify(pin("manifest"))));test("exact controller counts",cur.includes("EXPECTED_COUNTS="+JSON.stringify(counts)));
 test("exact current consumption constant",cur.includes("\nCURRENT_CONSUMED_COUNT=1177\n"));
 test("native46 manifest route",m.schema==="P196_FINITE196_NATIVE46_MANIFEST_V1"&&m.checkpoint_root==="research/checkpoints/494839-finite196-native46"&&m.workflow_path===".github/workflows/research-494839-finite196-native46-once.yml"&&m.activation_path===m.checkpoint_root+"/ACTIVATE.json");
 for(const k of ["runtime","official_sdk_modules","sdk_provenance","limits","preservation"])test("literal runtime and policy "+k,eq(m[k],pm[k]));
 for(const[k,v]of Object.entries(pm.baseline))test("literal retained baseline "+k,eq(m.baseline[k],v));
 for(const[k,v]of Object.entries(J("authority_baseline")))test("exact current225 baseline "+k,eq(m.baseline[k],v));
 for(const k of Object.keys(pm).filter(k=>k.startsWith("historical_")||k.endsWith("zero_entry_history")))test("literal historical manifest "+k,eq(m[k],pm[k]));
 for(const[field,suffix]of [["current_parent_qualification","current_parent_qualification"],["current_source_metadata_adjuncts","source_metadata_adjuncts"],["authority_component","authority_component"],["qualification","qualification"],["validation_data_preflight","complete_validation_preflight"],["source_packet_checkpoint","source_packet_checkpoint"]])test("retained original44 field "+field,eq(m["historical_native44_"+suffix],pm[field]));
 const providers=J("providers225").providers,prior=J("providers221").providers,current=J("current1177"),adopt=J("adoption45");
 test("actual225 and retained221 counts",providers.length===225&&prior.length===221);for(let i=0;i<221;i++)test("literal whole prior221 row "+i,eq(providers[i],prior[i]));
 test("actual object byte total",providers.reduce((s,p)=>s+p.object.bytes,0)===128749088);
 test("exact actual45 partition",adopt.source_and_type_admissions.length===4&&adopt.provider_count_after_admission===225&&adopt.consumed.length===6&&adopt.rejected_sources.length===2&&adopt.uninvoked.length===4&&adopt.unresolved_sources.length===0);
 test("ten actual45 full types",adopt.source_and_type_admissions.reduce((s,a)=>s+a.public_types,0)===10);
 for(const[i,a]of adopt.source_and_type_admissions.entries())test("actual45 appended whole qualification "+i,providers[221+i].module===a.module&&eq(providers[221+i].source,a.source)&&eq(providers[221+i].object,a.object)&&a.ordered_source_audits.length===a.public_types&&eq(a.ordered_source_audits,a.ordered_type_audits));
 test("actual current1177 exact",current.count===1177&&current.excluded_source_ids.length===1177&&eq(m.current_consumption,{authority:pin("current1177"),count:1177,excluded_source_ids:current.excluded_source_ids}));
 const fixed=J("fixed_nine");test("fixed nine literal ordered rows",eq(fixed.build_order,m.build_order)&&eq(fixed.counts,counts));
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
 test("complete nine source type byte totals",selected.size===9&&sb===86704&&db===17299&&ptc===29&&audc===29);
 for(const[ni,oi]of [[2,4],[3,5],[4,6],[5,9]])test("exact uninvoked prior45 source and driver "+ni,eq(m.build_order[ni].source,pm.build_order[oi].source)&&eq(m.build_order[ni].public_type_audit.source,pm.build_order[oi].public_type_audit.source)&&adopt.uninvoked.some(x=>x.index===oi&&eq(x.source,m.build_order[ni].source)));
 for(const[ni,oi]of [[0,2],[1,3]])test("fresh repair identity from exact rejected prior45 "+ni,m.build_order[ni].source.git_blob!==pm.build_order[oi].source.git_blob&&eq(m.build_order[ni].public_type_audit.source,pm.build_order[oi].public_type_audit.source)&&adopt.rejected_sources.some(x=>x.index===oi&&eq(x.source,pm.build_order[oi].source)));
  const q=J("supplier_qualification"),qp=J("supplier_checks"),parent=J("parent_interfaces"),parentPeer=J("parent_interface_peer"),uintake=J("unentered_intake"),smap=J("selection_input_map");
 test("exact current qualification manifest",eq(m.current_parent_qualification,pin("supplier_qualification"))&&eq(m.current_source_metadata_adjuncts,[pin("supplier_qualification"),pin("parent_interfaces"),pin("parent_interface_peer"),pin("unentered_intake")]));
 test("current225 supplier actual authority",eq(q.authority,{providers:pin("providers225"),current:pin("current1177"),adoption:pin("adoption45"),ratification:pin("ratification45")}));
 test("complete closed supplier counts",eq(q.counts,{subjects:9,source_bytes:86704,driver_bytes:17299,public_types:29,ordered_audits:29,qualified_references:279,reviewed_pending_references:22,unique_qualified_modules:47,own:9,actual_provider_count:225,retained_provider_prefix:221}));
 test("complete closed supplier report",qp.comparisons===1523&&qp.checks.length===1523&&qp.checks.every(x=>x.ok===true)&&qp.findings.length===0&&qp.actual_invocations===0&&eq(q.static.checks,pin("supplier_checks")));
 test("supplier current fixed target locator",eq(q.exact_current_target_selectors,pin("fixed_nine")));
 test("supplier retained parent interfaces",eq(q.repaired_parent_interfaces.packet,pin("parent_interfaces"))&&eq(q.repaired_parent_interfaces.distinct_peer,pin("parent_interface_peer"))&&q.repaired_parent_interfaces.complete_headers===44&&q.repaired_parent_interfaces.used_whole_bodies===17&&q.repaired_parent_interfaces.consumer_API_changes===0);
 const owners=new Set();let qualifiedCount=0,pendingCount=0;
 for(const[i,s]of q.subjects.entries()){
  const t=m.build_order[i];
  test("supplier exact target "+i,s.index===i&&eq([s.module,s.source,s.driver,s.API,s.primary_API,s.peer,s.peer_status],[t.module,t.source,t.public_type_audit.source,t.api,t.api,t.peer,t.peer_status])&&eq(s.authority,q.authority)&&s.own_status==="SOURCE_ONLY_UNCOMPILED");
  test("supplier complete scopes "+i,s.counts.qualified===s.qualified.length&&s.counts.pending===s.pending.length&&s.counts.own===1&&s.counts.total===s.qualified.length+s.pending.length+1&&s.primary_API_and_closure_unchanged===true);
  test("supplier literal type and audit projection "+i,s.full_public_type_count===t.public_type_audit.public_type_count&&eq(s.ordered_axiom_audits,t.audits)&&eq(s.source_audit_projection.qualified,t.audits)&&eq(s.source_audit_projection.raw,auditArgs(d["source_"+i].raw))&&s.source_audit_projection.namespace===t.namespace);
  for(const[j,r]of s.qualified.entries()){const z=r.qualification,prow=providers[z.provider_index];test("qualified whole row "+i+"/"+j,eq(z.authority,pin("providers225"))&&eq(z.path,["providers",z.provider_index])&&z.provider_index>=0&&z.provider_index<225&&z.status==="QUALIFIED_ACTUAL225"&&eq(r.record,prow)&&eq([r.module,r.source,r.object],[prow.module,prow.source,prow.object]));owners.add(r.module);qualifiedCount++;}
  for(const[j,r]of s.pending.entries()){
   const tpar=m.build_order[r.selected_index];
   test("pending earlier full tuple "+i+"/"+j,r.selected_index>=0&&r.selected_index<i&&eq([r.module,r.source,r.driver,r.API,r.primary_API,r.peer,r.peer_status],[tpar.module,tpar.source,tpar.public_type_audit.source,tpar.api,tpar.api,tpar.peer,tpar.peer_status])&&r.status==="REVIEWED_PENDING_NATIVE_SAME_SELECTION");
   if(!eq(r.historical_source,r.source))test("pending repair exact interface resolution "+i+"/"+j,r.current_source_resolution?.kind==="MEASURED_REPAIR_PUBLIC_INTERFACE_RETAINED"&&eq(r.current_source_resolution.interface_packet,pin("parent_interfaces"))&&eq(r.current_source_resolution.distinct_interface_peer,pin("parent_interface_peer"))&&parent.repair_interfaces.some(x=>eq(x.before,r.historical_source)&&eq(x.after,r.source)&&eq(x.source_inverse,r.current_source_resolution.source_inverse)));
   pendingCount++;
  }
 }
 test("all exact qualified and pending scopes",qualifiedCount===279&&pendingCount===22&&owners.size===47);
 test("closed distinct repaired parent peer",parentPeer.status==="CLOSED_BOUNDED_METADATA_REVIEW_PENDING_NATIVE"&&parentPeer.comparisons===1298&&parentPeer.findings.length===0&&eq(parentPeer.subject.packet,pin("parent_interfaces"))&&eq(parentPeer.subject.selection,parent.selection)&&parentPeer.exact_header_count===44&&parentPeer.complete_used_contract_count===17&&parentPeer.changed_used_contract_bodies===0&&parentPeer.consumer_API_changes===0);
 test("whole parent interface inventory",parent.repair_interfaces.length===2&&parent.consumer_contract_bindings.length===17&&eq(parent.counts,{repaired_parents:2,unchanged_complete_declaration_headers:44,resolved_consumer_contracts:17,changed_resolved_contract_bodies:0})&&parent.findings.length===0);
 for(const[i,r]of parent.repair_interfaces.entries()){
  test("exact reviewed repaired parent "+i,eq(r.after,m.build_order[i].source)&&eq(r.before,pm.build_order[i+2].source)&&eq(r.driver,m.build_order[i].public_type_audit.source)&&r.all_headers_literal&&r.non_theorem_definitions_literal);
  for(const[j,x]of r.rows.entries())test("complete literal repaired parent header "+i+"/"+j,x.header_literal===true&&eq(H.textPin(x.header),x.header_identity));
 }
 test("all44 headers",parent.repair_interfaces.reduce((n,r)=>n+r.rows.length,0)===44);
 const byModule=new Map(m.build_order.map(t=>[t.module,t]));
 for(const[i,c]of parent.consumer_contract_bindings.entries()){
  const target=byModule.get(c.consumer),ct=c.selected_contract,owner=byModule.get(ct.module),API=J("API_"+target.index),src=d["source_"+owner.index].raw;
  test("exact historical complete API row "+i,eq(c.consumer_API,target.api)&&eq(select(API,smap.contract_paths[i]),c.historical_contract)&&c.contract_index===c.historical_contract.index);
  test("whole used body and header literal "+i,c.full_source_header_literal&&c.whole_declaration_literal&&c.primary_consumer_API_unchanged&&ct.full_header===c.historical_contract.full_header&&ct.full_declaration===c.historical_contract.full_declaration&&eq(H.textPin(ct.full_header),ct.header_identity)&&eq(H.textPin(ct.full_declaration),ct.declaration_identity));
  test("exact current source UTF16 and UTF8 extents "+i,eq(ct.source,owner.source)&&src.slice(ct.source_start_utf16,ct.source_end_utf16)===ct.full_declaration&&H.utf8(src.slice(0,ct.source_start_utf16)).length===ct.source_start_byte&&H.utf8(src.slice(0,ct.source_end_utf16)).length===ct.source_end_byte);
  test("exact current pending owner qualification "+i,eq(ct.current_qualification,{status:"REVIEWED_PENDING_NATIVE_SAME_SELECTION",module:owner.module,source:owner.source,driver:owner.public_type_audit.source,API:owner.api,peer:owner.peer}));
 }
 test("four unchanged uninvoked intake",uintake.subjects.length===4&&eq(uintake.prior_proof_manifest,pin("prior_manifest"))&&uintake.no_native45_successful_source_reentry===true&&eq(q.retained_native45_uninvoked.input,pin("unentered_intake")));
 for(const[i,a]of q.retained_native45_uninvoked.subjects.entries()){
  const oldt=pm.build_order[a.native45_index],newt=m.build_order[a.selected_index],row=J("uninvoked_"+i);
  test("original uninvoked whole current identity "+i,eq(a.source,oldt.source)&&eq(a.source,newt.source)&&eq(a.driver,oldt.public_type_audit.source)&&eq(a.driver,newt.public_type_audit.source)&&adopt.uninvoked.some(r=>eq(r,a.actual_disposition))&&a.source_and_driver_change_allowed===false&&eq(a.explicit_uninvoked,pin("uninvoked_"+i))&&row.status==="EXPLICIT_UNINVOKED"&&row.compiler_invocations===0&&eq(row.source,a.source));
 }
 const selectionInput={fixed_targets:d.fixed_nine,supplier_qualification:d.supplier_qualification,parent_interfaces:d.parent_interfaces,parent_interface_peer:d.parent_interface_peer,unentered_intake:d.unentered_intake,contract_paths:smap.contract_paths};
 test("whole selection block reproducible",Function(d.selection_builder.raw+";return buildNative46SelectionBlock;")()(selectionInput,H)===d.selection_block.raw&&eq(smap.builder,pin("selection_builder"))&&eq(smap.block,pin("selection_block")));
 const rb=J("physical_authority_readback");test("physical actual225 authority closed",rb.commit==="0eefe32176af0438c97b917240ad01ce59128c2d"&&rb.status==="ALL_PATHS_MATCH"&&rb.paths===163&&rb.mismatches===0&&rb.checks.every(c=>c.matched));
 test("exact physical authority manifest",m.baseline.native45_adoption_checkpoint===rb.commit&&eq(m.baseline.native45_adoption_checkpoint_readback,pin("physical_authority_readback")));
 for(const[k,file]of [["providers225","PROVIDERS.json"],["current1177","CURRENT.json"],["adoption45","ADOPTION.json"],["ratification45","RATIFICATION.json"]])test("physical authority path "+k,rb.checks.some(c=>c.path==="research/checkpoints/494839-finite196-native45/"+file&&c.sha===pin(k).git_blob&&c.matched));
 const physicalInput=J("physical_input_map");test("physical builder whole checkpoint input",eq(physicalInput.builder_input.readback,pin("physical_authority_readback"))&&eq(physicalInput.builder_input.checkpoint,m.source_packet_checkpoint));
 for(const x of physicalInput.builder_input.required_paths)test("complete actual adoption physical role "+x.role,rb.checks.some(r=>r.path===x.path&&r.sha===x.pin.git_blob&&r.matched));

  const ri=J("routing_inverse");for(const r of ri.rows){const k=r.name==="data_workflow"?"gate_workflow":r.name,pk="prior_"+k;test("routing inverse full before "+k,r.full_before_utf8===d[pk].raw&&eq(r.before,pin(pk)));test("routing inverse full after "+k,r.full_after_utf8===d[k].raw&&eq(r.after,pin(k)));}
 let wf=route45(d.prior_workflow.raw).replace("Copy221 exact existing objects","Copy225 exact existing objects").replace(JSON.stringify(pin("prior_controller")),JSON.stringify(pin("controller")));
 const encoded=ri.native_bootstrap.current_encoded_bound;
 if(encoded!==2097152)wf=wf.replace("data=response.read(2097153)","data=response.read("+(encoded+1)+")").replace("assert len(data)<=2097152","assert len(data)<="+encoded);
 test("exact native workflow derivative",wf===d.workflow.raw);test("bootstrap full parse and compile",wf.includes('ast.parse(source_text, filename="CONTROLLER.py", mode="exec")')&&wf.includes('compile(parsed, "CONTROLLER.py", "exec", dont_inherit=True)'));
 test("bounded complete native bootstrap",4*Math.ceil(pin("controller").bytes/3)+2*Math.ceil(pin("controller").bytes/57)+4096<=encoded&&encoded>=2097152&&encoded%1048576===0);
 test("publisher literal namespace successor",route45(d.prior_publisher.raw)===d.publisher.raw&&d.publisher.raw.startsWith("async function activateFinite196Native46()")&&d.publisher.raw.includes("/CONTROLLER.py")&&d.publisher.raw.includes("/MANIFEST.json"));
 const peerToken="CLOSED_COMPACT_FINITE196_NATIVE46_CONTROL",releaseToken="ROOT_RELEASED_FIXED_FRESH_SOURCE_NATIVE_BATCH";
 test("literal matching controller and publisher peer consumer",fn(cur,"activation_guard").includes('peer["status"] == "'+peerToken+'"')&&d.publisher.raw.includes('peer.status!=="'+peerToken+'"')&&d.publisher.raw.indexOf('peer.status!=="'+peerToken+'"')<d.publisher.raw.indexOf("const ap=await IO.put("));
 test("exact peer subject and findings checks retained",d.publisher.raw.includes('peer.subject')&&d.publisher.raw.includes("peer.findings.length!==0")&&ri.activation_consumer.peer_status===peerToken&&ri.activation_consumer.peer_layout==="subject"&&eq(ri.activation_consumer.peer_subject_fields,["controller","manifest","workflow"]));
 test("literal matching flat Root release consumer",fn(cur,"activation_guard").includes('release["status"] == "'+releaseToken+'"')&&d.publisher.raw.includes('release.status!=="'+releaseToken+'"')&&ri.activation_consumer.release_layout==="flat"&&eq(ri.activation_consumer.release_fields,["controller","manifest","workflow","peer"]));
 const gate=J("gate_input"),og=J("prior_gate_input"),gi=J("gate_interface"),catalog=new Map(gate.documents.map(r=>[r.pin.git_blob,r.pin]));
 test("one exact final46 data case",gate.cases.length===1&&gate.cases[0].name==="fresh_native46_full_validation"&&eq(gate.cases[0].controller,pin("controller"))&&eq(gate.cases[0].manifest,pin("manifest"))&&eq(gate.cases[0].expected_counts,counts)&&gate.cases[0].expected_consumed_count===1177&&gate.cases[0].expected.outcome==="RETURNED");
 test("unchanged complete approved checker",pin("data_harness").git_blob==="424020fe9660fabdc394caa1816be8aa7ae6da83");
 test("complete unique pinned data catalog",catalog.size===gate.document_count&&gate.documents.length===gate.document_count&&gate.documents.reduce((s,r)=>s+r.pin.bytes,0)===gate.document_bytes);
 for(const r of og.documents)test("retained complete data document "+r.pin.git_blob,eq(catalog.get(r.pin.git_blob),r.pin));
 for(const[k,p]of Object.entries(J("authority_input_map").documents))test("whole current authority gate document "+k,eq(catalog.get(p.git_blob),p));
 for(const k of ["controller","manifest","supplier_qualification","supplier_checks","providers225","current1177","adoption45","ratification45","physical_authority_readback"])test("new exact gate document "+k,eq(catalog.get(pin(k).git_blob),pin(k)));
 for(let i=0;i<9;i++)for(const r of ["source","driver","API","peer"])test("exact target gate document "+r+"/"+i,eq(catalog.get(pin(r+"_"+i).git_blob),pin(r+"_"+i)));
 let gw=route44(d.prior_gate_workflow.raw).replace(JSON.stringify(pin("prior_gate_input")),JSON.stringify(pin("gate_input"))).replace('spec["document_count"] <= '+og.document_count,'spec["document_count"] <= '+gate.document_count).replace('spec["document_bytes"] <= '+og.document_bytes,'spec["document_bytes"] <= '+gate.document_bytes);
 test("complete gate workflow derivative",gw===d.gate_workflow.raw);
 test("truthful data-only execution boundary",gi.execution_scope.whole_controller_ast_parse===true&&gi.execution_scope.selected_function_ast_compile===true&&gi.execution_scope.complete_controller_compile_without_module_execution===false&&gi.actual_entries===0&&gi.actual_origin===null&&gi.actual_result===null&&gi.automatic_retry===false);
 test("Root sole actual gate ownership",gate.expected_actual_helper_invocations===1&&gate.expected_extracted_validation_calls===1&&gate.original_closed_routes_reentered===false&&gate.automatic_retry===false);
 const closure=J("selected_call_closure");test("complete selected function closure",closure.function_count===10&&closure.unapproved.length===0&&closure.selected_formatted_strings===0&&eq(closure.controller,pin("controller"))&&eq(closure.checker,pin("data_harness"))&&closure.actual_invocations===0);
 test("index restricted to retained four AST shapes",d.data_harness.raw.includes('ALLOWED_METHODS = {')&&!d.data_harness.raw.slice(d.data_harness.raw.indexOf("ALLOWED_METHODS = {"),d.data_harness.raw.indexOf("\n}",d.data_harness.raw.indexOf("ALLOWED_METHODS = {"))+2).includes('"index"')&&d.data_harness.raw.includes("exact_prior_validation_index_call"));
 const ac=J("authority_checks");test("bounded authority static findings empty",Array.isArray(ac.findings)&&ac.findings.length===0&&Array.isArray(ac.checks)&&ac.checks.length===ac.comparisons&&ac.checks.every(c=>c.ok===true));

 return {schema:"P196_NATIVE46_CONTROL_STATIC_CHECKS_V1",status:findings.length?"INVALID_PREPARATION":"CLOSED_STATIC_PREPARATION_PENDING_ROOT_PYTHON_GATE",subject:{controller:pin("controller"),manifest:pin("manifest"),workflow:pin("workflow"),publisher:pin("publisher")},comparisons:checks.length,checks,findings,execution:{native_invocations:0,controller_invocations:0,source_compiler_invocations:0,type_compiler_invocations:0,observer_invocations:0,adopter_invocations:0,Python_predicate_evaluations:0,original_endpoint_requests:0,ref_mutations:0},scope:"Pure static whole-byte, complete type and exact metadata review. Root independently reviews and performs the full CPython predicate gate before native activation."};
}
