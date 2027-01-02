function checkFinite196Native48Controls(input,H){
 const d=input.documents,checks=[],findings=[],eq=(a,b)=>H.equal(a,b),J=k=>JSON.parse(d[k].raw),pin=k=>d[k].pin;
 const test=(name,ok)=>{checks.push({name,ok:!!ok});if(!ok)findings.push(name);};
 const select=(o,path)=>path.reduce((v,k)=>v[k],o);
 for(const k of Object.keys(d).sort())test("whole pinned document "+k,eq(H.textPin(d[k].raw),pin(k)));
 const old=d.prior_controller.raw,cur=d.controller.raw,m=J("manifest"),pm=J("prior_manifest"),inv=J("controller_inverse"),hist=J("historical_preparation");
 const fn=(s,n)=>{const match=new RegExp("^def "+n+"\\(","m").exec(s);if(!match)throw Error(n);const a=match.index,b=s.indexOf("\ndef ",a+5);return s.slice(a,b<0?undefined:b);};
 const route=s=>s.replace(/Native47(?![0-9])/g,"Native48").replace(/native47(?![0-9])/g,"native48").replace(/NATIVE47(?![0-9])/g,"NATIVE48");
 let f=old;for(const[rn,r]of inv.regions.entries()){test("whole inverse forward "+rn,f.slice(r.start_utf16,r.start_utf16+r.before.length)===r.before);f=f.slice(0,r.start_utf16)+r.after+f.slice(r.start_utf16+r.before.length);}test("whole forward controller",f===cur);
 let back=cur;for(const r of [...inv.regions].reverse()){test("whole inverse reverse "+r.name,back.slice(r.start_utf16,r.start_utf16+r.after.length)===r.after);back=back.slice(0,r.start_utf16)+r.before+back.slice(r.start_utf16+r.after.length);}test("whole reverse controller",back===old);
 test("sixteen exact controller regions",inv.regions.length===16);
 test("inverse identities",eq(inv.before,pin("prior_controller"))&&eq(inv.after,pin("controller"))&&eq(inv.manifest,pin("manifest")));
 for(const n of ["require","sha","blobsha","check","save","strings","transport_event","request","download","imports_of","install_runtime","audits","api_json","get_blob","content_at","invoke_original_guard","import_type_audit","install_fresh_object","identity","encode_json","select_path","emit_cloud_files","publish_blob"])test("literal function "+n,fn(old,n)===fn(cur,n));
 test("activation namespace only",fn(old,"activation_guard").replace(/NATIVE47(?![0-9])/g,"NATIVE48")===fn(cur,"activation_guard"));
 test("accepted-copy authority label only",fn(old,"restore_qualified").replace("COPIED_ACTUAL229_EXISTING_SCOPE_NO_REEXECUTION","COPIED_ACTUAL233_EXISTING_SCOPE_NO_REEXECUTION")===fn(cur,"restore_qualified"));
 for(const n of ["main","preserve_current_evidence","write_api"])test("output route only "+n,route(fn(old,n))===fn(cur,n));
 const ov=fn(old,"validate_inputs"),cv=fn(cur,"validate_inputs"),anchor='    available = {p["module"] for p in providers}';
 test("complete generic source type and audit gate literal",ov.slice(ov.indexOf(anchor))===cv.slice(cv.indexOf(anchor)));
 test("exact preloaded original47 manifest",cv.split(hist.preload_utf8).length===2&&eq(m.baseline.native47_original_manifest,pin("prior_manifest")));
 test("exact historical47 source span",eq(H.textPin(old.slice(hist.before_span.offset,hist.before_span.end)),hist.before_span.pin));
 let frozen=old.slice(hist.before_span.offset,hist.before_span.end);
 for(const[rn,r]of hist.inverse_regions.entries()){test("historical47 sequential freeze "+rn,frozen.slice(r.offset,r.offset+r.before.length)===r.before);frozen=frozen.slice(0,r.offset)+r.after+frozen.slice(r.offset+r.before.length);}
 test("twelve exact historical47 freezes",hist.inverse_regions.length===12&&frozen===hist.prepared_utf8&&eq(H.textPin(frozen),hist.prepared_pin));
 const region=inv.regions.find(r=>r.name==="freeze exact historical47 and append current233 blocks");
 test("complete frozen history and exact inserted blocks",!!region&&region.before===old.slice(hist.before_span.offset,hist.before_span.end)&&region.after===hist.preload_utf8+frozen+d.authority_block.raw+d.physical_block.raw+d.selection_block.raw);
 for(const[role,field]of [["authority_block","block"],["physical_block","physical_checkpoint_block"],["selection_block","fixed_selection_block"]]){test("single literal current block "+role,cv.split(d[role].raw).length===2);test("manifest exact current block "+role,eq(m.authority_component[field],pin(role)));}
 test("literal numeric native311 runtime",fn(cur,"install_runtime")===fn(old,"install_runtime")&&fn(cur,"invoke_original_guard")===fn(old,"invoke_original_guard")&&!cur.includes("native481-runtime-"));
 const counts={copied_providers:233,copied_object_bytes:134077296,new_sources:9,source_bytes:51733,drivers:9,driver_bytes:11131,public_types:18,ordered_audits:16};
 test("exact fixed counts",eq(m.counts,counts));test("current manifest pin",cur.includes("MANIFEST_PIN="+JSON.stringify(pin("manifest"))));test("exact controller counts",cur.includes("EXPECTED_COUNTS="+JSON.stringify(counts)));test("exact exclusion constant",cur.includes("\nCURRENT_CONSUMED_COUNT=1189\n"));
 test("native48 routes",m.schema==="P196_FINITE196_NATIVE48_MANIFEST_V1"&&m.checkpoint_root==="research/checkpoints/494839-finite196-native48"&&m.workflow_path===".github/workflows/research-494839-finite196-native48-once.yml"&&m.activation_path===m.checkpoint_root+"/ACTIVATE.json");
 for(const k of ["runtime","official_sdk_modules","sdk_provenance","limits","preservation"])test("literal runtime and policy "+k,eq(m[k],pm[k]));
 for(const[k,v]of Object.entries(pm.baseline))test("literal retained baseline "+k,eq(m.baseline[k],v));
 for(const[k,v]of Object.entries(J("authority_baseline")))test("exact current233 baseline "+k,eq(m.baseline[k],v));
 for(const k of Object.keys(pm).filter(k=>k.startsWith("historical_")||k.endsWith("zero_entry_history")))test("literal historical manifest "+k,eq(m[k],pm[k]));
 for(const[field,suffix]of [["current_parent_qualification","current_parent_qualification"],["current_source_metadata_adjuncts","source_metadata_adjuncts"],["authority_component","authority_component"],["qualification","qualification"],["validation_data_preflight","complete_validation_preflight"],["source_packet_checkpoint","source_packet_checkpoint"]])test("retained original47 field "+field,eq(m["historical_native47_"+suffix],pm[field]));
 const providers=J("providers233").providers,prior=J("providers229").providers,current=J("current1189"),adopt=J("adoption47");
 test("actual233 and retained229 counts",providers.length===233&&prior.length===229);for(let i=0;i<229;i++)test( "literal whole prior229 row "+i,eq(providers[i],prior[i]));
 test("actual object byte total",providers.reduce((s,p)=>s+p.object.bytes,0)===134077296);
 test("exact original47 partition",adopt.source_and_type_admissions.length===4&&adopt.provider_count_after_admission===233&&adopt.consumed.length===6&&adopt.rejected_sources.length===2&&adopt.uninvoked.length===4&&adopt.unresolved_sources.length===0);
 test("thirteen actual47 full types",adopt.source_and_type_admissions.reduce((s,a)=>s+a.public_types,0)===13);
 for(const[i,a]of adopt.source_and_type_admissions.entries())test("actual47 appended whole qualification "+i,providers[229+i].module===a.module&&eq(providers[229+i].source,a.source)&&eq(providers[229+i].object,a.object)&&a.ordered_source_audits.length===a.public_types&&eq(a.ordered_source_audits,a.ordered_type_audits));
 test("exact current1189",current.count===1189&&current.excluded_source_ids.length===1189&&eq(m.current_consumption,{authority:pin("current1189"),count:1189,excluded_source_ids:current.excluded_source_ids}));
 const fixed=J("fixed_nine");test("fixed nine literal rows",eq(fixed.build_order,m.build_order)&&eq(fixed.counts,counts));
 const imports=s=>[...s.matchAll(/^import\s+([A-Za-z0-9_.]+)\s*$/gm)].map(x=>x[1]),auditArgs=s=>[...s.matchAll(/^#print axioms\s+([^\s]+)/gm)].map(x=>x[1]),norm=s=>s.replace(/\s+/g," ").trim();
 const quant=h=>{const z=/^(?:theorem|def|abbrev)\s+\S+\s*/.exec(h);if(!z)return null;const tail=h.slice(z[0].length);let depth=0,at=-1;for(let i=0;i<tail.length;i++){if("([{".includes(tail[i]))depth++;else if(")]}".includes(tail[i]))depth--;else if(tail[i]===":"&&depth===0){at=i;break;}}if(at<0)return null;const bind=tail.slice(0,at).trim(),body=tail.slice(at+1).trim();return bind?"∀ "+bind+",\n"+body:body;};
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
  test("complete imported type commands "+i,(dr.raw.match(/^(?:#check|example)\b/gm)||[]).length===pt.public_type_count);
  test("single complete imported driver map "+i,eq(m.public_type_audits_by_module[t.module],pt));
  for(const[j,pub]of a.public_types.entries()){
   const typ=pub.complete_source_type,head=pub.complete_source_header;let present=typeof typ==="string"&&typ.length>0&&s.raw.includes(typ);
   if(!present&&typeof head==="string"&&s.raw.includes(head)){const qt=quant(head);present=qt!==null&&norm(qt)===norm(typ);}
   if(!present&&Number.isInteger(pub.source_start_utf16)&&Number.isInteger(pub.source_end_utf16)){let dec=s.raw.slice(pub.source_start_utf16,pub.source_end_utf16);const cut=dec.indexOf(" := by");if(cut>=0)dec=dec.slice(0,cut);const qt=quant(dec);present=qt!==null&&norm(qt)===norm(typ);}
   test("full source type "+i+"/"+j,present);test("full imported type command "+i+"/"+j,typeof pub.complete_imported_example==="string"&&pub.complete_imported_example.length>0&&dr.raw.includes(pub.complete_imported_example));
  }
  available.add(t.module);selected.add(t.source.git_blob);sb+=s.pin.bytes;db+=dr.pin.bytes;ptc+=pt.public_type_count;audc+=t.audits.length;
 }
 test("complete nine source type byte totals",selected.size===9&&sb===51733&&db===11131&&ptc===18&&audc===16);
 for(const[ni,oi]of [[1,2],[2,4],[4,7],[5,9]])test("exact uninvoked prior47 source and driver "+ni,eq(m.build_order[ni].source,pm.build_order[oi].source)&&eq(m.build_order[ni].public_type_audit.source,pm.build_order[oi].public_type_audit.source)&&adopt.uninvoked.some(x=>x.index===oi&&eq(x.source,m.build_order[ni].source)));
 for(const[ni,oi]of [[0,1],[3,5]])test("fresh repair identity from exact rejected prior47 "+ni,m.build_order[ni].source.git_blob!==pm.build_order[oi].source.git_blob&&eq(m.build_order[ni].public_type_audit.source,pm.build_order[oi].public_type_audit.source)&&adopt.rejected_sources.some(x=>x.index===oi&&eq(x.source,pm.build_order[oi].source)));
 
 const q=J("supplier_qualification"),par=J("parent_interfaces"),parentPeer=J("parent_interface_peer"),tb=J("target_bindings"),unentered=J("unentered_intake"),qr=J("supplier_checks");
 test("exact current metadata companion order",eq(m.current_source_metadata_adjuncts,["supplier_qualification","parent_interfaces","parent_interface_peer","target_bindings","unentered_intake"].map(pin)));
 test("exact qualification and target pins",eq(m.current_parent_qualification,pin("supplier_qualification"))&&eq(q.exact_current_target_selectors,pin("fixed_nine"))&&eq(q.repaired_parent_interfaces,pin("parent_interfaces"))&&eq(q.static_linkage.target_bindings,pin("target_bindings")));
 test("exact complete current target binding arrays",eq(tb.targets,q.targets)&&eq(tb.retained_original_manifest47,pin("prior_manifest"))&&eq(tb.exact_current_target_selectors,pin("fixed_nine")));
 test("exact current233 qualification authority",eq(q.authority.providers,pin("providers233"))&&eq(q.authority.current,pin("current1189"))&&eq(q.authority.adoption,pin("adoption47"))&&eq(par.authority,q.authority));
 test("zero preparation native and source calls",q.source_compiler_invocations===0&&q.imported_driver_invocations===0&&q.native_invocations===0&&q.ref_mutations===0&&q.findings.length===0);
 test("closed exact supplier report",eq(q.static.checks,pin("supplier_checks"))&&qr.comparisons===3391&&qr.checks.length===3391&&qr.findings.length===0&&qr.checks.every(x=>x.ok===true)&&qr.source_invocations===0&&qr.type_invocations===0&&qr.native_invocations===0);
 test("closed exact distinct parent metadata peer",eq(parentPeer.subject.parent_interfaces,pin("parent_interfaces"))&&eq(parentPeer.subject.qualification,pin("supplier_qualification"))&&eq(parentPeer.subject.target_bindings,pin("target_bindings"))&&eq(parentPeer.subject.fixed_targets,pin("fixed_nine"))&&parentPeer.comparisons===3729&&parentPeer.status==="CLOSED_CURRENT233_PARENT_INTERFACE_REVIEW_PENDING_NATIVE"&&parentPeer.findings.length===0);
 test("complete nine supplier scopes",q.subjects.length===9&&q.qualified_suppliers.length===55&&q.selected_pending_suppliers.length===9&&q.counts.qualified_references===294&&q.counts.reviewed_pending_references===12);
 const repairs=new Map(par.repair_interfaces.map(r=>[r.module,r])),priorParent=J("retained_parent47"),priorRepairs=new Map(priorParent.repair_interfaces.map(r=>[r.module,r]));
 test("retained complete prior47 parent identity",eq(par.retained_native47_parent_interfaces,pin("retained_parent47"))&&eq(pin("retained_parent47"),pm.current_source_metadata_adjuncts[1])&&eq(par.retained_native47_parent_peer,pm.current_source_metadata_adjuncts[2])&&eq(par.retained_native47_qualification,pm.current_parent_qualification));
 test("retained qualification and current overlay joins",eq(q.retained_native47_parent_interfaces,{packet:par.retained_native47_parent_interfaces,qualification:par.retained_native47_qualification,peer:par.retained_native47_parent_peer})&&eq(q.fourclock_effective_parent,par.retained_fourclock_effective_parent));
 test("exact two changed declaration names and truthful visibility",eq(par.repair_interfaces.map(r=>r.rows.filter(x=>!x.whole_declaration_literal).map(x=>[x.name,x.before.private,x.after.private])),[[["returned_scalar_core_legal_calendar_with_growth",false,false]],[["middle_ge",true,true]]]));
 let qualifiedRefs=0,pendingRefs=0;
 for(const[i,s]of q.subjects.entries()){
  const t=m.build_order[i],tr=tb.targets[i];
  test("current complete supplier tuple "+i,s.index===i&&eq([s.module,s.source,s.driver,s.API,s.peer,s.peer_status],[t.module,t.source,t.public_type_audit.source,t.api,t.peer,t.peer_status])&&eq(s.primary_API,t.api)&&s.primary_API_and_closure_unchanged===true);
  test("current complete target selector tuple "+i,eq([tr.module,tr.source,tr.driver,tr.API,tr.peer,tr.peer_status],[t.module,t.source,t.public_type_audit.source,t.api,t.peer,t.peer_status])&&eq(tr.ordered_audits,t.audits)&&tr.public_type_count===t.public_type_audit.public_type_count);
  test("current supplier full scopes "+i,s.own_status==="SOURCE_ONLY_UNCOMPILED"&&s.counts.own===1&&s.qualified.length===s.counts.qualified&&s.pending.length===s.counts.pending&&s.counts.total===s.qualified.length+s.pending.length+1&&eq(s.authority,q.authority));
  test("complete source audit projection "+i,eq(s.ordered_axiom_audits,t.audits)&&eq(s.source_audit_projection.qualified,t.audits)&&s.full_public_type_count===t.public_type_audit.public_type_count);
  for(const[j,a]of s.qualified.entries()){const qa=a.qualification,r=providers[qa.provider_index];test("literal actual233 supplier "+i+"/"+j,qa.provider_index>=0&&qa.provider_index<233&&qa.status==="QUALIFIED_ACTUAL233"&&eq(qa.authority,pin("providers233"))&&eq(qa.path,["providers",qa.provider_index])&&eq(a.record,r)&&a.module===r.module&&eq(a.source,r.source)&&eq(a.object,r.object));qualifiedRefs++;}
  for(const[j,a]of s.pending.entries()){
   const pt=m.build_order[a.selected_index];test("earlier selected pending owner "+i+"/"+j,a.selected_index>=0&&a.selected_index<i&&eq([a.module,a.source,a.driver,a.API,a.peer,a.peer_status],[pt.module,pt.source,pt.public_type_audit.source,pt.api,pt.peer,pt.peer_status])&&eq(a.primary_API,pt.api)&&a.status==="REVIEWED_PENDING_NATIVE_SAME_SELECTION");
   if(!eq(a.historical_source,a.source)){const rr=repairs.get(a.module);test("exact changed owner interface resolution "+i+"/"+j,!!rr&&eq(a.historical_source,rr.before)&&eq(a.source,rr.after)&&eq(a.current_source_resolution,{kind:"MEASURED_REPAIR_PUBLIC_INTERFACE_RETAINED",source_inverse:rr.source_inverse,current_full_peer:rr.current_full_peer}));}pendingRefs++;
  }
 }
 test("complete current qualified and pending references",qualifiedRefs===294&&pendingRefs===12);
 const ownerBytes=new Map(),ownerRows=new Map();
 for(const[j,o]of q.qualified_suppliers.entries()){
  const r=providers[o.provider_index],raw=o.full_source_utf8;
  test("whole qualified owner source "+j,eq(H.textPin(raw),o.source)&&eq(o.provider_row,r)&&o.module===r.module&&eq(o.source,r.source)&&eq(o.object,r.object)&&o.status==="QUALIFIED_ACTUAL233");
  const direct=[...raw.matchAll(/^import (.*)$/gm)].flatMap(x=>x[1].trim().split(/\s+/));
  test("literal qualified owner imports "+j,eq(o.imports,r.imports)&&eq(o.imports,direct)&&!ownerRows.has(o.module));
  ownerBytes.set(o.module,H.utf8(raw));ownerRows.set(o.module,{module:o.module,status:"QUALIFIED_ACTUAL233",provider_index:o.provider_index,source:o.source,object:o.object});
 }
 for(const[j,o]of q.selected_pending_suppliers.entries()){
  const t=m.build_order[o.selected_index];
  test("literal selected current owner "+j,o.status==="SELECTED_FRESH_NATIVE48_PENDING"&&eq([o.module,o.source,o.driver,o.API,o.peer,o.imports],[t.module,t.source,t.public_type_audit.source,t.api,t.peer,t.imports])&&!ownerRows.has(o.module));
  ownerBytes.set(o.module,H.utf8(d["source_"+o.selected_index].raw));ownerRows.set(o.module,Object.fromEntries(["module","status","selected_index","source","driver","API","peer"].map(k=>[k,o[k]])));
 }
 test("all current source owners unique",ownerBytes.size===64&&ownerRows.size===64);
 test("complete current parent metadata counts",par.contracts.length===126&&par.consumer_contract_bindings.length===7&&par.contract_paths.length===9&&par.repair_interfaces.length===2&&eq(par.counts,{contracts:126,rebound_contracts:7,headers_literal:126,whole_bodies_literal:124,reviewed_changed_bodies:2}));
 const repairPairs=[[0,1],[3,5]];let declarationCount=0;
 for(const[k,r]of par.repair_interfaces.entries()){
  const [ni,oi]=repairPairs[k],t=m.build_order[ni],si=J("repair_source_inverse_"+k);
  test("complete reviewed repair tuple "+k,eq(r.before,pm.build_order[oi].source)&&eq(r.after,t.source)&&eq(r.driver,t.public_type_audit.source)&&eq(r.driver,pm.build_order[oi].public_type_audit.source)&&eq(r.current_API,t.api)&&eq(r.current_full_peer,t.peer)&&eq(r.source_inverse,pin("repair_source_inverse_"+k))&&r.all_headers_literal===true&&r.non_theorem_definitions_literal===true);
  test("whole source inverse byte identities "+k,eq(si.before,r.before)&&eq(si.after,r.after)&&eq(H.textPin(si.full_before_utf8),r.before)&&eq(H.textPin(si.full_after_utf8),r.after)&&si.full_after_utf8===d["source_"+ni].raw);
  test("normalized complete inverse region schema "+k,si.regions.every(x=>Number.isInteger(x.old_start_utf16)&&typeof x.old_text==="string"&&typeof x.new_text==="string"));
  const oldAt=x=>x.old_start_utf16,newAt=x=>oldAt(x)+si.regions.filter(y=>oldAt(y)<oldAt(x)).reduce((n,y)=>n+y.new_text.length-y.old_text.length,0);
  let sf=si.full_before_utf8;for(const [j,rr]of [...si.regions].sort((a,b)=>oldAt(b)-oldAt(a)).entries()){const at=oldAt(rr);test("repair forward region "+k+"/"+j,sf.slice(at,at+rr.old_text.length)===rr.old_text);sf=sf.slice(0,at)+rr.new_text+sf.slice(at+rr.old_text.length);}test("complete source repair forward "+k,sf===si.full_after_utf8);
  let sr=si.full_after_utf8;for(const [j,rr]of [...si.regions].sort((a,b)=>newAt(b)-newAt(a)).entries()){const at=newAt(rr);test("repair reverse region "+k+"/"+j,sr.slice(at,at+rr.new_text.length)===rr.new_text);sr=sr.slice(0,at)+rr.old_text+sr.slice(at+rr.new_text.length);}test("complete source repair reverse "+k,sr===si.full_before_utf8);
  for(const[j,x]of r.rows.entries()){
   test("repair full declaration headers "+k+"/"+j,x.full_header_literal===true&&x.before.full_header===x.after.full_header&&x.whole_declaration_literal===(x.before.full_declaration===x.after.full_declaration));
   test("repair complete source extents "+k+"/"+j,si.full_before_utf8.slice(x.before.source_start_utf16,x.before.source_end_utf16)===x.before.full_declaration&&si.full_after_utf8.slice(x.after.source_start_utf16,x.after.source_end_utf16)===x.after.full_declaration);
   test("reviewed exact proof changes preserve visibility "+k+"/"+j,x.before.name===x.after.name&&x.name===x.after.name&&x.before.private===x.after.private&&(x.whole_declaration_literal===true||((k===0&&x.name==="returned_scalar_core_legal_calendar_with_growth"&&x.after.private===false||k===1&&x.name==="middle_ge"&&x.after.private===true)&&/\btheorem\s+/.test(x.after.full_header))));declarationCount++;
  }
 }
 test("all thirteen repaired full headers covered",declarationCount===13);
 const arrays=par.contract_paths.map((cp,i)=>{const t=m.build_order[i];test("exact full defining contract selector "+i,cp.selected_index===i&&cp.module===t.module&&eq(cp.API,t.api));return select(J("API_"+i),cp.path);});
 test("complete current contract coverage",arrays.reduce((n,a)=>n+a.length,0)===126&&new Set(par.contracts.map(c=>c.consumer_index+":"+c.contract_index)).size===126);
 let literalBodies=0,changedBodies=0,rebound=0;
 for(const[k,c]of par.contracts.entries()){
  const a=c.historical_contract,b=c.current_contract,ob=ownerBytes.get(b.module),ow=ownerRows.get(b.module),t=m.build_order[c.consumer_index];
  test("complete primary used contract selector "+k,eq(arrays[c.consumer_index][c.contract_index],a)&&c.consumer_module===t.module&&eq(c.retained_consumer_API,t.api));
  test("current used source owner "+k,eq(c.current_owner,ow)&&eq(b.source,ow.source)&&c.qualified_name===a.qualified_name&&c.qualified_name===b.qualified_name);
  test("literal full used header "+k,c.header_literal===true&&a.full_header===b.full_header&&eq(H.textPin(a.full_header),a.header_identity)&&eq(a.header_identity,b.header_identity));
  test("complete exact used declaration identity "+k,eq(H.textPin(a.full_declaration),a.declaration_identity)&&eq(H.textPin(b.full_declaration),b.declaration_identity)&&eq(H.utf8(b.full_declaration),ob.slice(b.source_start_byte,b.source_end_byte)));
  test("exact changed-body and owner flags "+k,c.body_literal===(a.full_declaration===b.full_declaration)&&c.source_rebound===!eq(a.source,b.source));
  if(c.body_literal)literalBodies++;else{changedBodies++;if(ow.status==="SELECTED_FRESH_NATIVE48_PENDING"){const rr=repairs.get(b.module);test("reviewed exact fresh changed used proof "+k,!!rr&&eq(a.source,rr.before)&&eq(b.source,rr.after)&&eq(ow.peer,rr.current_full_peer)&&rr.rows.some(x=>x.before.full_declaration===a.full_declaration&&x.after.full_declaration===b.full_declaration&&x.full_header_literal===true));}else{const rr=priorRepairs.get(b.module);test("reviewed exact admitted prior47 changed used proof "+k,!!rr&&ow.status==="QUALIFIED_ACTUAL233"&&eq(ow.source,providers[ow.provider_index].source)&&eq(ow.object,providers[ow.provider_index].object)&&eq(a.source,rr.before)&&eq(b.source,rr.after)&&rr.rows.some(x=>x.before.full_declaration===a.full_declaration&&x.after.full_declaration===b.full_declaration&&x.full_header_literal===true)&&priorParent.contracts.some(x=>x.consumer_module===c.consumer_module&&x.contract_index===c.contract_index&&eq(x.historical_contract,a)&&eq(x.current_contract,b)&&eq(x.current_owner.source,ow.source)&&eq(x.current_owner.peer,rr.current_full_peer)));}}
  if(c.source_rebound)rebound++;
 }
 test("exact complete used body partition",literalBodies===124&&changedBodies===2&&rebound===7);
 for(const[k,b]of par.consumer_contract_bindings.entries())test("whole additive consumer owner binding "+k,par.contracts.some(c=>c.consumer_module===b.consumer&&eq(c.retained_consumer_API,b.consumer_API)&&c.contract_index===b.contract_index&&c.qualified_name===b.qualified_name&&eq(c.historical_contract,b.historical_contract)&&eq(c.current_contract,b.selected_contract)&&eq(c.current_owner,b.current_owner)&&c.source_rebound===true&&b.full_source_header_literal===true&&b.whole_declaration_literal===c.body_literal&&b.primary_consumer_API_unchanged===true));
 test("exact retained uninvoked companion",eq(q.retained_native47_uninvoked.input,pin("unentered_intake"))&&eq(q.retained_native47_uninvoked.subjects,unentered.subjects)&&unentered.subjects.length===4);
 for(const[k,a]of unentered.subjects.entries()){
  const nt=m.build_order[a.selected_index],ot=pm.build_order[a.prior_native47_index],o=J("uninvoked_original_"+k);
  test("whole original uninvoked source evidence "+k,eq(a.source,nt.source)&&eq(a.source,ot.source)&&eq(a.driver,nt.public_type_audit.source)&&eq(a.driver,ot.public_type_audit.source)&&adopt.uninvoked.some(r=>eq(r,a.complete_disposition))&&a.source_and_type_entries===0&&eq(a.observer_result,m.baseline.native47_observation)&&eq(a.original_uninvoked.pin,pin("uninvoked_original_"+k))&&o.index===a.prior_native47_index&&o.module===a.module&&eq(o.source,a.source)&&o.status==="EXPLICIT_UNINVOKED"&&o.compiler_invocations===0);
 }
 test("all44 previous effective positions unique",par.previous_effective_contract_bindings.length===44&&new Set(par.previous_effective_contract_bindings.map(x=>x.consumer_index+":"+x.contract_index)).size===44);
 for(const[k,x]of par.previous_effective_contract_bindings.entries()){
  test("complete previous effective source and owner "+k,priorParent.contracts.some(c=>c.consumer_module===x.consumer_module&&c.contract_index===x.contract_index&&eq(c.current_contract,x.prior_effective_contract)&&eq(c.current_owner,x.prior_owner))&&par.contracts.some(c=>c.consumer_index===x.consumer_index&&c.consumer_module===x.consumer_module&&c.contract_index===x.contract_index&&c.qualified_name===x.qualified_name&&eq(c.current_contract,x.current_contract)&&eq(c.current_owner,x.current_owner)));
  test("truthful previous effective header body and source flags "+k,x.full_header_literal===true&&x.prior_effective_contract.full_header===x.current_contract.full_header&&x.whole_declaration_literal===(x.prior_effective_contract.full_declaration===x.current_contract.full_declaration)&&x.source_rebound===!eq(x.prior_effective_contract.source,x.current_contract.source));
  if(!x.whole_declaration_literal){const r=repairs.get(x.current_contract.module);test("only reviewed current previous-effective body change "+k,!!r&&eq(x.prior_effective_contract.source,r.before)&&eq(x.current_contract.source,r.after)&&r.rows.some(a=>a.before.full_declaration===x.prior_effective_contract.full_declaration&&a.after.full_declaration===x.current_contract.full_declaration&&a.full_header_literal));}
 }
 const fo=J("four_overlay"),fp=J("four_overlay_peer"),fj=J("four_peer_join"),fc=J("four_effective_contracts"),fl=J("four_effective_closure"),fb=J("four_binding");
 test("exact current FourClock packet and peer pins",eq(q.fourclock_effective_parent.packet,pin("four_overlay"))&&eq(q.fourclock_effective_parent.peer,pin("four_overlay_peer"))&&eq(q.fourclock_effective_parent.current_parent_peer_join,pin("four_peer_join"))&&eq(fp.primary,pin("four_overlay"))&&eq(fp.subject,fo.subject)&&eq(fp.effective,fo.effective)&&fp.findings.length===0);
 test("current parent fullpeer and historical Four peer",eq(fj.primary,pin("four_overlay"))&&fj.retained_overlay_peer===pin("four_overlay_peer").git_blob&&eq(fj.retained_Four_peer,m.build_order[8].peer)&&eq([fj.current_parent.source,fj.current_parent.driver,fj.current_parent.API,fj.current_parent.peer],[m.build_order[3].source,m.build_order[3].public_type_audit.source,m.build_order[3].api,m.build_order[3].peer]));
 test("exact Four effective document pins",eq(fo.effective,{contracts:pin("four_effective_contracts"),closure:pin("four_effective_closure"),binding:pin("four_binding")})&&eq(fj.effective_contracts,fo.effective.contracts)&&eq(fj.effective_closure,fo.effective.closure)&&eq(fj.binding,fo.effective.binding));
 test("literal Four subject and primary API",eq(fc.subject,{module:m.build_order[8].module,source:m.build_order[8].source})&&eq(fl.subject,{module:m.build_order[8].module,source:m.build_order[8].source,driver:m.build_order[8].public_type_audit.source})&&eq([fb.frozen_subject.source,fb.frozen_subject.driver,fb.frozen_subject.API,fb.frozen_subject.full_peer],[m.build_order[8].source,m.build_order[8].public_type_audit.source,m.build_order[8].api,m.build_order[8].peer]));
 test("no Four source/type/API or proof mutations",fb.source_changed===false&&fb.driver_changed===false&&fb.API_changed===false&&fb.theorem_reproofs===0&&fb.graph_evaluations===0&&fb.native_invocations===0&&fc.contracts.length===11&&fl.nodes.length===33&&fb.changed_contracts.length===1);
 const fkeys=["module","namespace","name","qualified_name","kind","private","visibility","source","source_start_utf16","source_end_utf16","source_start_byte","source_end_byte","full_header","full_declaration","header_identity","declaration_identity"],pick=(x,ks)=>Object.fromEntries(ks.map(k=>[k,x[k]]));
 for(const[k,x]of fc.contracts.entries())test("complete Four effective used contract "+k,par.contracts.some(c=>c.consumer_index===8&&c.contract_index===x.contract_index&&eq(pick(c.current_contract,fkeys),pick(x,fkeys))));
 for(const[k,x]of fl.nodes.entries())test("whole Four effective closure source "+k,ownerRows.has(x.module)&&eq(x.source,ownerRows.get(x.module).source)&&eq(H.textPin(x.full_source_utf8),x.source)&&eq(H.utf8(x.full_source_utf8),ownerBytes.get(x.module))&&eq(imports(x.full_source_utf8),x.imports));
 for(const[k,x]of fb.changed_contracts.entries())test("sole Four parent definition retains original whole body "+k,x.index===10&&eq(x.before,arrays[8][10])&&eq(x.after,fc.contracts[10])&&x.full_header_literal===true&&x.whole_body_literal===true&&x.before.full_header===x.after.full_header&&x.before.full_declaration===x.after.full_declaration);
 const selectionFn=Function(d.selection_builder.raw+";return buildNative48SelectionBlock;")();
 const emitted=selectionFn({fixed_targets:d.fixed_nine,supplier_qualification:d.supplier_qualification,parent_interfaces:d.parent_interfaces,parent_interface_peer:d.parent_interface_peer,unentered_intake:d.unentered_intake,target_bindings:d.target_bindings,four_overlay:d.four_overlay,four_overlay_peer:d.four_overlay_peer,four_peer_join:d.four_peer_join},H);
 test("exact current selection block emission",emitted===d.selection_block.raw);
 test("current bytes helper argument exact",emitted.includes('imports_of(ob48)')&&!emitted.includes('imports_of(ob48.decode'));
 test("current parent peer selector exact",emitted.includes('parent_peer48["subject"]["parent_interfaces"]'));

 const rb=J("physical_authority_readback"),physicalInput=J("physical_input_map");
 test("physical actual233 authority closed",rb.commit==="2dc718280430c63d3464264b0ea7a1b52fca5880"&&rb.status==="ALL_PATHS_MATCH"&&rb.paths===119&&rb.mismatches===0&&rb.checks.every(c=>c.matched));
 test("exact physical authority manifest",m.baseline.native47_adoption_checkpoint===rb.commit&&eq(m.baseline.native47_adoption_checkpoint_readback,pin("physical_authority_readback")));
 test("physical builder whole checkpoint input",eq(physicalInput.builder_input.readback,pin("physical_authority_readback"))&&eq(physicalInput.builder_input.checkpoint,m.source_packet_checkpoint));
 for(const x of physicalInput.builder_input.required_paths)test("complete actual adoption physical role "+x.role,rb.checks.some(r=>r.path===x.path&&r.sha===x.pin.git_blob&&r.matched));
 const ri=J("routing_inverse");for(const r of ri.rows){const k=r.name,pk="prior_"+k;test("routing inverse full before "+k,r.full_before_utf8===d[pk].raw&&eq(r.before,pin(pk)));test("routing inverse full after "+k,r.full_after_utf8===d[k].raw&&eq(r.after,pin(k)));}
 const wf=route(d.prior_workflow.raw).replace("Copy229 exact existing objects","Copy233 exact existing objects").replace(JSON.stringify(pin("prior_controller")),JSON.stringify(pin("controller")));
 test("exact native workflow derivative",wf===d.workflow.raw);
 test("bootstrap full parse and compile",wf.includes('ast.parse(source_text, filename="CONTROLLER.py", mode="exec")')&&wf.includes('compile(parsed, "CONTROLLER.py", "exec", dont_inherit=True)'));
 test("literal three-MiB bootstrap",ri.native_bootstrap.prior_encoded_bound===3145728&&ri.native_bootstrap.current_encoded_bound===3145728&&wf.includes("data=response.read(3145729)")&&wf.includes("assert len(data)<=3145728")&&4*Math.ceil(pin("controller").bytes/3)+2*Math.ceil(pin("controller").bytes/57)+4096<=3145728);
 test("publisher literal namespace successor",route(d.prior_publisher.raw)===d.publisher.raw&&d.publisher.raw.startsWith("async function activateFinite196Native48()"));
 const peerToken="CLOSED_COMPACT_FINITE196_NATIVE48_CONTROL",releaseToken="ROOT_RELEASED_FIXED_FRESH_SOURCE_NATIVE_BATCH";
 test("literal matching controller and publisher peer consumer",fn(cur,"activation_guard").includes('peer["status"] == "'+peerToken+'"')&&d.publisher.raw.includes('peer.status!=="'+peerToken+'"')&&d.publisher.raw.indexOf('peer.status!=="'+peerToken+'"')<d.publisher.raw.indexOf("const ap=await IO.put("));
 test("exact peer subject and findings checks retained",d.publisher.raw.includes('peer.subject')&&d.publisher.raw.includes("peer.findings.length!==0")&&ri.activation_consumer.peer_status===peerToken&&ri.activation_consumer.peer_layout==="subject"&&eq(ri.activation_consumer.peer_subject_fields,["controller","manifest","workflow"]));
 test("literal matching flat Root release consumer",fn(cur,"activation_guard").includes('release["status"] == "'+releaseToken+'"')&&d.publisher.raw.includes('release.status!=="'+releaseToken+'"')&&ri.activation_consumer.release_layout==="flat"&&eq(ri.activation_consumer.release_fields,["controller","manifest","workflow","peer"]));
 test("unchanged approved data harness",pin("data_harness").git_blob==="424020fe9660fabdc394caa1816be8aa7ae6da83");
 test("Root sole fresh data-gate preparation and entry",ri.data_gate.preparation_owner==="Root"&&ri.data_gate.actual_entry_owner==="Root"&&ri.data_gate.required_before_native_activation===true&&ri.data_gate.fresh_input===null&&ri.data_gate.fresh_workflow===null&&ri.data_gate.fresh_result===null&&eq(ri.data_gate.unchanged_retained_harness,pin("data_harness")));
 const closure=J("selected_call_closure");test("complete selected function closure",closure.function_count===10&&closure.unapproved.length===0&&closure.selected_formatted_strings===0&&eq(closure.controller,pin("controller"))&&eq(closure.checker,pin("data_harness"))&&closure.actual_invocations===0);
 test("index restricted to retained four AST shapes",d.data_harness.raw.includes('ALLOWED_METHODS = {')&&!d.data_harness.raw.slice(d.data_harness.raw.indexOf("ALLOWED_METHODS = {"),d.data_harness.raw.indexOf("\n}",d.data_harness.raw.indexOf("ALLOWED_METHODS = {"))+2).includes('"index"')&&d.data_harness.raw.includes("exact_prior_validation_index_call"));
 const ac=J("authority_checks");test("bounded authority static findings empty",Array.isArray(ac.findings)&&ac.findings.length===0&&Array.isArray(ac.checks)&&ac.checks.length===ac.comparisons&&ac.checks.every(c=>c.ok===true));
 return {schema:"P196_NATIVE48_CONTROL_STATIC_CHECKS_V1",status:findings.length?"INVALID_PREPARATION":"CLOSED_STATIC_PREPARATION_PENDING_ROOT_PYTHON_GATE",subject:{controller:pin("controller"),manifest:pin("manifest"),workflow:pin("workflow"),publisher:pin("publisher")},comparisons:checks.length,checks,findings,execution:{native_invocations:0,controller_invocations:0,source_compiler_invocations:0,type_compiler_invocations:0,observer_invocations:0,adopter_invocations:0,Python_predicate_evaluations:0,original_endpoint_requests:0,ref_mutations:0},scope:"Pure static whole-byte, complete type and exact metadata review. Root independently prepares and performs the full current CPython predicate gate before native activation."};
}
