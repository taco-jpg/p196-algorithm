function reviewObserver33Core(T,H) {
 const J=k=>JSON.parse(T[k]),P=J("plan"),O=J("parent_plan"),M=J("manifest"),D=J("descriptor"),I=J("inverse"),C=J("component_interface");
 const checks=[];const ck=(label,pass)=>checks.push({label,pass:!!pass});const eq=(l,a,b)=>ck(l,H.equal(a,b));
 const canonical=x=>x===null||typeof x!=="object"?JSON.stringify(x):Array.isArray(x)?"["+x.map(canonical).join(",")+"]":"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+canonical(x[k])).join(",")+"}";
 eq("Whole original32 observer before identity",H.textPin(T.parent_source),I.before);
 eq("Whole current33 observer after identity",H.textPin(T.source),I.after);
 eq("Literal before text",T.parent_source,I.before_utf8);eq("Literal after text",T.source,I.after_utf8);
 ck("Exactly thirty declared regions",I.regions.length===30);
 let s=T.parent_source;
 for(let i=0;i<I.regions.length;i++){const e=I.regions[i];eq("Forward region "+i,s.slice(e.start_utf16,e.start_utf16+e.before.length),e.before);s=s.slice(0,e.start_utf16)+e.after+s.slice(e.start_utf16+e.before.length);}
 eq("Forward whole reconstruction",s,T.source);
 for(let i=I.regions.length-1;i>=0;i--){const e=I.regions[i];eq("Reverse region "+i,s.slice(e.start_utf16,e.start_utf16+e.after.length),e.after);s=s.slice(0,e.start_utf16)+e.before+s.slice(e.start_utf16+e.after.length);}
 eq("Reverse whole reconstruction",s,T.parent_source);
 eq("Exact added reader block",I.regions[29].after,T.added32+"\n"+I.regions[29].before);
 ck("Added reader appears once",T.source.split(T.added32).length===2);
 ck("Export only declared current function",T.source.includes("async function observeOriginalGuard33(")&&!T.source.includes("async function observeOriginalGuard32("));
 ck("Exact immutable plan literal",T.source.includes(" const pp="+JSON.stringify(H.textPin(T.plan))+";"));
 for(const k of ["controller","authority","workflow"])eq("Current frozen "+k,P.frozen[k],H.textPin(T[k]));
 eq("Current manifest",P.manifest,H.textPin(T.manifest));eq("Current selection",P.selection,H.textPin(T.selection));eq("Current interface",P.interface,H.textPin(T.interface));
 eq("Exact count dictionary",P.counts,M.counts);
 ck("Current 54/14/63/49",P.counts.restored_qualified_objects===54&&P.targets.length===14&&P.targets.reduce((n,x)=>n+x.driver.public_type_count,0)===63&&P.targets.reduce((n,x)=>n+x.ordered_audits.length,0)===49);
 eq("Current953 context",P.current_consumption_context,M.current_consumption_context);
 eq("Exact original32 snapshot",P.guard32_consumption_snapshot,M.guard32_consumption_snapshot);
 eq("Current fourteen-target order",P.targets.map(x=>x.module),M.build_order.map(x=>x.module));
 for(let i=0;i<P.targets.length;i++){const a=P.targets[i],b=M.build_order[i],h=H.textPin(canonical(b));
  for(const k of ["index","module","source","role","imports","evidence_kind"])eq("Target"+i+" "+k,a[k],b[k]);
  eq("Target"+i+" source audits",a.ordered_audits,b.audits);
  eq("Target"+i+" literal audits",a.literal_ordered_audits,b.literal_ordered_audits);
  eq("Target"+i+" whole imported driver",a.driver,b.public_type_audit);
  eq("Target"+i+" complete target digest",a.whole_target_digest,{sha256:h.sha256,bytes:h.bytes});
  eq("Target"+i+" complete source API",a.source_api,b.author_api);
  eq("Target"+i+" distinct source peer",a.closed_source_peer,b.independent_peer);
 }
 const allowed=new Set(["schema","task","checkpoint_root","workflow_path","activation_path","frozen","manifest","selection","interface","parent_observer","parent_plan","counts","targets","omission_inventory_schema","omission_contract","prior_scope","global_qualification_policy","qualification","restoration_output","current_control_review","current_consumption_context","current_inputs_verified","guard32_consumption_snapshot","adopted_guard32"]);
 for(const k of Object.keys(O))if(!allowed.has(k))eq("Literal inherited plan "+k,P[k],O[k]);
 ck("Original38 base remains exactly38",P.providers.length===38);
 ck("Omission scope never grows",P.omission_contract.allowed_payloads===38&&P.omission_contract.payload_bytes===O.omission_contract.payload_bytes&&P.omission_contract.additional_saved_object_omission_allowed===false);
 ck("Sixteen later objects fully emitted",P.omission_contract.additional_saved_object_count===16&&P.omission_contract.additional_saved_object_bytes===7788136);
 const A=P.adopted_guard32;
 eq("Exact saved54 descriptor",A.descriptor,H.textPin(T.descriptor));eq("Exact saved54 helper",A.helper,H.textPin(T.helper));
 eq("Four provider records",A.providers,D.providers);eq("Original four targets",A.original_targets,D.original_targets);eq("Original32 whole partition",A.original_partition,D.original_partition);eq("Original32 manifest",A.original_manifest,D.original_manifest);
 eq("Whole current copy result contract",A.expected_result,C.result.expected);eq("Result path",A.result_path,C.result.path);eq("Restore records",A.expected_records,C.result.expected.copies);
 eq("Retained object paths",A.retained,M.adopted_guard32_retention);
 for(const [name,a]of Object.entries(A.authorities)){eq("Authority "+name,a.pin,D.authorities[name]);ck("Authority retained path "+name,a.path==="adopted_guard32_evidence/"+name.toUpperCase()+".json");}
 for(let j=0;j<4;j++){const p=A.providers[j],oi=[0,1,2,15][j];
  ck("Original versus copy index "+j,p.original_index===oi&&p.index===50+j);
  eq("Source carrier "+j,A.source_paths[j],"adopted_guard32_evidence/source_"+oi+"/SOURCE.lean.txt");
  eq("Driver carrier "+j,A.driver_paths[j],"adopted_guard32_evidence/source_"+oi+"/AUDIT.lean.txt");
  eq("Copy receipt path "+j,A.restore_receipt_paths[j],"restored_"+(50+j)+"/RESTORE_RECEIPT.json");
  eq("Original type count "+j,p.public_type_count,[15,6,7,1][j]);
  ck("Original audit count "+j,p.ordered_audits.length===[11,5,4,1][j]);
  for(const [name,entry]of Object.entries(A.evidence[j])){eq("Evidence pin "+j+" "+name,entry.pin,p.evidence[name]);eq("Evidence carrier "+j+" "+name,entry.path,"adopted_guard32_evidence/source_"+oi+"/"+name+".original");}
  ck("No new credit "+j,p.qualification.new_public_type_credit===0&&p.archive_acquisitions===0);
 }
 const pyStart=T.validate.indexOf('save(OUT/"INPUTS_VERIFIED.json",{');
 const pyEnd=T.validate.indexOf('})\n    return m',pyStart);
 const py=T.validate.slice(pyStart+'save(OUT/"INPUTS_VERIFIED.json",{'.length,pyEnd);
 const jsStart=T.source.indexOf('eq("Actual current input verification",iv,{');
 const jsEnd=T.source.indexOf('});\n if(findings.length!==inputBefore)',jsStart);
 const js=T.source.slice(jsStart+'eq("Actual current input verification",iv,{'.length,jsEnd);
 ck("Bounded complete emitted object spans",pyStart>=0&&pyEnd>pyStart&&jsStart>=0&&jsEnd>jsStart);
 const pyValue=v=>/^m\["[^"]+"\]$/.test(v)?M[v.slice(3,-2)]:JSON.parse(v);
 const jsValue=v=>v==="P.current_inputs_verified.status"?P.current_inputs_verified.status:v.startsWith("m.")?M[v.slice(2)]:v.startsWith("P.")?P[v.slice(2)]:JSON.parse(v);
 const pyo={},jso={};
 for(const m of py.matchAll(/"([a-zA-Z0-9_]+)"\s*:\s*([^,\n}]+)/g))pyo[m[1]]=pyValue(m[2].trim());
 for(const m of js.matchAll(/\b([a-zA-Z0-9_]+)\s*:\s*([^,\n}]+)/g))jso[m[1]]=jsValue(m[2].trim());
 eq("Every actual emitted INPUTS_VERIFIED field",pyo,jso);
 ck("Whole input verification object size",Object.keys(pyo).length>=40);
 const snippets=[
 'qualified0,b?.results?.find(x=>x.index===p.original_index)',
 'type0,b?.imported_type_audit_results?.[j]',
 'adoption?.source_and_type_admissions?.[j]',
 'p.original_index===[0,1,2,15][j]',
 'const object=await bytes(p.retained_path,p.object)',
 'if(sharedOK&&object!==null&&source!==null&&driver!==null&&findings.length===prior)ready.add(p.module)',
 '!priorWitnesses.has(p.retained_path)&&!expectedPrior.some(x=>x.path===p.retained_path)',
 'restored.length===54&&ready.size===54',
 'record.adopted_guard32_restore_result,addedResult32',
 'record.guard32_consumption_snapshot,P.guard32_consumption_snapshot',
 'record.adopted_guard32_descriptor,P.adopted_guard32.descriptor'
 ];
 for(const x of snippets)ck("Required current reader gate "+x,T.source.includes(x));
 ck("Complete added reader has no execution primitives",!/\b(?:fetch|eval|spawn|exec|require)\s*\(/.test(T.added32));
 return{schema:"P196_GUARD33_OBSERVER_DISTINCT_CORE_CHECKS_V1",status:"STATIC_FULL_DELTA_READ_ONLY",comparisons:checks.length,findings:checks.filter(x=>!x.pass),checks,execution:{observer:0,source_or_provider:0,original_endpoints:0,native:0,ref:0}};
}