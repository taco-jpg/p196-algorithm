function checkNative12AdoptionStatic(x,H){
 const checks=[],eq=(label,a,b)=>checks.push({label,pass:H.equal(a,b)}),ok=(label,b)=>checks.push({label,pass:!!b});
 for(const k of ["source","parent","inverse","interface","plan","observer","schema","providers","ledger","prior_adoption","native11_history"])eq("whole "+k,H.textPin(x[k].raw),x[k].pin);
 const src=x.source.raw,old=x.parent.raw,d=JSON.parse(x.inverse.raw),f=JSON.parse(x.interface.raw),p=JSON.parse(x.plan.raw),pr=JSON.parse(x.providers.raw),l=JSON.parse(x.ledger.raw),a=JSON.parse(x.prior_adoption.raw),hist=JSON.parse(x.native11_history.raw);
 eq("full donor",d.before,{pin:x.parent.pin,whole_utf8:old});eq("full new helper",d.after,{pin:x.source.pin,whole_utf8:src});
 let rebuilt=old;for(const r of d.regions){eq("forward region "+r.index,rebuilt.slice(r.start_utf16,r.start_utf16+r.before.length),r.before);rebuilt=rebuilt.slice(0,r.start_utf16)+r.after+rebuilt.slice(r.start_utf16+r.before.length);}eq("complete forward",rebuilt,src);
 for(const r of [...d.regions].reverse()){eq("inverse region "+r.index,rebuilt.slice(r.start_utf16,r.start_utf16+r.after.length),r.after);rebuilt=rebuilt.slice(0,r.start_utf16)+r.before+rebuilt.slice(r.start_utf16+r.after.length);}eq("complete reverse",rebuilt,old);
 const marker="const NATIVE12_ADOPTION_BINDINGS=",st=src.indexOf(marker),en=src.indexOf(";\n",st),B=JSON.parse(src.slice(st+marker.length,en));
 eq("hash/UTF8 helpers literal",src.slice(0,st),old.slice(0,old.indexOf("const NATIVE10_ADOPTION_BINDINGS=")));
 eq("interface source/inverse",[f.subject.helper,f.subject.whole_inverse],[x.source.pin,x.inverse.pin]);eq("interface bindings",f.fixed_bindings,B);
 for(const [k,v]of Object.entries({plan:"plan",observer:"observer",observer_schema:"schema",prior_providers:"providers",prior_consumption:"ledger",prior_adoption:"prior_adoption"}))eq("fixed "+k,B[k],x[v].pin);
 eq("counts",B.expected_counts,p.counts);eq("fixed selected count",p.targets.length,3);eq("three complete type/audit counts",[p.targets.reduce((n,t)=>n+t.public_type_audit.public_type_count,0),p.targets.reduce((n,t)=>n+t.audits.length,0)],[13,13]);
 eq("exact original origin",B.origin,{run_id:p.expected_run.id,job_id:p.expected_run.job_id,head:p.expected_run.head,stage:p.expected_run.stage,attempt:1,run_number:1});
 eq("all parent schemas",[pr.schema,l.schema,a.schema],[B.parent_schemas.providers,B.parent_schemas.current,B.parent_schemas.adoption]);
 eq("current127 counts",[pr.providers.length,pr.counts.providers,pr.counts.total_object_bytes,pr.providers.reduce((n,r)=>n+r.object.bytes,0)],[127,127,70841304,70841304]);
 eq("current1033 unique counts",[l.count,l.excluded_source_ids.length,new Set(l.excluded_source_ids).size],[1033,1033,1033]);
 eq("actual baseline pointers",[pr.adoption,pr.current1033,p.baseline.actual127,p.baseline.current1033,p.baseline.native10_adoption],[x.prior_adoption.pin,x.ledger.pin,x.providers.pin,x.ledger.pin,x.prior_adoption.pin]);
 ok("three actual fresh identities",p.targets.every(t=>!l.excluded_source_ids.includes(t.source.git_blob)&&!pr.providers.some(r=>r.module===t.module)));
 ok("held BaseSafety excluded",!pr.providers.some(r=>r.module==="P196.OriginalMotifBaseSafety")&&!p.targets.some(t=>t.module==="P196.OriginalMotifBaseSafety"));
 eq("historical no-entry pin",B.historical_native11_pre_entry.closure,x.native11_history.pin);eq("historical no-entry fields",B.historical_native11_pre_entry,p.historical_native11_pre_entry);
 eq("closed history has zero entries",[hist.counts.source_entries,hist.counts.type_compiler_invocations,hist.counts.admissions,hist.counts.consumed_sources],[0,0,0,0]);eq("history preserves actual127 authority",hist.retained_authority,{adoption:x.prior_adoption.pin,actual127:x.providers.pin,current1033:x.ledger.pin});
 if(x.observer_peer){eq("Root peer bytes",H.textPin(x.observer_peer.raw),x.observer_peer.pin);eq("Root peer bound",B.observer_peer,x.observer_peer.pin);}else eq("Root peer explicitly pending",B.observer_peer,null);
 ok("readiness before any input reads",src.indexOf('require(pinOK(B.observer_peer),"final Root observer peer is bound")')<src.indexOf("const plan=read(D.plan"));
 const body=v=>v.slice(v.indexOf(";\n",v.indexOf("_ADOPTION_BINDINGS="))+2);
 let current=body(src).replace('\n  exact(plan.historical_native11_pre_entry,B.historical_native11_pre_entry,"closed Native11 history only; no admission or consumption");',"").replace('    historical_native11_pre_entry:copy(B.historical_native11_pre_entry),\n',"").replace("targets.length===3","targets.length===4");
 const back={Native12:"Native10",NATIVE12:"NATIVE10",native12:"native10",Native10:"Native9",NATIVE10:"NATIVE9",native10:"native9","127":"124","1033":"1029","70841304":"69517216"};
 current=current.replace(/Native12|NATIVE12|native12|Native10|NATIVE10|native10|70841304|1033|127/g,v=>back[v]);eq("complete inherited admission logic literal",current,body(old));
 for(const t of ['exact(providers.slice(0,127),prior.providers,"first127 complete rows remain literal")','exact(candidates.map(c=>c.index),passStates.map(s=>s.index),"only exact full-PASS states admitted")','const ids=[...new Set([...ledger.excluded_source_ids,...consumed.map(r=>r.source.git_blob)])].sort()','unresolved_sources:unresolved,no_source_entry:notEntered','source_peer:copy(t.peer),source_API:copy(t.api),imports:copy(t.imports)'])ok("retained exact gate "+t.slice(0,65),src.includes(t));
 if(!x.actual_observation){eq("future actual binding pending",f.actual_evidence_binding,null);for(const k of ["observation","observer_input","member_readback"])eq("future actual "+k,f.input.documents[k].pin,null);}

 if(x.actual_observation){
  for(const k of ["actual_observation","actual_input","actual_readback","actual_custody"])eq("actual whole "+k,H.textPin(x[k].raw),x[k].pin);
  const ob=JSON.parse(x.actual_observation.raw),oi=JSON.parse(x.actual_input.raw),rb=JSON.parse(x.actual_readback.raw),cu=JSON.parse(x.actual_custody.raw),peer=JSON.parse(x.observer_peer.raw);
  eq("closed current Root observer peer",[peer.status,peer.findings,peer.subject.source,peer.subject.plan,peer.subject.schema],["CLOSED_CURRENT_BYTE_OBSERVER",[],x.observer.pin,x.plan.pin,x.schema.pin]);
  eq("actual closed observation status",[ob.status,ob.findings,ob.plan],["VERIFIED_COMPLETE_PARTITION_WITH_ADMISSION_CANDIDATES",[],x.plan.pin]);eq("actual checks count",ob.comparisons,ob.checks.length);ok("all actual checks passed",ob.checks.length>0&&ob.checks.every(r=>r.pass===true));
  eq("actual origin",[ob.run_id,ob.job_id,ob.head],[B.origin.run_id,B.origin.job_id,B.origin.head]);eq("actual input schema",oi.schema,p.input_contract.schema);
  for(const k of ["run","jobs","result","inventory","activation","custody"]){eq("actual original full "+k,H.textPin(oi.documents[k].raw),oi.documents[k].pin);eq("observed original "+k,ob.documents[k],oi.documents[k].pin);}
  eq("actual custody exact pin",oi.documents.custody.pin,x.actual_custody.pin);
  const inventory=JSON.parse(oi.documents.inventory.raw);
  eq("Root full readback origin",[rb.schema,rb.status,rb.inventory],["P196_NATIVE12_COMPLETE_CURRENT_MEMBER_READBACK_V1","ALL_CURRENT_MEMBERS_BYTE_EXACT",oi.documents.inventory.pin]);
  eq("Root full readback totals",[rb.file_count,rb.unique_blob_count,rb.total_bytes],[inventory.file_count,inventory.unique_blob_count,inventory.total_bytes]);
  eq("all current paths",rb.files.map(r=>r.path).sort(),inventory.files.map(r=>r.path).sort());const im=new Map(inventory.files.map(r=>[r.path,r.pin]));ok("all current full-byte matches",rb.files.every(r=>H.equal(r.pin,r.actual)&&H.equal(r.pin,im.get(r.path))));
  eq("Root custody current readback",cu.member_readback,x.actual_readback.pin);
  eq("all exact selected source identities",ob.source_dispositions.map(r=>({index:r.index,module:r.module,source:r.source})),p.targets.map(t=>({index:t.index,module:t.module,source:t.source})));
  eq("only actual full-PASS candidates",ob.admitted_candidates.map(c=>c.index),ob.source_dispositions.filter(r=>r.status==="SOURCE_AND_TYPE_PASS_CANDIDATE").map(r=>r.index));
  eq("real type/audit totals",[ob.admitted_full_types,ob.admitted_ordered_audits],[ob.admitted_candidates.reduce((n,c)=>n+c.public_type_count,0),ob.admitted_candidates.reduce((n,c)=>n+c.ordered_audits.length,0)]);
  for(const [k,v]of Object.entries({observation:"actual_observation",observer_input:"actual_input",member_readback:"actual_readback"}))eq("interface exact actual "+k,f.input.documents[k].pin,x[v].pin);
  eq("complete actual evidence bindings",f.actual_evidence_binding,{observation:x.actual_observation.pin,observer_input:x.actual_input.pin,member_readback:x.actual_readback.pin,custody:x.actual_custody.pin,observation_status:ob.status,helper_invocations:0,actual_observer_invocations_by_author:0});
 }
 eq("author invocations zero",[d.actual_helper_invocations,d.actual_observer_invocations,f.validation_scope.helper_invocations,f.validation_scope.actual_observer_invocations],[0,0,0,0]);
 ok("no external action calls",!/(?:\bfetch|\breadMember|\bXMLHttpRequest|\bprocess|\btools|\bchild_process)\s*(?:\(|\.)/.test(src));Function(src);ok("syntax only",true);
 return {schema:"P196_FINITE196_NATIVE12_ADOPTION_HELPER_STATIC_CHECKS_V1",status:checks.every(c=>c.pass)?"STATIC_DERIVATIVE_CLOSED_HELPER_UNINVOKED":"FINDINGS",comparisons:checks.length,findings:checks.filter(c=>!c.pass),checks,helper_invocations:0,actual_observer_invocations:0,native_or_endpoint_calls:0};
}