function reviewNative10AdoptionDerivative(d,H){
 const checks=[],ok=(name,pass)=>checks.push({name,pass:!!pass}),eq=(name,a,b)=>ok(name,H.equal(a,b));
 for(const k of ["source","parent","inverse","interface","plan","observer","schema","prior","ledger","priorAdoption"])eq(k+" complete immutable bytes",H.textPin(d[k].raw),d[k].pin);
 const source=d.source.raw,old=d.parent.raw,inv=JSON.parse(d.inverse.raw),iface=JSON.parse(d.interface.raw),plan=JSON.parse(d.plan.raw),prior=JSON.parse(d.prior.raw),ledger=JSON.parse(d.ledger.raw),adoption=JSON.parse(d.priorAdoption.raw);
 const marker="const NATIVE10_ADOPTION_BINDINGS=",start=source.indexOf(marker),end=source.indexOf(";\n",start),B=JSON.parse(source.slice(start+marker.length,end));
 eq("complete predecessor source",inv.before.whole_utf8,old);eq("complete current source",inv.after.whole_utf8,source);
 eq("predecessor pin",inv.before.pin,d.parent.pin);eq("current pin",inv.after.pin,d.source.pin);
 let rebuilt=old;
 for(const r of inv.regions){eq("ordered exact region "+r.index,rebuilt.slice(r.start_utf16,r.start_utf16+r.before.length),r.before);rebuilt=rebuilt.slice(0,r.start_utf16)+r.after+rebuilt.slice(r.start_utf16+r.before.length);}
 eq("complete forward reconstruction",rebuilt,source);
 for(const r of [...inv.regions].reverse()){eq("ordered exact inverse "+r.index,rebuilt.slice(r.start_utf16,r.start_utf16+r.after.length),r.after);rebuilt=rebuilt.slice(0,r.start_utf16)+r.before+rebuilt.slice(r.start_utf16+r.after.length);}
 eq("complete reverse reconstruction",rebuilt,old);
 eq("all UTF8 and hash utility bodies literal",old.slice(0,old.indexOf("const NATIVE9_ADOPTION_BINDINGS=")),source.slice(0,start));
 eq("interface source",iface.subject.helper,d.source.pin);eq("interface whole inverse",iface.subject.whole_inverse,d.inverse.pin);
 eq("fixed interface bindings",iface.fixed_bindings,B);
 for(const [k,doc]of Object.entries({plan:"plan",observer:"observer",observer_schema:"schema",prior_providers:"prior",prior_consumption:"ledger",prior_adoption:"priorAdoption"}))eq("exact fixed "+k,B[k],d[doc].pin);
 if(d.observerPeer){eq("peer full bytes",H.textPin(d.observerPeer.raw),d.observerPeer.pin);eq("final exact observer peer",B.observer_peer,d.observerPeer.pin);}else eq("peer explicitly pending",B.observer_peer,null);
 ok("missing final peer denied before document reads",source.indexOf('require(pinOK(B.observer_peer),"final Root observer peer is bound")')<source.indexOf('const plan=read(D.plan'));
 eq("selected frozen counts",B.expected_counts,plan.counts);
 eq("exact origin",B.origin,{run_id:53154469552,job_id:164600849323,head:"bf868c0064642985caad38a1dc341cecb90770ba",stage:"7fe384304a0c3e32a24107d44a259794840c0b7c",attempt:1,run_number:1});
 eq("exact parent schemas",[prior.schema,ledger.schema,adoption.schema],[B.parent_schemas.providers,B.parent_schemas.current,B.parent_schemas.adoption]);
 eq("old qualified counts",[prior.providers.length,prior.counts.providers,prior.counts.total_object_bytes],[124,124,69517216]);
 eq("old consumption counts",[ledger.count,ledger.excluded_source_ids.length,new Set(ledger.excluded_source_ids).size],[1029,1029,1029]);
 eq("prior qualified adoption",prior.adoption,d.priorAdoption.pin);eq("prior qualified ledger",prior.current1029,d.ledger.pin);
 eq("current plan baseline",[plan.baseline.actual124,plan.baseline.current1029,plan.baseline.native9_adoption],[d.prior.pin,d.ledger.pin,d.priorAdoption.pin]);
 eq("prior physical object byte sum",prior.providers.reduce((n,r)=>n+r.object.bytes,0),69517216);
 ok("four fresh selected identities",plan.targets.length===4&&plan.targets.every(t=>!ledger.excluded_source_ids.includes(t.source.git_blob)&&!prior.providers.some(r=>r.module===t.module)));
 eq("new complete types",plan.targets.reduce((n,t)=>n+t.public_type_audit.public_type_count,0),26);
 eq("new ordered audits",plan.targets.reduce((n,t)=>n+t.audits.length,0),22);
 eq("frozen field projection counts",plan.targets.map(t=>t.public_type_audit.structure_field_count),[0,0,0,0]);
 ok("prior global status and closed route records retained",!!adoption.global_status&&!!adoption.closed_original_routes);
 for(const fragment of [
  'exact(obs.findings,[],"no observation findings")',
  'exact(obs.documents,refs,"all six actual observation document pins")',
  'exact(s.consumed,members.has(folder+"/SOURCE_CONSUMED.json"),"actual consumption marker "+i)',
  'exact(candidates.map(c=>c.index),passStates.map(s=>s.index),"only exact full-PASS states admitted")',
  'exact(providers.slice(0,124),prior.providers,"first124 complete rows remain literal")',
  'const ids=[...new Set([...ledger.excluded_source_ids,...consumed.map(r=>r.source.git_blob)])].sort()',
  'unresolved_sources:unresolved,no_source_entry:notEntered,source_dispositions:copy(states)',
  'selected_source_evidence:selectedEvidence',
  'closed_original_routes:copy(priorAdoption.closed_original_routes)',
  'source_peer:copy(t.peer),source_API:copy(t.api),imports:copy(t.imports)',
  'execution:{observer:0,native:0,provider:0,source:0,driver:0,original_endpoints:0,refs:0,writes:0}'
 ])ok("retained gate: "+fragment.slice(0,75),source.includes(fragment));
 ok("held BaseSafety stays absent from qualified pool",prior.providers.every(r=>r.module!=="P196.OriginalMotifBaseSafety"));
 ok("held BaseSafety stays outside fresh targets",plan.targets.every(r=>r.module!=="P196.OriginalMotifBaseSafety"));
 ok("no external execution or member-reader calls",!/(?:\bfetch|\breadMember|\bXMLHttpRequest|\bprocess|\btools|\bchild_process)\s*(?:\(|\.)/.test(source));
 eq("one builder declaration only",(source.match(/buildFinite196Native10Adoption\(/g)||[]).length,1);
 eq("zero helper and observer execution",[iface.validation_scope.helper_invocations,iface.validation_scope.actual_observer_invocations,inv.actual_helper_invocations,inv.actual_observer_invocations],[0,0,0,0]);

 if(d.actualObservation){
 for(const k of ["actualObservation","actualInput","actualReadback","actualCustody"]){eq(k+" complete immutable bytes",H.textPin(d[k].raw),d[k].pin);}
 const ob=JSON.parse(d.actualObservation.raw),oi=JSON.parse(d.actualInput.raw),rb=JSON.parse(d.actualReadback.raw),cu=JSON.parse(d.actualCustody.raw),peer=JSON.parse(d.observerPeer.raw);
 eq("Root observer peer exact subject",[peer.subject.source,peer.subject.plan,peer.subject.schema],[d.observer.pin,d.plan.pin,d.schema.pin]);
 eq("Root observer peer closed",peer.status,"CLOSED_COMPACT_FINITE196_NATIVE10_OBSERVER");eq("Root observer peer no findings",peer.findings,[]);
 for(const [name,key]of Object.entries({observation:"actualObservation",observer_input:"actualInput",member_readback:"actualReadback"}))eq("interface exact actual "+name,iface.input.documents[name].pin,d[key].pin);
 eq("actual observer status",ob.status,"VERIFIED_COMPLETE_PARTITION_WITH_ADMISSION_CANDIDATES");
 eq("actual observer closed findings",ob.findings,[]);eq("actual observation bound plan",ob.plan,d.plan.pin);
 eq("actual observer check count",ob.comparisons,ob.checks.length);ok("all actual observer checks pass",ob.checks.every(r=>r.pass===true));
 eq("actual input schema",oi.schema,plan.input_contract.schema);
 for(const name of ["run","jobs","result","inventory","activation","custody"]){eq("actual input exact "+name,H.textPin(oi.documents[name].raw),oi.documents[name].pin);eq("observed exact "+name,ob.documents[name],oi.documents[name].pin);}
 eq("actual custody pin",oi.documents.custody.pin,d.actualCustody.pin);
 eq("actual readback inventory",rb.inventory,oi.documents.inventory.pin);eq("actual readback schema",rb.schema,"P196_NATIVE10_COMPLETE_CURRENT_MEMBER_READBACK_V1");eq("actual readback status",rb.status,"ALL_CURRENT_MEMBERS_BYTE_EXACT");
 const inventory=JSON.parse(oi.documents.inventory.raw);
 eq("actual readback totals",[rb.file_count,rb.unique_blob_count,rb.total_bytes],[inventory.file_count,inventory.unique_blob_count,inventory.total_bytes]);
 eq("readback all paths",rb.files.map(r=>r.path).sort(),inventory.files.map(r=>r.path).sort());
 const im=new Map(inventory.files.map(r=>[r.path,r.pin]));
 ok("whole current member readback pins",rb.files.every(r=>H.equal(r.pin,im.get(r.path))&&H.equal(r.actual,r.pin)));
 eq("actual complete source order",ob.source_dispositions.map(s=>s.index),plan.targets.map(t=>t.index));
 eq("actual current source identities",ob.source_dispositions.map(s=>s.source),plan.targets.map(t=>t.source));
 eq("real full-pass candidate indices",ob.admitted_candidates.map(c=>c.index),ob.source_dispositions.filter(s=>s.status==="SOURCE_AND_TYPE_PASS_CANDIDATE").map(s=>s.index));
 eq("current exact actual origin",[ob.run_id,ob.job_id,ob.head],[B.origin.run_id,B.origin.job_id,B.origin.head]);
 eq("actual input custody physical readback",cu.member_readback,d.actualReadback.pin);
 ok("interface exact actual binding pins",H.equal(iface.actual_evidence_binding.observation,d.actualObservation.pin)&&H.equal(iface.actual_evidence_binding.observer_input,d.actualInput.pin)&&H.equal(iface.actual_evidence_binding.member_readback,d.actualReadback.pin)&&H.equal(iface.actual_evidence_binding.custody,d.actualCustody.pin));

 }else{eq("actual evidence remains pending",iface.actual_evidence_binding,null);for(const k of ["observation","observer_input","member_readback"])eq("pending actual input "+k,iface.input.documents[k].pin,null);}
 const body=v=>{const at=v.indexOf("_ADOPTION_BINDINGS=");return v.slice(v.indexOf(";\n",at)+2);};const back={Native10:"Native9",NATIVE10:"NATIVE9",native10:"native9",Native9:"Native8",NATIVE9:"NATIVE8",native9:"native8","124":"121","1029":"1025","69517216":"68510632"};eq("whole inherited adoption logic literal",body(source).replace(/Native10|NATIVE10|native10|Native9|NATIVE9|native9|69517216|1029|124/g,v=>back[v]),body(old));
 Function(source);ok("syntax parse only",true);
 return{schema:"P196_FINITE196_NATIVE10_ADOPTION_HELPER_STATIC_CHECKS_V1",status:checks.every(c=>c.pass)?"STATIC_DERIVATIVE_CLOSED_HELPER_UNINVOKED":"STATIC_FINDING",comparisons:checks.length,findings:checks.filter(c=>!c.pass),checks,helper_invocations:0,observer_invocations:0,source_provider_driver_executions:0,original_endpoint_requests:0,ref_actions:0};
}