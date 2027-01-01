function reviewNative8AdoptionDerivative(d,H){
 const checks=[],ok=(name,pass)=>checks.push({name,pass:!!pass}),eq=(name,a,b)=>ok(name,H.equal(a,b));
 for(const k of ["source","parent","inverse","interface","plan","observer","schema","prior","ledger","priorAdoption"])eq(k+" complete immutable bytes",H.textPin(d[k].raw),d[k].pin);
 const source=d.source.raw,old=d.parent.raw,inv=JSON.parse(d.inverse.raw),iface=JSON.parse(d.interface.raw),plan=JSON.parse(d.plan.raw),prior=JSON.parse(d.prior.raw),ledger=JSON.parse(d.ledger.raw),adoption=JSON.parse(d.priorAdoption.raw);
 const marker="const NATIVE8_ADOPTION_BINDINGS=",start=source.indexOf(marker),end=source.indexOf(";\n",start),B=JSON.parse(source.slice(start+marker.length,end));
 eq("complete predecessor source",inv.before.whole_utf8,old);eq("complete current source",inv.after.whole_utf8,source);
 eq("predecessor pin",inv.before.pin,d.parent.pin);eq("current pin",inv.after.pin,d.source.pin);
 let rebuilt=old;
 for(const r of inv.regions){eq("ordered exact region "+r.index,rebuilt.slice(r.start_utf16,r.start_utf16+r.before.length),r.before);rebuilt=rebuilt.slice(0,r.start_utf16)+r.after+rebuilt.slice(r.start_utf16+r.before.length);}
 eq("complete forward reconstruction",rebuilt,source);
 for(const r of [...inv.regions].reverse()){eq("ordered exact inverse "+r.index,rebuilt.slice(r.start_utf16,r.start_utf16+r.after.length),r.after);rebuilt=rebuilt.slice(0,r.start_utf16)+r.before+rebuilt.slice(r.start_utf16+r.after.length);}
 eq("complete reverse reconstruction",rebuilt,old);
 eq("all UTF8 and hash utility bodies literal",old.slice(0,old.indexOf("const NATIVE7_ADOPTION_BINDINGS=")),source.slice(0,start));
 eq("interface source",iface.subject.helper,d.source.pin);eq("interface whole inverse",iface.subject.whole_inverse,d.inverse.pin);
 eq("fixed interface bindings",iface.fixed_bindings,B);
 for(const [k,doc]of Object.entries({plan:"plan",observer:"observer",observer_schema:"schema",prior_providers:"prior",prior_consumption:"ledger",prior_adoption:"priorAdoption"}))eq("exact fixed "+k,B[k],d[doc].pin);
 if(d.observerPeer){eq("peer full bytes",H.textPin(d.observerPeer.raw),d.observerPeer.pin);eq("final exact observer peer",B.observer_peer,d.observerPeer.pin);}else eq("peer explicitly pending",B.observer_peer,null);
 ok("missing final peer denied before document reads",source.indexOf('require(pinOK(B.observer_peer),"final Root observer peer is bound")')<source.indexOf('const plan=read(D.plan'));
 eq("selected frozen counts",B.expected_counts,plan.counts);
 eq("exact origin",B.origin,{run_id:53146616323,job_id:164576174716,head:"09392ef201da568388b65a56d0729c977abc941d",stage:"78134edb1aeb19207674b68eefd80ca68b827d07",attempt:1,run_number:1});
 eq("exact parent schemas",[prior.schema,ledger.schema,adoption.schema],[B.parent_schemas.providers,B.parent_schemas.current,B.parent_schemas.adoption]);
 eq("old qualified counts",[prior.providers.length,prior.counts.providers,prior.counts.total_object_bytes],[118,118,66979016]);
 eq("old consumption counts",[ledger.count,ledger.excluded_source_ids.length,new Set(ledger.excluded_source_ids).size],[1021,1021,1021]);
 eq("prior qualified adoption",prior.adoption,d.priorAdoption.pin);eq("prior qualified ledger",prior.current1021,d.ledger.pin);
 eq("current plan baseline",[plan.baseline.actual118,plan.baseline.current1021,plan.baseline.native7_adoption],[d.prior.pin,d.ledger.pin,d.priorAdoption.pin]);
 eq("prior physical object byte sum",prior.providers.reduce((n,r)=>n+r.object.bytes,0),66979016);
 ok("four fresh selected identities",plan.targets.length===4&&plan.targets.every(t=>!ledger.excluded_source_ids.includes(t.source.git_blob)&&!prior.providers.some(r=>r.module===t.module)));
 eq("new complete types",plan.targets.reduce((n,t)=>n+t.public_type_audit.public_type_count,0),16);
 eq("new ordered audits",plan.targets.reduce((n,t)=>n+t.audits.length,0),15);
 eq("frozen field projection counts",plan.targets.map(t=>t.public_type_audit.structure_field_count),[0,0,0,0]);
 ok("prior global status and closed route records retained",!!adoption.global_status&&!!adoption.closed_original_routes);
 for(const fragment of [
  'exact(obs.findings,[],"no observation findings")',
  'exact(obs.documents,refs,"all six actual observation document pins")',
  'exact(s.consumed,members.has(folder+"/SOURCE_CONSUMED.json"),"actual consumption marker "+i)',
  'exact(candidates.map(c=>c.index),passStates.map(s=>s.index),"only exact full-PASS states admitted")',
  'exact(providers.slice(0,118),prior.providers,"first118 complete rows remain literal")',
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
 eq("one builder declaration only",(source.match(/buildFinite196Native8Adoption\(/g)||[]).length,1);
 eq("zero helper and observer execution",[iface.validation_scope.helper_invocations,iface.validation_scope.actual_observer_invocations,inv.actual_helper_invocations,inv.actual_observer_invocations],[0,0,0,0]);
 Function(source);ok("syntax parse only",true);
 return{schema:"P196_FINITE196_NATIVE8_ADOPTION_HELPER_STATIC_CHECKS_V1",status:checks.every(c=>c.pass)?"STATIC_DERIVATIVE_CLOSED_HELPER_UNINVOKED":"STATIC_FINDING",comparisons:checks.length,findings:checks.filter(c=>!c.pass),checks,helper_invocations:0,observer_invocations:0,source_provider_driver_executions:0,original_endpoint_requests:0,ref_actions:0};
}
