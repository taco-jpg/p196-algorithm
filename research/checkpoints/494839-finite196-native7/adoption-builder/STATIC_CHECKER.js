function reviewNative7AdoptionDerivative(d,H){
 const checks=[],ok=(name,pass)=>checks.push({name,pass:!!pass}),eq=(name,a,b)=>ok(name,H.equal(a,b));
 for(const k of ["source","parent","inverse","interface","plan","observer","schema","prior","ledger","priorAdoption"]){
  eq(k+" complete immutable bytes",H.textPin(d[k].raw),d[k].pin);
 }
 const source=d.source.raw,old=d.parent.raw,inv=JSON.parse(d.inverse.raw),iface=JSON.parse(d.interface.raw),plan=JSON.parse(d.plan.raw);
 const prior=JSON.parse(d.prior.raw),ledger=JSON.parse(d.ledger.raw),adoption=JSON.parse(d.priorAdoption.raw);
 const marker="const NATIVE7_ADOPTION_BINDINGS=",start=source.indexOf(marker),end=source.indexOf(";\n",start),B=JSON.parse(source.slice(start+marker.length,end));
 eq("whole predecessor bytes",inv.prior.text,old);eq("whole successor bytes",inv.current.text,source);
 eq("predecessor pin",inv.prior.pin,d.parent.pin);eq("successor pin",inv.current.pin,d.source.pin);
 eq("literal UTF8/hash helpers",old.slice(0,inv.literal_helpers.before_end),source.slice(0,inv.literal_helpers.after_end));
 eq("old exact body boundary",old.indexOf("function buildFinite196Native6Adoption("),inv.body.before_start);
 eq("new exact body boundary",source.indexOf("function buildFinite196Native7Adoption("),inv.body.after_start);
 const before=old.slice(inv.body.before_start),after=source.slice(inv.body.after_start);
 let rebuilt=before;
 for(const r of inv.body.ordered_substitutions){eq("bounded substitution count "+r.before,rebuilt.split(r.before).length-1,r.count);rebuilt=rebuilt.split(r.before).join(r.after);}
 eq("readiness anchor occurs once",rebuilt.split(inv.body.final_readiness_insertion.before).length-1,1);
 rebuilt=rebuilt.replace(inv.body.final_readiness_insertion.before,inv.body.final_readiness_insertion.after);
 eq("complete body forward",rebuilt,after);
 let reversed=after.replace(inv.body.final_readiness_insertion.after,inv.body.final_readiness_insertion.before);
 for(const r of [...inv.body.ordered_substitutions].reverse()){eq("bounded inverse count "+r.after,reversed.split(r.after).length-1,r.count);reversed=reversed.split(r.after).join(r.before);}
 eq("complete body reverse",reversed,before);
 eq("fixed bindings inverse",B,inv.bindings.after);
 eq("complete source reconstruction",old.slice(0,inv.literal_helpers.before_end)+marker+JSON.stringify(B)+";\n"+rebuilt,source);
 eq("interface helper",iface.subject.helper,d.source.pin);eq("interface inverse",iface.subject.whole_inverse,d.inverse.pin);
 eq("interface fixed bindings",iface.fixed_bindings,B);eq("fixed plan",B.plan,d.plan.pin);eq("fixed observer",B.observer,d.observer.pin);eq("fixed observer schema",B.observer_schema,d.schema.pin);
 eq("fixed actual116",B.prior_providers,d.prior.pin);eq("fixed current1017",B.prior_consumption,d.ledger.pin);eq("fixed prior adoption",B.prior_adoption,d.priorAdoption.pin);
 if(d.observerPeer){eq("final peer whole bytes",H.textPin(d.observerPeer.raw),d.observerPeer.pin);eq("final peer pin",B.observer_peer,d.observerPeer.pin);}
 else eq("preparation peer explicitly absent",B.observer_peer,null);
 ok("pending binding denied before any read",source.indexOf('require(pinOK(B.observer_peer),"final Root observer peer is bound")')<source.indexOf('const plan=read(D.plan'));
 eq("frozen selected counts",plan.counts,B.expected_counts);
 eq("fixed original identity",{run_id:plan.expected_run.id,job_id:plan.expected_run.job_id,head:plan.expected_run.head,stage:plan.expected_run.stage,attempt:plan.expected_run.attempt,run_number:plan.expected_run.run_number},B.origin);
 eq("prior116 counts",[prior.providers.length,prior.counts.providers,prior.counts.total_object_bytes],[116,116,66441208]);
 eq("prior1017 unique exact count",[ledger.count,ledger.excluded_source_ids.length,new Set(ledger.excluded_source_ids).size],[1017,1017,1017]);
 eq("prior exact schemas",[prior.schema,ledger.schema,adoption.schema],[B.parent_schemas.providers,B.parent_schemas.current,B.parent_schemas.adoption]);
 eq("prior pool adoption",prior.adoption,d.priorAdoption.pin);eq("prior pool ledger",prior.current1017,d.ledger.pin);
 eq("current plan baseline",[plan.baseline.actual116,plan.baseline.current1017,plan.baseline.native6_adoption],[d.prior.pin,d.ledger.pin,d.priorAdoption.pin]);
 ok("four source identities remain fresh",plan.targets.length===4&&plan.targets.every(t=>!ledger.excluded_source_ids.includes(t.source.git_blob)&&!prior.providers.some(r=>r.module===t.module)));
 eq("frozen total types",plan.targets.reduce((n,t)=>n+t.public_type_audit.public_type_count,0),32);
 eq("frozen ordered audits",plan.targets.reduce((n,t)=>n+t.audits.length,0),18);
 eq("current structure-field scope",plan.targets.map(t=>t.public_type_audit.structure_field_count),[4,3,0,0]);
 ok("prior global status and route scope present",adoption.global_status&&adoption.closed_original_routes);
 for(const fragment of [
  'exact(obs.findings,[],"no observation findings")',
  'exact(obs.documents,refs,"all six actual observation document pins")',
  'exact(s.consumed,members.has(folder+"/SOURCE_CONSUMED.json"),"actual consumption marker "+i)',
  'exact(candidates.map(c=>c.index),passStates.map(s=>s.index),"only exact full-PASS states admitted")',
  'exact(providers.slice(0,116),prior.providers,"first116 complete rows remain literal")',
  'const ids=[...new Set([...ledger.excluded_source_ids,...consumed.map(r=>r.source.git_blob)])].sort()',
  'unresolved_sources:unresolved,no_source_entry:notEntered,source_dispositions:copy(states)',
  'selected_source_evidence:selectedEvidence',
  'closed_original_routes:copy(priorAdoption.closed_original_routes)',
  'source_peer:copy(t.peer),source_API:copy(t.api),imports:copy(t.imports)',
  'execution:{observer:0,native:0,provider:0,source:0,driver:0,original_endpoints:0,refs:0,writes:0}'
 ])ok("retained gate: "+fragment.slice(0,75),source.includes(fragment));
 ok("no external execution or member-reader calls",!/(?:\bfetch|\breadMember|\bXMLHttpRequest|\bprocess|\btools|\bchild_process)\s*(?:\(|\.)/.test(source));
 eq("one builder declaration only",(source.match(/buildFinite196Native7Adoption\(/g)||[]).length,1);
 eq("zero helper/observer invocations",[iface.validation_scope.helper_invocations,iface.validation_scope.actual_observer_invocations,inv.execution.helper_invocations,inv.execution.observer_invocations],[0,0,0,0]);
 Function(source);ok("syntax parse only",true);
 return{schema:"P196_FINITE196_NATIVE7_ADOPTION_HELPER_STATIC_CHECKS_V1",status:checks.every(c=>c.pass)?"STATIC_DERIVATIVE_CLOSED_HELPER_UNINVOKED":"STATIC_FINDING",comparisons:checks.length,findings:checks.filter(c=>!c.pass),checks,helper_invocations:0,observer_invocations:0,source_provider_driver_executions:0,original_endpoint_requests:0,ref_actions:0};
}