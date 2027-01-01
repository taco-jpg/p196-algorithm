function reviewNative6AdoptionPreparation(d,H){
 const checks=[],ok=(name,pass)=>checks.push({name,pass:!!pass}),eq=(name,a,b)=>ok(name,H.equal(a,b));
 for(const k of ["source","donor","inverse","interface","plan","prior","ledger","priorAdoption","observerPeer"]){
  eq(k+" complete immutable bytes",H.textPin(d[k].raw),d[k].pin);
 }
 const source=d.source.raw,inv=JSON.parse(d.inverse.raw),iface=JSON.parse(d.interface.raw),plan=JSON.parse(d.plan.raw);
 const prior=JSON.parse(d.prior.raw),ledger=JSON.parse(d.ledger.raw),adoption=JSON.parse(d.priorAdoption.raw),peer=JSON.parse(d.observerPeer.raw);
 const marker="const NATIVE6_ADOPTION_BINDINGS=",start=source.indexOf(marker),end=source.indexOf(";\n",start);
 const B=JSON.parse(source.slice(start+marker.length,end));
 eq("helper whole after",inv.after.whole_utf8,source);eq("helper whole before",inv.before.whole_utf8,"");
 eq("complete forward reconstruction",inv.regions[0].after_utf8,source);eq("complete reverse reconstruction",source.slice(inv.regions[0].after_utf8.length),"");
 eq("single complete addition",inv.regions.length,1);eq("zero offsets",[inv.regions[0].offset_before,inv.regions[0].offset_after],[0,0]);
 eq("inverse exact source pin",inv.after.pin,d.source.pin);eq("inverse exact empty pin",inv.before.pin,H.textPin(""));
 ok("all ASCII offsets",Array.from(source).every(c=>c.charCodeAt(0)<128));
 const prefix=d.donor.raw.slice(0,d.donor.raw.indexOf("const EXPECTED_PLAN"));
 eq("literal inherited utilities",source.slice(0,prefix.length),prefix);eq("utility pin",inv.literal_utility_reuse.pin,H.textPin(prefix));
 eq("utility full bytes",inv.literal_utility_reuse.whole_utf8,prefix);eq("utility donor",inv.literal_utility_reuse.donor_source,d.donor.pin);
 eq("interface helper",iface.subject.helper,d.source.pin);eq("interface inverse",iface.subject.whole_inverse,d.inverse.pin);
 eq("interface bindings",iface.fixed_bindings,B);eq("fixed plan",B.plan,d.plan.pin);eq("fixed observer",B.observer,d.donor.pin);
 eq("fixed observer peer",B.observer_peer,d.observerPeer.pin);eq("fixed prior109",B.prior_providers,d.prior.pin);
 eq("fixed current1010",B.prior_consumption,d.ledger.pin);eq("fixed prior adoption",B.prior_adoption,d.priorAdoption.pin);
 eq("selected scope",plan.counts,B.expected_counts);eq("prior109 counts",[prior.providers.length,prior.counts.providers,prior.counts.total_object_bytes],[109,109,61307688]);
 eq("prior1010 unique exact count",[ledger.count,ledger.excluded_source_ids.length,new Set(ledger.excluded_source_ids).size],[1010,1010,1010]);
 eq("prior pool adoption",prior.adoption,d.priorAdoption.pin);eq("prior pool ledger",prior.current1010,d.ledger.pin);
 ok("all seven target identities fresh",plan.targets.length===7&&plan.targets.every(t=>!ledger.excluded_source_ids.includes(t.source.git_blob)&&!prior.providers.some(r=>r.module===t.module)));
 eq("frozen total types",plan.targets.reduce((n,t)=>n+t.public_type_audit.public_type_count,0),80);
 eq("frozen ordered audits",plan.targets.reduce((n,t)=>n+t.audits.length,0),45);
 ok("prior global status and route scope present",adoption.global_status&&adoption.closed_original_routes);
 for(const fragment of [
  'exact(obs.findings,[],"no observation findings")',
  'exact(obs.documents,refs,"all six actual observation document pins")',
  'exact(s.consumed,members.has(folder+"/SOURCE_CONSUMED.json"),"actual consumption marker "+i)',
  'exact(candidates.map(c=>c.index),passStates.map(s=>s.index),"only exact full-PASS states admitted")',
  'exact(providers.slice(0,109),prior.providers,"first109 complete rows remain literal")',
  'const ids=[...new Set([...ledger.excluded_source_ids,...consumed.map(r=>r.source.git_blob)])].sort()',
  'unresolved_sources:unresolved,no_source_entry:notEntered,source_dispositions:copy(states)',
  'selected_source_evidence:selectedEvidence',
  'closed_original_routes:copy(priorAdoption.closed_original_routes)',
  'source_peer:copy(t.peer),source_API:copy(t.api),imports:copy(t.imports)',
  'execution:{observer:0,native:0,provider:0,source:0,driver:0,original_endpoints:0,refs:0,writes:0}'
 ])ok("explicit preserved gate: "+fragment.slice(0,75),source.includes(fragment));
 ok("no external execution or reader calls",!/(?:\bfetch|\breadMember|\bXMLHttpRequest|\bprocess|\btools|\bchild_process)\s*(?:\(|\.)/.test(source));
 eq("one builder declaration only",(source.match(/buildFinite196Native6Adoption\(/g)||[]).length,1);
 ok("zero helper calls recorded",iface.validation_scope.helper_invocations===0&&inv.executed_helper_invocations===0);
 Function(source);ok("syntax parse only",true);
 return{schema:"P196_FINITE196_NATIVE6_ADOPTION_HELPER_STATIC_CHECKS_V1",status:checks.every(c=>c.pass)?"STATIC_PREPARATION_CLOSED_HELPER_UNINVOKED":"STATIC_FINDING",comparisons:checks.length,findings:checks.filter(c=>!c.pass),checks,helper_invocations:0,observer_invocations:0,source_provider_driver_executions:0,original_endpoint_requests:0,ref_actions:0};
}