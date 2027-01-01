function reviewObserver28Delivery(I,H){
 const checks=[],eq=(name,a,b)=>checks.push({name,pass:H.equal(a,b)}),ok=(name,p)=>checks.push({name,pass:!!p}),pin=w=>({git_blob:w.git_blob,bytes:w.bytes,sha256:w.sha256}),doc=n=>JSON.parse(I[n].raw);
 for(const[k,w]of Object.entries(I))eq("Delivery input bytes "+k,H.textPin(w.raw),pin(w.pin));
 const A=doc("api"),X=doc("index"),M=doc("map"),E=doc("append"),F=doc("handoff"),P=doc("plan"),C=doc("schema"),R=doc("results"),U=doc("static_checks");
 eq("API exact observer",A.subject.source,pin(I.source.pin));eq("API exact plan",A.subject.expected_plan,pin(I.plan.pin));eq("API exact schema",A.subject.input_schema,pin(I.schema.pin));
 eq("API input contract whole",A.input_contract,C);eq("API scope counts",A.scope,P.counts);
 eq("API full inverse",A.whole_inverse,pin(I.inverse.pin));eq("API current frozen links",A.current_control.frozen,P.frozen);
 for(const k of ["manifest","selection","interface"])eq("API control "+k,A.current_control[k],P[k]);
 eq("API current whole control packet",A.current_control.api,pin(I.control_api.pin));
 eq("API exact Root freeze",A.current_control.root_freeze,pin(I.root_freeze.pin));
 eq("API current helper",A.current_control.saved41_helper,P.adopted_guard27.helper);
 eq("API current descriptor",A.current_control.saved41_descriptor,P.adopted_guard27.descriptor);
 eq("API reused saved41 peer",A.current_control.saved41_peer,pin(I.saved41_peer.pin));
 eq("API parent source",A.parent.source,P.parent_observer);eq("API parent plan",A.parent.plan,P.parent_plan);
 eq("API parent peer",A.parent.closed_peer,pin(I.parent_peer.pin));
 for(const [k,n]of [["plan_builder","plan_builder"],["plan_inputs","plan_inputs"],["static_checker","static_checker"],["static_inputs","static_inputs"],["static_checks","static_checks"]])eq("API saved "+k,A[k],pin(I[n].pin));
 eq("Author checks exact count",U.comparisons,U.checks.length);eq("Author checks no open findings",U.findings,[]);
 eq("Author checks API summary",A.author_validation.static_comparisons,U.comparisons);eq("Author findings API summary",A.author_validation.static_findings,0);
 for(const k of ["subject","parent","current_control","whole_inverse","plan_builder","plan_inputs","static_checker","static_inputs","static_checks","synthetic","scope","execution"])eq("INDEX full "+k,X[k],A[k]);
 eq("INDEX binds exact API",X.api,pin(I.api.pin));
 eq("Synthetic subject exact",R.source,pin(I.source.pin));eq("Synthetic plan exact",R.production_plan,pin(I.plan.pin));
 for(const k of ["fixture","runner"]){eq("Synthetic "+k+" exact",R[k],pin(I[k].pin));eq("API synthetic "+k,A.synthetic[k],pin(I[k].pin));}
 eq("API synthetic results",A.synthetic.results,pin(I.results.pin));
 eq("Synthetic declared count",R.cases,10);eq("Synthetic rows count",R.rows.length,10);eq("Synthetic pass count",R.passed,10);eq("Synthetic failure count",R.failed,0);
 eq("API synthetic declared counts",[A.synthetic.cases,A.synthetic.passed,A.synthetic.failed],[10,10,0]);
 const names=["all_pass","fresh_source0_rejected","fresh_type0_rejected","mixed_lineage4_rejected","missing_added27_object","wrong_added27_restore_scope","missing_batch_latest27","omitted_added27_object","missing_original27_qualification","source_consumed_controller_abort"];
 eq("Exact focused case set",R.rows.map(r=>r.name),names);
 for(const r of R.rows){ok("Author focused outcome "+r.name,r.pass===true&&r.actual_evidence_used===false&&r.fixture_only_plan_rebind===true);ok("Runner declares case "+r.name,I.runner.raw.includes(r.name));}
 const good=new Map([["all_pass",6],["fresh_source0_rejected",0],["fresh_type0_rejected",0],["mixed_lineage4_rejected",4]]);
 for(const r of R.rows){
  if(good.has(r.name)){eq("Valid partition "+r.name,r.status,"VERIFIED_ORIGINAL_PARTITION_ADOPTION_CANDIDATES");eq("No fixture mismatch "+r.name,r.findings,0);eq("Exact candidate count "+r.name,r.adoptable_count,good.get(r.name));ok("Read new object on complete "+r.name,r.added27_object_read);}
  else if(r.name==="source_consumed_controller_abort"){eq("Abort status",r.status,"INCOMPLETE_ORIGINAL_EVIDENCE_PRESERVE_ONLY");eq("Abort zero candidates",r.adoptable_count,0);eq("Abort retains consumed identity",r.consumed_count,1);eq("Abort unknown source status",r.individual_dispositions[0].status,"CONSUMED_OUTCOME_UNKNOWN");}
  else{eq("Tamper excludes candidates "+r.name,r.adoptable_count,0);ok("Tamper detected "+r.name,r.findings>0);}
 }
 const byName=Object.fromEntries(R.rows.map(r=>[r.name,r]));
 eq("Source rejection dependency partition",byName.fresh_source0_rejected.individual_dispositions.map(r=>r.status),["REJECTED",...Array(5).fill("EXPLICIT_UNINVOKED")]);
 eq("Type rejection dependency partition",byName.fresh_type0_rejected.individual_dispositions.map(r=>r.status),["IMPORT_TYPE_AUDIT_REJECTED",...Array(5).fill("EXPLICIT_UNINVOKED")]);
 eq("Mixed dependency partition",byName.mixed_lineage4_rejected.individual_dispositions.map(r=>r.status),[...Array(4).fill("PASS"),"REJECTED","EXPLICIT_UNINVOKED"]);
 ok("Isolated fixture-only plan rebind",I.runner.raw.includes('source.split(old).length!==2')&&I.runner.raw.includes('source.replace(old,replacement)')&&I.runner.raw.includes('fixture_only_plan_rebind:true,actual_evidence_used:false'));
 ok("Fixture clones expected data before editing",I.fixture.raw.includes('P=clone(planTemplate)'));
 ok("Fixture uses fabricated source bytes",I.fixture.raw.includes('SYNTHETIC SOURCE')&&I.fixture.raw.includes('NEVER COMPILED'));
 ok("New original27 synthetic addition is explicit",I.fixture.raw.includes('function addGuard28SyntheticSavedObject')&&I.fixture.raw.includes('status:"EXACT_ORIGINAL_PARTITION_ADOPTED"')&&I.fixture.raw.includes('public_type_count:24'));
 ok("Native dependency imports drive synthetic blocking",I.fixture.raw.includes('blocked=t.imports.filter')&&I.fixture.raw.includes('if(blocked.length||options.emptyUninvoked===t.index)'));
 eq("Map count",M.entries.length,14);eq("Append count",E.entries.length,3);
 eq("Append exact main map",E.main_map,pin(I.map.pin));
 const entries=[...M.entries,...E.entries],known=new Map(Object.values(I).map(w=>[w.pin.git_blob,pin(w.pin)])),paths=new Set();
 for(const e of entries){
  ok("Safe unique intended path "+e.path,e.path.startsWith(M.root+"/")&&!e.path.includes("..")&&!paths.has(e.path));paths.add(e.path);
  eq("Blob mode "+e.path,[e.mode,e.type],["100644","blob"]);
  eq("Exact whole-read member "+e.path,{git_blob:e.sha,bytes:e.bytes,sha256:e.sha256},known.get(e.sha));
 }
 for(const [k,n]of [["index","index"],["api","api"],["map","map"],["readback","readback"],["source","source"],["plan","plan"],["schema_pin","schema"]])eq("Handoff exact "+k,F[k],pin(I[n].pin));
 eq("Handoff synthetic count",F.synthetic_cases,10);eq("Handoff no actual evidence",F.actual_evidence_used,false);
 eq("No map source/controller mutation",M.source_controller_workflow_changes,0);eq("No map actual evidence",M.actual_evidence_used,false);eq("No map refs",M.ref_actions,0);
 return {schema:"P196_FRONTIER_GUARD28_OBSERVER_DELIVERY_PEER_CHECKS_V1",comparisons:checks.length,findings:checks.filter(r=>!r.pass),checks,synthetic_qualification:"All10 author cases and complete builder/runner/results were reviewed and joined; no independent synthetic rerun or expansion.",execution:{actual_observer:0,native_source_provider_controller:0,endpoints:0,refs:0}};
}
