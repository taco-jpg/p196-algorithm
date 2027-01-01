function checkGuard29Observer(I,H){
 const checks=[],findings=[],eq=(name,a,b)=>{const pass=H.equal(a,b);checks.push({name,pass});if(!pass)findings.push({name});},ok=(n,p)=>eq(n,!!p,true),P=I.plan,M=I.manifest,D=I.saved42_descriptor,A=I.affine_descriptor;
 const between=(s,a,b)=>{const i=s.indexOf(a),j=s.indexOf(b,i);if(i<0||j<0)throw Error("Missing static interval");return s.slice(i,j);};
 eq("Immutable final plan identity",H.textPin(I.plan_raw),I.pins.plan);
 ok("Observer embeds one final plan pin",I.source.split(JSON.stringify(I.pins.plan)).length===2);
 eq("Final plan schema",P.schema,"P196_GUARD29_IMMUTABLE_EXPECTED_PLAN_V1");
 eq("Final plan frozen status",P.status,"EXACT_FROZEN_CONTROL_EXPECTATIONS_NOT_LIVE_EVIDENCE");
 eq("Current corrected interface",P.interface,I.pins.interface);
 eq("Current exact manifest",P.manifest,I.pins.manifest);
 eq("Current exact selection",P.selection,M.selection);
 eq("Frozen controller identity",H.textPin(I.frozen_controller),P.frozen.controller);
 eq("Frozen authority identity",H.textPin(I.frozen_authority),P.frozen.authority);
 eq("Frozen workflow identity",H.textPin(I.frozen_workflow),P.frozen.workflow);
 eq("Corrected current control peer",P.current_control_review.review,I.pins.control_peer);
 eq("Exact copied47/source14/type82/audit65 counts",P.counts,M.counts);
 eq("Fourteen new source targets",P.targets.length,14);
 eq("Complete public type count",P.targets.reduce((n,t)=>n+t.driver.public_type_count,0),82);
 eq("Complete ordered audit count",P.targets.reduce((n,t)=>n+t.ordered_audits.length,0),65);
 eq("Original38 provider array literal",P.providers,I.parent_plan.providers);
 for(const n of [25,26,27])eq("Original"+n+" entire expected authority/reader data literal",P["adopted_guard"+n],I.parent_plan["adopted_guard"+n]);
 eq("Prior carrier catalogue unchanged",P.prior_carrier_catalog,I.parent_plan.prior_carrier_catalog);
 eq("Only original38 omissions",P.omission_contract.allowed_payloads,38);
 eq("Only original38 omitted bytes",P.omission_contract.payload_bytes,20377817);
 eq("Nine fully emitted additional objects",P.omission_contract.additional_saved_object_count,9);
 eq("Nine fully emitted additional object bytes",P.omission_contract.additional_saved_object_bytes,4574784);
 eq("Additional object omission forbidden",P.omission_contract.additional_saved_object_omission_allowed,false);
 eq("Inherited hash and byte decoder helpers literal",I.source.slice(0,I.source.indexOf("async function")),I.parent_source.slice(0,I.parent_source.indexOf("async function")));
 const first=between(I.parent_source," const expectedCatalogue="," const ap=P.adopted_guard25");
 ok("Prior38 and activation/custody reader region literal",I.source.includes(first));
 for(const [n,next]of [[25," let addedResult26=null;"],[26," let addedResult27=null;"],[27," const savedRestored=[...restored];"]]){
  const start=n===25?" const ap=P.adopted_guard25":" let addedResult"+n+"=null;";
  ok("Original"+n+" full reader literal",I.source.includes(between(I.parent_source,start,next)));
 }
 const gate=between(I.parent_source,' const failure=await json("CONTROLLER_FAILURE.json"',' ok("Batch exact origin/control identities"').replaceAll("/p196-original-guard28-","/p196-original-guard29-").replaceAll("ORIGINAL_GUARD28_SOURCE_BUILD","ORIGINAL_GUARD29_SOURCE_BUILD");
 ok("Complete source/type/disposition gate literal except current path/origin",I.source.includes(gate));
 eq("Original28 descriptor supplier",P.adopted_guard28.descriptor,M.adopted_guard28_descriptor);
 eq("Original28 helper supplier",P.adopted_guard28.helper,M.adopted_guard28_helper);
 eq("Original28 full provider row",P.adopted_guard28.provider,D.provider);
 eq("Original28 snapshot",P.guard28_consumption_snapshot,D.authorities);
 eq("Original28 retention",P.adopted_guard28.retained,M.adopted_guard28_retention);
 eq("Original28 result counts",P.adopted_guard28.expected_result.counts,D.counts);
 eq("Original28 original full types",P.adopted_guard28.expected_restore_record.original_public_types,18);
 eq("Original28 ordered audits",P.adopted_guard28.expected_restore_record.original_ordered_audits,D.provider.ordered_audits);
 eq("Original28 original driver",P.adopted_guard28.expected_restore_record.original_driver,D.provider.driver);
 for(const [k,r]of Object.entries(P.adopted_guard28.authorities)){eq("Original28 authority pin "+k,r.pin,D.authorities[k]);eq("Original28 authority emitted path "+k,r.path,"adopted_guard28_evidence/"+k.toUpperCase()+".json");}
 for(const [k,r]of Object.entries(P.adopted_guard28.evidence)){eq("Original28 exact evidence "+k,r.pin,D.provider.evidence[k]);eq("Original28 emitted evidence path "+k,r.path,"adopted_guard28_evidence/"+k+".original");}
 eq("Affine descriptor supplier",P.saved_affine.descriptor,M.saved_affine_descriptor);
 eq("Affine helper supplier",P.saved_affine.helper,M.saved_affine_helper);
 eq("Affine entire provider rows",P.saved_affine.providers,A.providers);
 eq("Affine authority snapshot",P.saved_affine_snapshot,A.authorities);
 eq("Five affine records",P.saved_affine.expected_records.length,5);
 eq("Affine result exact counts",P.saved_affine.expected_result.counts,A.counts);
 for(const [k,r]of Object.entries(P.saved_affine.authorities)){eq("Affine exact authority "+k,r.pin,A.authorities[k]);eq("Affine emitted authority path "+k,r.path,"saved_affine_evidence/"+k.toUpperCase()+".json");}
 for(let j=0;j<5;j++){
  const p=A.providers[j],r=P.saved_affine.expected_records[j];
  for(const k of ["index","module","source","object","imports","kind"])eq("Affine original row "+j+" "+k,r[k],p[k]);
  eq("Affine original qualification "+j,r.original_qualification_digest,p.qualification.whole_row_digest);
  eq("Affine exact full qualification digest "+j,H.textPin(H.canonical(p.original_row)+"\n"),p.qualification.whole_row_digest);
  eq("Affine literal qualification location "+j,r.original_qualification_locator,{document:A.authorities.adoption,path:["providers",j]});
  eq("Affine full object retention "+j,r.retained_and_fully_emitted,{path:p.retained_path,pin:p.object});
  eq("Affine source emitted path "+j,p.source_retained_path,"saved_affine/"+p.module.replaceAll(".","/")+".lean.txt");
  for(const k of ["new_full_public_type_credit","new_mathematical_credit","source_compiler_invocations","provider_compiler_invocations","imported_type_audit_invocations","new_external_archive_acquisitions","original_endpoint_requests","old_archive_downloads","historical_registry_or_ledger_writes"])eq("Affine current zero "+j+" "+k,r[k],0);
 }
 const g=A.providers[4].original_row;
 eq("Guards original object unknown",g.original_object_identity,null);
 eq("Guards no original object identity equality claim",g.fresh_object_original_key_equality_claimed,false);
 eq("Guards named audit count",g.named_audits.length,5);eq("Guards no full type credit",g.full_public_type_count,0);
 for(const t of P.targets){
  const x=M.build_order[t.index];
  for(const k of ["module","source","relative_source","role","imports","evidence_kind","literal_ordered_audits"])eq("Target"+t.index+" "+k,t[k],x[k]);
  eq("Target"+t.index+" full driver authority",t.driver,x.public_type_audit);
  eq("Target"+t.index+" ordered audits",t.ordered_audits,x.audits);
  const d=H.textPin(H.canonical(x));eq("Target"+t.index+" exact consumption digest",t.whole_target_digest,{sha256:d.sha256,bytes:d.bytes});
 }
 for(const [key,schema,file]of [["adopted_guard28_restore_result","P196_GUARD29_ADOPTED_GUARD28_COPY_RESULT_V1","RESTORED_ADOPTED_GUARD28.json"],["saved_affine_restore_result","P196_GUARD29_SAVED_AFFINE_COPY_RESULT_V1","RESTORED_SAVED_AFFINE.json"]]){
  ok("Actual main output field "+key,I.main.includes('"'+key+'"'));
  ok("Actual finalizer exact result schema "+schema,I.finalizer.includes('"'+schema+'"'));
  ok("Actual finalizer exact result path "+file,I.finalizer.includes('"'+file+'"'));
 }
 eq("Current omission inventory schema",P.omission_inventory_schema,"P196_GUARD29_ARTIFACT_RETAINED_CLOUD_OMISSION_INVENTORY_V1");
 ok("Actual finalizer omission schema",I.finalizer.includes(P.omission_inventory_schema));
 ok("Actual saved42 exact result schema",I.saved42_helper.includes(P.adopted_guard28.expected_result.schema));
 ok("Actual affine exact result schema",I.affine_helper.includes(P.saved_affine.expected_result.schema));
 ok("Actual main exact total47 bytes",I.main.includes('sum(r["object"]["bytes"] for r in restored)==34252224'));
 ok("Expected current main literal in frozen controller",I.frozen_controller.includes(I.main));
 ok("Expected current finalizer literal in frozen controller",I.frozen_controller.includes(I.finalizer));
 let forward=I.inverse.complete_before_utf8;
 for(const e of I.inverse.edits){eq("Whole inverse forward "+e.label,forward.slice(e.start_utf16,e.start_utf16+e.before.length),e.before);forward=forward.slice(0,e.start_utf16)+e.after+forward.slice(e.start_utf16+e.before.length);}
 eq("Whole forward reconstruction",forward,I.source);
 let reverse=I.source;
 for(const e of [...I.inverse.edits].reverse()){eq("Whole inverse reverse "+e.label,reverse.slice(e.start_utf16,e.start_utf16+e.after.length),e.after);reverse=reverse.slice(0,e.start_utf16)+e.before+reverse.slice(e.start_utf16+e.after.length);}
 eq("Whole reverse reconstruction",reverse,I.parent_source);
 eq("Final code differs from tested draft only in immutable plan pin",I.source.replace(JSON.stringify(I.pins.plan),JSON.stringify(I.pins.draft_plan)),I.draft_source);
 eq("Seven focused synthetic cases",I.synthetic.counts,{cases:7,passed:7,failed:0});
 ok("Every focused result passed",I.synthetic.case_results.every(r=>r.pass&&r.actual_evidence_used===false&&r.source_provider_type_or_endpoint_execution===0));
 for(const forbidden of [/\bfetch\s*\(/,/\brequire\s*\(/,/\bprocess\./,/\btools\./,/\bimport\s*\(/])ok("Pure local-byte observer excludes "+String(forbidden),!forbidden.test(I.source));
 return{schema:"P196_GUARD29_OBSERVER_AUTHOR_STATIC_CHECKS_V1",comparisons:checks.length,checks,findings,execution:{actual_observer_runs:0,controller:0,source_provider_type:0,endpoints:0,refs:0}};
}
