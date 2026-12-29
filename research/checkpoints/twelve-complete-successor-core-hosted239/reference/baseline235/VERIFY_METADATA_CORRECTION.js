function verify235MetadataCorrection(files,H){
 const checks=[]; const ck=(name,condition)=>{checks.push({name,pass:!!condition});};
 const J=x=>JSON.stringify(x,null,2)+"\n",P="history/frozen235/",parse=p=>JSON.parse(files[p]),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const q=parse("QUERY_INVENTORY.json"),oldq=parse(P+"QUERY_INVENTORY.json"),ib=parse("INPUT_BINDINGS.json"),oldib=parse(P+"INPUT_BINDINGS.json");
 const md=parse("EXACT_METADATA_DELTA.json"),oldmd=parse(P+"EXACT_METADATA_DELTA.json"),main=parse("AUTHOR_CONTROL_PREPARATION.json"),oldmain=parse(P+"AUTHOR_CONTROL_PREPARATION.json");
 const revertq={...q,full_literal_gate:oldq.full_literal_gate};ck("sole_query_description_exact_inverse",J(revertq)===files[P+"QUERY_INVENTORY.json"]);
 ck("actual_full_audit_size_and_arities",q.audit.bytes===17400&&eq(q.full_literal_arities,[17,17])&&eq(q.public_arities,[17,17]));
 ck("correct_current_literal_gate",q.full_literal_gate==="Complete unchanged 17400-byte audit: four ordered outputs, both full17/17 literal contracts");
 ck("audit_exact",q.audit.git_blob_sha1==="a2b7b0391832f10986af4bba4b9e3480640ead01"&&eq(q.audit,H.fingerprint(files["source/OneEightLow111ThirteenEightSuccessorAudit.lean.txt"])));
 ck("source_exact",q.source.git_blob_sha1==="9ed7758d16372193e1433040883fc7d42baf5430"&&eq(q.source,H.fingerprint(files["source/OneEightLow111ThirteenEightSuccessor.lean.txt"])));
 ck("all_source_audit_commands_unchanged",eq(q.source_commands,oldq.source_commands)&&eq(q.audit_commands,oldq.audit_commands)&&q.ordered_outputs===8);
 ck("current_input_query_pin",eq(ib.pins.query_inventory,H.fingerprint(files["QUERY_INVENTORY.json"])));
 const revib=JSON.parse(files["INPUT_BINDINGS.json"]);revib.pins.query_inventory=oldib.pins.query_inventory;ck("sole_input_pin_exact_inverse",J(revib)===files[P+"INPUT_BINDINGS.json"]);
 ck("other_input_pins_exact",Object.keys(oldib.pins).filter(k=>k!=="query_inventory").every(k=>eq(ib.pins[k],oldib.pins[k])));
 ck("all_targets_counts_resources_authority_exact",["ordered_targets","count_joins","resources","runtime","authority","required_actual_actor","execution","accounting"].every(k=>eq(ib[k],oldib[k])));
 ck("metadata_9_documents_retained",md.documents.length===9&&md.document_count===oldmd.document_count);
 const changes=["QUERY_INVENTORY.json","INPUT_BINDINGS.json"];
 ck("seven_unaffected_metadata_documents_exact",md.documents.filter(d=>!changes.includes(d.path)).every(d=>eq(d,oldmd.documents.find(x=>x.path===d.path))));
 const get=(o,p)=>p.reduce((a,k)=>a[k],o);
 function apply(x,ops,reverse){x=JSON.parse(JSON.stringify(x));for(const op of(reverse?[...ops].reverse():ops)){const p=op.path;let a=x;for(const k of p.slice(0,-1))a=a[k];const present=reverse?op.before_present:op.after_present;if(present)a[p[p.length-1]]=JSON.parse(JSON.stringify(reverse?op.before:op.after));else delete a[p[p.length-1]];}return x;}
 const stable=x=>Array.isArray(x)?x.map(stable):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,stable(x[k])])):x;
 for(const p of changes){const d=md.documents.find(x=>x.path===p),base=parse(d.baseline_path),cur=parse(p);ck(p+":current_whole_pin",eq(d.current,H.fingerprint(files[p])));ck(p+":original_baseline_pin_retained",eq(d.baseline,oldmd.documents.find(x=>x.path===p).baseline));ck(p+":semantic_forward",eq(stable(apply(base,d.operations,false)),stable(cur)));ck(p+":semantic_inverse",eq(stable(apply(cur,d.operations,true)),stable(base)));}
 const revmd=JSON.parse(files["EXACT_METADATA_DELTA.json"]);for(const p of changes){const i=revmd.documents.findIndex(d=>d.path===p);revmd.documents[i]=oldmd.documents.find(d=>d.path===p);}revmd.operation_count=oldmd.operation_count;ck("whole_metadata_exact_inverse",J(revmd)===files[P+"EXACT_METADATA_DELTA.json"]);
 ck("one_new_baseline_operation_only",md.operation_count===358&&oldmd.operation_count===357);
 ck("main_input_pin_current",eq(main.operative["INPUT_BINDINGS.json"],H.fingerprint(files["INPUT_BINDINGS.json"])));
 ck("main_metadata_pin_current",eq(main.operative["EXACT_METADATA_DELTA.json"],H.fingerprint(files["EXACT_METADATA_DELTA.json"])));
 ck("main_70705_status_and_remainder_separate",main.old70705==="INTERRUPTED_UNKNOWN"&&main.unknown_remainder==="UNQUANTIFIED");
 ck("accounting_already_correct_and_unchanged",ib.accounting.old70705==="INTERRUPTED_UNKNOWN"&&ib.accounting.unknown_remainder==="UNQUANTIFIED"&&eq(ib.accounting,oldib.accounting));
 ck("known_lower_and_exact_null_retained",main.known_lower_observation===oldmain.known_lower_observation&&main.known_lower_observation==="6733.5973949069926"&&main.exact_total===null);
 ck("prior334_and14_retained_not_rerun",main.retained_pre_correction_comparisons===334&&main.retained_pre_correction_assessments===14&&JSON.parse(files["AUTHOR_CURRENT_COMPARISONS.json"]).failed.length===0);
 ck("current_gate_has_no_11737_or_18_17_residue",!(/11737|full18\/17/.test(files["QUERY_INVENTORY.json"])));
 for(const p of ["PREPARATION_SCOPE.json","CURRENT_SOURCE_AUTHORITY.json","CURRENT_CONTROL_REVIEW.REQUIRED.json","INPUT_BINDINGS.json"]){const s=files[p];ck(p+":no_wrong_current_literal_description",!s.includes("unchanged11737-byte")&&!s.includes("full18/17"));}
 ck("baseline_wrong_gate_preserved_verbatim",files["reference/baseline232/QUERY_INVENTORY.json"].includes("11737")&&files[P+"QUERY_INVENTORY.json"].includes("full18/17"));
 ck("executable_runner_pin_exact",H.fingerprint(files["HOSTED_RUNNER.py"]).git_blob_sha1==="558e86cbf21ee1c1a36b1ecad80be4cdc53cc0cf");
 ck("workflow_pin_exact",H.fingerprint(files["HOSTED_WORKFLOW.yml.txt"]).git_blob_sha1==="b3e8e90163387cfe1aadbe1fdba3ec58ff1e1a6b");
 ck("template_exact",H.fingerprint(files["ACTIVATION.TEMPLATE.json"]).git_blob_sha1==="8cd93fcb3272ddb7e7dbd00b15c267b3b33ae498");
 ck("controller_delta_exact",H.fingerprint(files["EXACT_CONTROLLER_DELTA.json"]).git_blob_sha1==="6a432639016cff6810770407abe8064043e44cda");
 ck("fresh_authority_still_null",main.independent_control_review===null&&main.fresh_authority===null&&main.operative_ledger===null);
 return{schema:"p196-sole235-focused-metadata-correction-checks-v1",passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks,prior334_rerun:false,source_math_native_controller_provider_probe_ref_actions:0};
}
