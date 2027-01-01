function checkObserver34Peer(T,H) {
 const checks=[]; const eq=(name,a,b)=>checks.push({name,pass:H.equal(a,b)}); const ok=(name,v)=>eq(name,Boolean(v),true);
 const J=k=>JSON.parse(T[k]), pin=k=>H.textPin(T[k]), own=(o,k)=>Object.prototype.hasOwnProperty.call(o,k);
 const canon=v=>v===null||typeof v!=="object"?JSON.stringify(v):Array.isArray(v)?"["+v.map(canon).join(",")+"]":"{"+Object.keys(v).sort().map(k=>JSON.stringify(k)+":"+canon(v[k])).join(",")+"}";
 const S=T.source,O=T.parent_source,P=J("plan"),Q=J("parent_plan"),I=J("source_inverse"),PI=J("plan_inverse");
 const M=J("manifest"),A=J("authority"),C=J("context"),D=J("adoption"),API=J("api"),SC=J("schema"),PE=J("parent_peer");
 eq("exact parent source pin",I.before,pin("parent_source"));eq("exact current source pin",I.after,pin("source"));
 eq("embedded complete before source",I.whole_before,O);eq("embedded complete after source",I.whole_after,S);
 eq("source inverse restored descriptor",I.inverse_restored,pin("parent_source"));
 eq("source edit count",I.edits.length,17);eq("declared source edit count",API.preservation.exact_source_edits,17);
 let f=O;for(let i=0;i<I.edits.length;i++){const e=I.edits[i];eq("source forward occurrence "+i,f.split(e.before).length-1,e.occurrences);f=f.split(e.before).join(e.after);}
 eq("complete source forward reconstruction",f,S);
 let r=S;for(let i=I.edits.length-1;i>=0;i--){const e=I.edits[i];eq("source reverse occurrence "+i,r.split(e.after).length-1,e.occurrences);r=r.split(e.after).join(e.before);}
 eq("complete source reverse reconstruction",r,O);
 const expectedKeys=["schema","task","checkpoint_root","workflow_path","activation_path","frozen","manifest","selection","interface","parent_observer","parent_plan","counts","targets","omission_inventory_schema","execution","current_control_review","current_consumption_context","current_inputs_verified","guard33_consumption_snapshot"];
 eq("exact plan delta field order",PI.changes.map(x=>x.key),expectedKeys);eq("plan delta count",PI.changes.length,19);
 eq("plan before identity",PI.before,pin("parent_plan"));eq("plan after identity",PI.after,pin("plan"));eq("plan reverse descriptor",PI.inverse_restored,pin("parent_plan"));
 const np=JSON.parse(T.parent_plan),op=JSON.parse(T.plan);
 for(const x of PI.changes){eq("plan old ownership "+x.key,own(Q,x.key),x.had_before);eq("plan new ownership "+x.key,own(P,x.key),x.has_after);
  if(x.had_before)eq("plan old complete value "+x.key,Q[x.key],x.before);if(x.has_after)eq("plan new complete value "+x.key,P[x.key],x.after);
  if(x.has_after)np[x.key]=x.after;else delete np[x.key];
 }
 for(const x of PI.changes.slice().reverse()){if(x.had_before)op[x.key]=x.before;else delete op[x.key];}
 eq("complete plan forward bytes",JSON.stringify(np,null,2)+"\n",T.plan);eq("complete plan reverse bytes",JSON.stringify(op,null,2)+"\n",T.parent_plan);
 eq("actual plan changed fields",Object.keys(P).filter(k=>!own(Q,k)||!H.equal(P[k],Q[k])).sort(),expectedKeys.slice().sort());
 for(const k of Object.keys(Q).filter(k=>!expectedKeys.includes(k)))eq("literal inherited plan field "+k,P[k],Q[k]);
 eq("base original38 identities",P.providers.length,38);
 eq("composite54 count",P.providers.length+["adopted_guard25","adopted_guard26","adopted_guard27","adopted_guard28"].reduce((n,k)=>n+(P[k].provider?1:0),0)+["saved_affine","adopted_guard30","adopted_guard31","adopted_guard32"].reduce((n,k)=>n+P[k].providers.length,0),54);
 eq("no new33 copy reader",own(P,"adopted_guard33"),false);eq("new copy helper count",API.scope.new_provider_copy_helpers,0);
 eq("parent peer source",PE.subject.source,pin("parent_source"));eq("parent peer plan",PE.subject.plan,pin("parent_plan"));ok("parent complete peer closed",PE.status.startsWith("CLOSED_"));
 eq("API parent peer",API.parent.distinct_peer,pin("parent_peer"));
 eq("immutable expected plan in source",JSON.parse(S.match(/const pp=(\{[^\n]+?\});/)[1]),pin("plan"));
 eq("immutable parent plan in inverse",I.old_plan,pin("parent_plan"));eq("immutable new plan in inverse",I.new_plan,pin("plan"));
 eq("schema expected plan",SC.expected_plan,pin("plan"));eq("API source",API.subject.source,pin("source"));eq("API plan",API.subject.expected_plan,pin("plan"));eq("API schema",API.subject.input_schema,pin("schema"));
 eq("API source inverse",API.preservation.whole_source_inverse,pin("source_inverse"));eq("API plan inverse",API.preservation.whole_plan_inverse,pin("plan_inverse"));
 eq("current observer entry point",API.subject.entry_point,"observeOriginalGuard34(planRaw,input,readMember)");
 ok("source exact current entry point",S.includes("function observeOriginalGuard34(planRaw,input,readMember)"));
 eq("schema current input tag",SC.input.schema,"P196_GUARD34_ORIGINAL_RESULT_INPUT_V1");
 eq("schema current report tag",SC.output.schema,"P196_GUARD34_RESULT_OBSERVER_REPORT_V1");
 for(const k of ["controller","authority","workflow"]){eq("current frozen "+k,P.frozen[k],pin(k));eq("API frozen "+k,API.current_control[k],pin(k));}
 for(const k of ["manifest","selection","interface"]){eq("current plan "+k,P[k],pin(k));eq("API current "+k,API.current_control[k],pin(k));}
 eq("API complete freeze",API.current_control.freeze,pin("freeze"));eq("plan frozen-review interface",P.current_control_review.interface,pin("interface"));eq("plan frozen-review freeze",P.current_control_review.freeze,pin("freeze"));
 for(const k of ["task","checkpoint_root","workflow_path","activation_path","limits","runtime","counts","current_consumption_context","guard33_consumption_snapshot"])eq("current manifest plan "+k,P[k],M[k]);
 for(const k of ["counts","current_consumption_context","guard33_consumption_snapshot"])eq("frozen authority current "+k,A[k],P[k]);
 eq("context immutable pin",P.current_consumption_context,pin("context"));eq("context exact status",C.status,"CURRENT_AFTER_COMPLETE_ORIGINAL33_PARTITION");
 eq("context955 count",C.count,955);eq("context955 list count",C.excluded_source_ids.length,955);eq("context955 unique count",new Set(C.excluded_source_ids).size,955);
 eq("original33 zero admissions",D.source_and_type_admissions.length,0);eq("original33 rejected count",D.rejected_sources.length,2);eq("original33 consumed count",D.consumed.length,2);eq("original33 explicit uninvoked count",D.uninvoked.length,12);
 eq("original33 formal status",D.status,"VERIFIED_ORIGINAL_PARTITION_ZERO_SOURCE_OR_TYPE_ADMISSIONS");eq("original33 findings",D.findings,0);eq("original33 preserved54",D.provider_count_after_admission,54);eq("original33 original54",D.original_provider_count,54);
 eq("original33 pool unchanged",D.original_pool_unchanged,true);eq("original33 no new object bytes",D.new_original_object_bytes,0);
 for(const k of ["adoption","custody","inventory","observation","batch","cache"])eq("current33 immutable snapshot "+k,P.guard33_consumption_snapshot[k],pin(k));
 eq("schema33 current snapshot",SC.added_scope.snapshot,P.guard33_consumption_snapshot);eq("schema33 context",SC.added_scope.current_consumption_context,P.current_consumption_context);eq("schema33 excluded955",SC.added_scope.excluded_source_count,955);
 eq("schema33 new objects",SC.added_scope.new_objects,0);eq("schema33 new credit",SC.added_scope.new_type_or_audit_credit,0);
 eq("current target count",P.targets.length,19);eq("manifest target count",M.build_order.length,19);
 const fields=["index","module","source","relative_source","role","imports","evidence_kind"];
 for(let i=0;i<P.targets.length;i++){const x=P.targets[i],m=M.build_order[i];for(const k of fields)eq("target "+i+" "+k,x[k],m[k]);
  eq("target "+i+" exact sequence",x.index,i);const d=H.textPin(canon(m));eq("target "+i+" complete target digest",x.whole_target_digest,{sha256:d.sha256,bytes:d.bytes});
  eq("target "+i+" whole driver contract",x.driver,m.public_type_audit);eq("target "+i+" ordered audits",x.ordered_audits,m.audits);eq("target "+i+" literal audits",x.literal_ordered_audits,m.literal_ordered_audits);
  eq("target "+i+" source API",x.source_api,m.author_api);eq("target "+i+" distinct peer",x.closed_source_peer,m.independent_peer);
  eq("target "+i+" source path",x.source_path,"source_"+i+"/SOURCE.lean.txt");eq("target "+i+" object path",x.source_object_path,"source_"+i+"/"+x.module.split(".").pop()+".olean");eq("target "+i+" type folder",x.type_folder,"source_"+i+"_public_types");
  eq("target "+i+" unconsumed",C.excluded_source_ids.includes(x.source.git_blob),false);
 }
 const totals={providers:54,object_bytes:37465576,targets:19,source_bytes:P.targets.reduce((a,t)=>a+t.source.bytes,0),driver_bytes:P.targets.reduce((a,t)=>a+t.driver.source.bytes,0),full_types:P.targets.reduce((a,t)=>a+t.driver.public_type_count,0),ordered_audits:P.targets.reduce((a,t)=>a+t.ordered_audits.length,0),excluded_source_ids:955,new_provider_copy_helpers:0};
 eq("complete byte-derived API scope",API.scope,totals);eq("derived new bytes",totals.source_bytes,216161);eq("derived driver bytes",totals.driver_bytes,92556);eq("derived full types",totals.full_types,75);eq("derived audit count",totals.ordered_audits,60);
 const from=(raw,begin,end)=>{const a=raw.indexOf(begin);if(a<0)throw Error("Missing bounded record: "+begin);const b=raw.indexOf(end,a+begin.length);if(b<0)throw Error("Unclosed bounded record");return raw.slice(a+begin.length,b);};
 function literalValue(expr){expr=expr.trim();const py=expr.match(/^m\["([A-Za-z0-9_]+)"\]$/);if(py)return M[py[1]];const js=expr.match(/^([Pm])\.([A-Za-z0-9_.]+)$/);if(js)return js[2].split(".").reduce((v,k)=>v[k],js[1]==="P"?P:M);if(/^(?:[0-9]+|true|false|null|"(?:[^"\\]|\\.)*")$/.test(expr))return JSON.parse(expr);throw Error("Unsupported static scalar "+expr);}
 function shallow(text,python){const out={};for(const item of text.split(",")){if(!item.trim())continue;const mt=item.trim().match(python?/^"([A-Za-z0-9_]+)"\s*:\s*([\s\S]+)$/:/^([A-Za-z0-9_]+)\s*:\s*([\s\S]+)$/);if(!mt)throw Error("Unparsed static field");if(own(out,mt[1]))throw Error("Duplicate static field");out[mt[1]]=literalValue(mt[2]);}return out;}
 const expected=shallow(from(S,'eq("Actual current input verification",iv,{','});'),false);
 const emitted=shallow(from(T.validator,'save(OUT/"INPUTS_VERIFIED.json",{','})'),true);
 eq("current input field names",Object.keys(expected).sort(),Object.keys(emitted).sort());
 eq("current input46 fields",Object.keys(expected).length,46);
 for(const k of Object.keys(emitted))eq("controller emitted current input "+k,expected[k],emitted[k]);
 eq("input status exact",expected.status,"EXACT_FIXED54_NINETEEN_SOURCE_INPUTS_VERIFIED");
 ok("manifest33 snapshot gate present",S.includes('eq("Current manifest exact original33 zero-admission snapshot",m.guard33_consumption_snapshot,P.guard33_consumption_snapshot);'));
 ok("authority33 snapshot gate present",S.includes('eq("Current authority exact original33 zero-admission snapshot",authority.guard33_consumption_snapshot,P.guard33_consumption_snapshot);'));
 ok("final batch/cache snapshot gate present",S.includes('eq(label+" exact original33 zero-admission consumption",record.guard33_consumption_snapshot,P.guard33_consumption_snapshot);'));
 eq("main emits33 snapshot for batch/cache",T.main.split('"guard33_consumption_snapshot":m["guard33_consumption_snapshot"]').length-1,2);
 ok("nineteen complete one-entry accounting",S.includes("entered.length+uninvoked.length===19"));ok("complete input failure blocks adoption",S.includes('return done("CURRENT_INPUT_VERIFICATION_MISMATCH_NO_ADOPTION",false)'));
 ok("strict callback original byte checking",S.includes("const b=await readMember(path,p.bytes),q=bytesPin(b)"));
 ok("complete final gate remains",S.includes("adoptable_new_sources:complete&&findings.length===0?candidates:[]"));
 eq("source direct tool access",/\btools\./.test(S),false);eq("source direct network call",/\bfetch\s*\(/.test(S),false);
 eq("schema historical prior33 scope retained",[SC.inherited_saved_scope.new_source_targets,SC.inherited_saved_scope.full_public_types,SC.inherited_saved_scope.ordered_audits],[14,63,49]);
 eq("schema inherited composite54",SC.unchanged_scope.composite_provider_count,54);eq("schema inherited50 reader",SC.unchanged_scope.old50_readers,"BYTE_LITERAL");eq("schema all54 reader",SC.unchanged_scope.all_prior54_readers,"BYTE_LITERAL");
 eq("schema exact original38 omission count",SC.unchanged_scope.old38_omission_payloads,38);eq("schema original38 omission bytes",SC.unchanged_scope.old38_payload_bytes,20377817);eq("schema current later fully emitted count",SC.inherited_saved_scope.fully_emitted_saved_objects,16);
 eq("schema same32 result schema",SC.inherited_original32_scope.admitted32_result_schema,"P196_GUARD33_ADOPTED_GUARD32_COPY_RESULT_V1");
 const AC=J("author_checks"),SY=J("synthetic"),SI=J("synthetic_initial");
 eq("recorded author comparisons",AC.comparisons,401);eq("recorded author check length",AC.checks.length,401);eq("recorded author findings",AC.findings,[]);ok("recorded author predicates",AC.checks.every(x=>x.pass===true));
 eq("recorded five cases",SY.cases,5);eq("recorded test count",SY.tests.length,5);eq("recorded six invocations",SY.synthetic_observer_invocations,6);eq("recorded final status",SY.status,"PASS");
 for(let i=0;i<5;i++){eq("recorded focused case "+i,SY.tests[i].pass,true);eq("recorded case identity "+i,SY.tests[i].name,SI.tests[i].name);if(i<4)eq("preserved original focused case "+i,SY.tests[i],SI.tests[i]);if(own(SY.tests[i],"adoptable"))eq("recorded rejection-only case "+i,SY.tests[i].adoptable,0);}
 eq("initial expectation finding retained",SI.status,"FINDING");eq("initial sole failure",SI.tests.filter(x=>!x.pass).length,1);
 eq("initial record pin",SY.initial_expected_status_correction.record,pin("synthetic_initial"));eq("corrected case index",SY.initial_expected_status_correction.case,4);
 eq("initial expectation",SY.initial_expected_status_correction.before,SI.tests[4].expected);eq("actual returned status unchanged",SI.tests[4].status,SY.tests[4].status);eq("corrected expected status",SY.initial_expected_status_correction.after,SY.tests[4].expected);
 eq("only corrected case rerun",SY.initial_expected_status_correction.only_corrected_case_rerun,true);eq("synthetic actual evidence reads",SY.actual_original_evidence_reads,0);eq("synthetic compiler/controller/provider executions",SY.source_provider_type_or_controller_executions,0);
 const names={source:"source",expected_plan:"plan",schema_contract:"schema",parent_source:"parent_source",parent_plan:"parent_plan",parent_distinct_peer:"parent_peer",source_inverse:"source_inverse",plan_inverse:"plan_inverse",manifest:"manifest",authority:"authority",interface:"interface",freeze:"freeze",current955:"context",adoption33:"adoption"};
 const AI=J("author_inputs");for(const [k,v]of Object.entries(names))eq("author input reference "+k,AI[k],pin(v));
 eq("API author checker",API.static.checker,pin("author_checker"));eq("API author inputs",API.static.inputs,pin("author_inputs"));eq("API author checks",API.static.checks,pin("author_checks"));eq("API synthetic record",API.focused_synthetic.record,pin("synthetic"));eq("API work",API.work,pin("work"));
 const MAP=J("map"),APP=J("append"),byPin=new Map(Object.keys(T).map(k=>[pin(k).git_blob,{key:k,pin:pin(k)}]));
 eq("author main delivery count",MAP.files.length,11);eq("author append count",APP.files.length,1);eq("author append parent",APP.base_map,pin("map"));
 const all=MAP.files.concat(APP.files);eq("all delivery paths unique",new Set(all.map(x=>x.path)).size,all.length);
 for(const e of all){ok("delivery bounded path "+e.path,e.path.startsWith(MAP.root+"/")&&!e.path.split("/").includes(".."));ok("delivery raw input present "+e.path,byPin.has(e.pin.git_blob));if(byPin.has(e.pin.git_blob))eq("delivery complete hash "+e.path,e.pin,byPin.get(e.pin.git_blob).pin);}
 return{schema:"P196_SEMANTIC_OBSERVER34_INDEPENDENT_CHECKS_V1",comparisons:checks.length,findings:checks.filter(x=>!x.pass),checks,static_input_fields:Object.keys(expected).length,author_payload_placements:all.length,qualification:"Inherited schema scope14/63/49 is historical prior33 metadata; current API scope and exact plan targets bind19/75/60. No author byte change.",execution:{observer_invocations:0,synthetic_invocations:0,actual_guard34_evidence_reads:0,controller_provider_source_type_executions:0,original_endpoint_requests:0,ref_changes:0}};
}
function checkObserver34ReleaseBindings(T,H) {
 const checks=[];const eq=(name,a,b)=>checks.push({name,pass:H.equal(a,b)});
 const P=JSON.parse(T.plan),F=JSON.parse(T.control_peer),B=JSON.parse(T.bootstrap_peer),C=JSON.parse(T.canonical_control_api);
 eq("whole current control peer closed",F.status,"CLOSED_CURRENT_FROZEN_WHOLE_CONTROL_API_AND_PUBLISHER_UNCHANGED");
 eq("whole current control peer findings",F.counts.open_findings,0);
 eq("bounded current bootstrap peer closed",B.status,"CLOSED_UNCHANGED_BOUNDED_WORKFLOW_BOOTSTRAP_AND_FIVE_FIELD_FREEZE");
 eq("bounded current bootstrap findings",B.counts.findings,0);
 for(const k of ["controller","authority","workflow"]){eq("whole control peer frozen "+k,F.subject.frozen[k],P.frozen[k]);eq("bounded peer frozen "+k,B.subject.frozen[k],P.frozen[k]);eq("canonical API frozen "+k,C.artifacts[k],P.frozen[k]);}
 for(const k of ["manifest","selection","interface"]){eq("whole peer plan "+k,F.subject[k],P[k]);}
 eq("whole peer exact freeze",F.subject.freeze,H.textPin(T.freeze));eq("bounded peer exact freeze",B.subject.freeze_inverse,H.textPin(T.freeze));eq("canonical API exact freeze",C.root_freeze.complete,H.textPin(T.freeze));
 eq("whole peer canonical API",F.subject.API,H.textPin(T.canonical_control_api));eq("bounded peer canonical API",B.subject.frozen_api,H.textPin(T.canonical_control_api));
 eq("whole peer bounded peer",F.reused_peers.bounded_current34_bootstrap_freeze,H.textPin(T.bootstrap_peer));
 eq("canonical API current count contract",C.counts,P.counts);
 for(const [key,val]of Object.entries({selected_sources:19,source_bytes:216161,driver_bytes:92556,complete_imported_types:75,ordered_audits:60,prior_objects:54,prior_object_bytes:37465576,excluded_source_ids:955}))eq("whole peer current scope "+key,F.counts[key],val);
 eq("whole control subject amendments",F.subject_amendments,[]);
 return{schema:"P196_SEMANTIC_OBSERVER34_FINAL_CONTROL_BINDINGS_V1",comparisons:checks.length,findings:checks.filter(x=>!x.pass),checks};
}
function checkObserver34CompletePeer(T,H) {
 const a=checkObserver34Peer(T,H),b=checkObserver34ReleaseBindings(T,H);
 return{...a,comparisons:a.comparisons+b.comparisons,findings:a.findings.concat(b.findings),checks:a.checks.concat(b.checks),parts:[{name:"core",comparisons:a.comparisons,findings:a.findings.length},{name:"final_control_bindings",comparisons:b.comparisons,findings:b.findings.length}]};
}
