function checkObserver30Core(d,H){
 const checks=[];const ck=(label,ok)=>checks.push({label,ok:!!ok}),eq=(label,a,b)=>ck(label,H.equal(a,b));
 const p3=p=>Object.fromEntries(["git_blob","bytes","sha256"].map(k=>[k,p[k]]));
 const P=d.plan,Q=d.parentPlan,m=d.manifest,I=d.inverse;
 eq("observer parent full text",I.complete_before_utf8,d.parentSource.raw);eq("observer current full text",I.complete_after_utf8,d.source.raw);
 eq("observer parent identity",H.textPin(I.complete_before_utf8),I.before);eq("observer current identity",H.textPin(I.complete_after_utf8),I.after);
 eq("exact ten current regions",I.edits.length,10);
 let f=I.complete_before_utf8;for(let j=0;j<I.edits.length;j++){const e=I.edits[j];eq("forward stage span "+j,f.slice(e.start_utf16,e.start_utf16+e.before.length),e.before);f=f.slice(0,e.start_utf16)+e.after+f.slice(e.start_utf16+e.before.length);}
 eq("whole source forward",f,d.source.raw);
 let b=d.source.raw;for(let j=I.edits.length-1;j>=0;j--){const e=I.edits[j];eq("reverse stage span "+j,b.slice(e.start_utf16,e.start_utf16+e.after.length),e.after);b=b.slice(0,e.start_utf16)+e.before+b.slice(e.start_utf16+e.after.length);}
 eq("whole source reverse",b,d.parentSource.raw);
 const currentPin=JSON.stringify(d.planPin),oldPin=JSON.stringify(d.parentPlanPin);
 const substitutions=[
 ["Public observer name","async function observeOriginalGuard29(","async function observeOriginalGuard30("],
 ["Immutable current plan",oldPin,currentPin],
 ["Report schema","P196_GUARD29_RESULT_OBSERVER_REPORT_V1","P196_GUARD30_RESULT_OBSERVER_REPORT_V1"],
 ["Input schema","P196_GUARD29_ORIGINAL_RESULT_INPUT_V1","P196_GUARD30_ORIGINAL_RESULT_INPUT_V1"],
 ["Current output root","/p196-original-guard29-","/p196-original-guard30-"],
 ["Fresh source origin","ORIGINAL_GUARD29_SOURCE_BUILD","ORIGINAL_GUARD30_SOURCE_BUILD"],
 ["Batch schema","P196_ORIGINAL_GUARD29_COMPLETE_BATCH_V1","P196_ORIGINAL_GUARD30_COMPLETE_BATCH_V1"],
 ["Cache schema","P196_ORIGINAL_GUARD29_FRESH_CACHE_V1","P196_ORIGINAL_GUARD30_FRESH_CACHE_V1"]
 ];
 for(let j=0;j<8;j++)eq("exact permitted literal substitution "+j,[I.edits[j].label,I.edits[j].before,I.edits[j].after],substitutions[j]);
 let normalized=d.source.raw;for(const e of [...I.edits.slice(8)].reverse()){eq("unique added boundary "+e.label,normalized.split(e.after).length-1,1);normalized=normalized.replace(e.after,e.before);}
 for(const [,old,current]of [...substitutions].reverse())normalized=normalized.replace(current,old);
 eq("all inherited observer bytes literal after exact ten replacements",normalized,d.parentSource.raw);
 const head=s=>s.slice(0,s.indexOf("async function observeOriginalGuard"));
 eq("all hash/UTF8 helpers literal",head(d.source.raw),head(d.parentSource.raw));
 const pStart=' const rt=await json("RUNTIME.json",null,false);',pEnd=' const failure=await json("CONTROLLER_FAILURE.json",null,false)';
 const section=(s,a,b)=>s.slice(s.indexOf(a),s.indexOf(b));
 ck("provider reader boundaries exist",d.source.raw.includes(pStart)&&d.source.raw.includes(pEnd));
 eq("entire47-provider runtime/copy reader region literal",section(d.source.raw,pStart,pEnd),section(d.parentSource.raw,pStart,pEnd));
 const loopStart=' const failure=await json("CONTROLLER_FAILURE.json",null,false)';
 const sourceTail=d.source.raw.slice(d.source.raw.indexOf(loopStart));
 const oldTail=d.parentSource.raw.slice(d.parentSource.raw.indexOf(loopStart));
 let tailExpected=oldTail.replace("/p196-original-guard29-","/p196-original-guard30-").replace("ORIGINAL_GUARD29_SOURCE_BUILD","ORIGINAL_GUARD30_SOURCE_BUILD").replace("P196_ORIGINAL_GUARD29_COMPLETE_BATCH_V1","P196_ORIGINAL_GUARD30_COMPLETE_BATCH_V1").replace("P196_ORIGINAL_GUARD29_FRESH_CACHE_V1","P196_ORIGINAL_GUARD30_FRESH_CACHE_V1").replace(I.edits[9].before,I.edits[9].after);
 eq("whole source/type/disposition suffix only labels and snapshot equality",sourceTail,tailExpected);
 eq("current immutable plan pin literal",d.source.raw.match(/const pp=(\{[^\n]+\});/)[1],currentPin);
 eq("expected plan remains non-evidence",P.status,"EXACT_FROZEN_CONTROL_EXPECTATIONS_NOT_LIVE_EVIDENCE");
 eq("parent observer reference",P.parent_observer,d.parentSource.pin);eq("parent plan reference",P.parent_plan,d.parentPlanPin);
 eq("expected plan schema",P.schema,Q.schema.replace("GUARD29","GUARD30"));
 eq("task",P.task,m.task);eq("checkpoint",P.checkpoint_root,m.checkpoint_root);eq("workflow path",P.workflow_path,m.workflow_path);eq("activation path",P.activation_path,m.activation_path);
 eq("manifest",P.manifest,d.manifestPin);eq("selection",P.selection,d.selectionPin);eq("current interface",P.interface,d.interfacePin);
 for(const k of ["controller","authority","workflow"])eq("frozen current "+k,P.frozen[k],d.frozen[k]);
 eq("closed current control peer",P.current_control_review.review,d.controlPeer);
 eq("current control freeze inverse",P.current_control_review.freeze_inverse,d.freezePin);
 eq("current counts",P.counts,m.counts);
 const changed=new Set(["schema","task","checkpoint_root","workflow_path","activation_path","frozen","manifest","selection","interface","parent_observer","parent_plan","counts","targets","omission_inventory_schema","qualification","current_control_review","guard29_consumption_snapshot","current_consumption_context","prior_guard29_qualification","current_inputs_verified"]);
 for(const key of Object.keys(Q))if(!changed.has(key))eq("literal prior plan field "+key,P[key],Q[key]);
 eq("unchanged47 provider rows",P.providers,Q.providers);eq("same38 omission contract",P.omission_contract,Q.omission_contract);
 eq("Foundation saved carrier/raw relationship",P.foundation_relation,Q.foundation_relation);eq("same Foundation carrier",P.foundation_carrier,Q.foundation_carrier);
 eq("same original scopes",P.prior_scope,Q.prior_scope);
 eq("fourteen target count",P.targets.length,14);eq("thirteen full target rows literal",P.targets.slice(1),Q.targets.slice(1));
 for(let j=0;j<14;j++){const t=P.targets[j],r=m.build_order[j];
  eq("selected index "+j,t.index,j);eq("selected module "+j,t.module,r.module);eq("selected source "+j,t.source,r.source);
  eq("selected imported driver "+j,t.driver,r.public_type_audit);eq("selected imports "+j,t.imports,r.imports);
  eq("selected audits "+j,t.ordered_audits,r.audits);eq("selected literal audits "+j,t.literal_ordered_audits,r.literal_ordered_audits);
  const digest=H.textPin(H.canonical(r));eq("whole target digest "+j,t.whole_target_digest,{sha256:digest.sha256,bytes:digest.bytes});
  eq("source path "+j,t.source_path,"source_"+j+"/SOURCE.lean.txt");eq("type folder "+j,t.type_folder,"source_"+j+"_public_types");
 }
 eq("new source0 full API",P.targets[0].source_api,m.build_order[0].author_api);eq("new source0 closed peer",P.targets[0].closed_source_peer,m.build_order[0].independent_peer);
 eq("source bytes200404",P.targets.reduce((n,t)=>n+t.source.bytes,0),200404);
 eq("same82 public types",P.targets.reduce((n,t)=>n+t.driver.public_type_count,0),82);eq("same65 audits",P.targets.reduce((n,t)=>n+t.ordered_audits.length,0),65);
 eq("exact latest29 snapshot",P.guard29_consumption_snapshot,m.guard29_consumption_snapshot);
 eq("exact941 context pin",P.current_consumption_context,m.current_consumption_context);
 const pq=P.prior_guard29_qualification,ad=d.actual29Adoption,cx=d.context;
 eq("closed prior29 adoption pin",pq.adoption,P.guard29_consumption_snapshot.adoption);eq("closed prior29 observation pin",pq.observation,P.guard29_consumption_snapshot.observation);
 eq("closed prior29 context",pq.context,P.current_consumption_context);eq("prior940 pin",pq.prior_context,cx.prior_context);
 eq("prior29 zero admission status",pq.status,ad.status);eq("prior29 empty admissions",pq.source_and_type_admissions,ad.source_and_type_admissions);
 eq("prior29 exact entered source",pq.consumed,ad.consumed);eq("prior29 exact13 uninvoked",pq.uninvoked,ad.uninvoked);
 eq("prior29 count transition",[pq.previous_excluded_count,pq.entered_count,pq.current_excluded_count],[940,1,941]);
 eq("prior29 unchanged47 pool",[pq.provider_count_before,pq.provider_count_after,pq.original_pool_unchanged,pq.separate_affine_providers_unchanged],[47,47,42,5]);
 eq("saved base38 retained",P.providers.length,38);eq("no current29 provider created",P.providers.length+["adopted_guard25","adopted_guard26","adopted_guard27","adopted_guard28"].filter(k=>!!P[k].provider).length+P.saved_affine.providers.length,47);
 eq("input verification path",P.current_inputs_verified.path,"INPUTS_VERIFIED.json");eq("input verification status",P.current_inputs_verified.status,"EXACT_FIXED47_FOURTEEN_SOURCE_INPUTS_VERIFIED");
 eq("input verification941",P.current_inputs_verified.excluded_source_count,941);eq("no new prior29 type credit",P.current_inputs_verified.new_provider_or_type_credit,0);
 const v=d.currentValidate.raw,marker='save(OUT/"INPUTS_VERIFIED.json",',vTail=v.slice(v.indexOf(marker)+marker.length),vLiteral=vTail.slice(0,vTail.indexOf("})\n")+1);
 const actualExpected=JSON.parse(vLiteral.replace(/m\["([^"]+)"\]/g,(_,k)=>JSON.stringify(m[k])));
 const marker2=' eq("Actual current input verification",iv,',sTail=d.source.raw.slice(d.source.raw.indexOf(marker2)+marker2.length),sLiteral=sTail.slice(0,sTail.indexOf("});")+1);
 const quoted=sLiteral.replace(/([,{]\s*)([A-Za-z_]\w*)\s*:/g,'$1"$2":');
 const observerExpected=JSON.parse(quoted.replace(/P\.current_inputs_verified\.status/g,JSON.stringify(P.current_inputs_verified.status)).replace(/P\.current_consumption_context/g,JSON.stringify(P.current_consumption_context)).replace(/P\.guard29_consumption_snapshot/g,JSON.stringify(P.guard29_consumption_snapshot)).replace(/\bm\.([A-Za-z_]\w*)/g,(_,k)=>JSON.stringify(m[k])));
 eq("exact39-field emitted verification object",observerExpected,actualExpected);eq("verification exact39 keys",Object.keys(observerExpected).length,39);
 for(const key of Object.keys(actualExpected))eq("current emitted verification "+key,observerExpected[key],actualExpected[key]);
 const inputEdit=I.edits[8],snapshotEdit=I.edits[9];
 ck("missing actual verification fails closed",inputEdit.after.includes('if(!iv)return done("MISSING_CURRENT_INPUT_VERIFICATION_NO_ADOPTION",false);'));
 ck("mismatched actual verification fails closed",inputEdit.after.includes('if(findings.length!==inputBefore)return done("CURRENT_INPUT_VERIFICATION_MISMATCH_NO_ADOPTION",false);'));
 ck("manifest941 pin actually compared",inputEdit.after.includes('m.current_consumption_context,P.current_consumption_context'));
 ck("authority941 pin actually compared",inputEdit.after.includes('authority.current_consumption_context,P.current_consumption_context'));
 ck("manifest prior29 snapshot compared",inputEdit.after.includes('m.guard29_consumption_snapshot,P.guard29_consumption_snapshot'));
 ck("authority prior29 snapshot compared",inputEdit.after.includes('authority.guard29_consumption_snapshot,P.guard29_consumption_snapshot'));
 ck("batch/cache29 snapshot compared",snapshotEdit.after.includes('record.guard29_consumption_snapshot,P.guard29_consumption_snapshot'));
 ck("new iv identifier not redeclared",!/\b(?:const|let|var)\b[^\n]*\biv\b/.test(d.parentSource.raw));
 ck("no adopted29 reader invented",!inputEdit.after.includes("ADOPTED_GUARD29")&&!snapshotEdit.after.includes("ADOPTED_GUARD29"));
 eq("omission current schema",P.omission_inventory_schema,"P196_GUARD30_ARTIFACT_RETAINED_CLOUD_OMISSION_INVENTORY_V1");
 eq("no expected native outcome fields added",P.unknown_live_fields,Q.unknown_live_fields);
 return {schema:"P196_GUARD30_OBSERVER_INDEPENDENT_CORE_CHECKS_V1",comparisons:checks.length,checks,findings:checks.filter(x=>!x.ok),subject_executions:0,original_endpoint_reads:0};
}
