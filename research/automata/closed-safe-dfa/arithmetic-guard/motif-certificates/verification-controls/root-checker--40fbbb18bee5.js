function checkNative17AdopterFinal(d,H){
 const checks=[],findings=[];const ck=(label,ok)=>{checks.push({label,matched:!!ok});if(!ok)findings.push(label);},eq=(l,a,b)=>ck(l,H.equal(a,b));
 const s=d.source.raw,b=d.bindings.data,w=d.inverse.data,o=d.oldSource.raw;
 for(const[k,v]of Object.entries(d.documents))eq("Whole saved input "+k,H.textPin(v.raw),v.pin);
 eq("Complete old source",w.before_utf8,o);eq("Complete new source",w.after_utf8,s);eq("Old source pin",w.before,d.oldSource.pin);eq("New source pin",w.after,d.source.pin);
 let f=o;for(const e of w.ordered_edits){eq("Forward span "+checks.length,f.slice(e.at_utf16,e.at_utf16+e.before.length),e.before);f=f.slice(0,e.at_utf16)+e.after+f.slice(e.at_utf16+e.before.length);}eq("Whole forward",f,s);
 let r=s;for(const e of [...w.ordered_edits].reverse()){eq("Reverse span "+checks.length,r.slice(e.at_utf16,e.at_utf16+e.after.length),e.after);r=r.slice(0,e.at_utf16)+e.before+r.slice(e.at_utf16+e.after.length);}eq("Whole reverse",r,o);
 eq("Hash and UTF8 helpers literal",s.slice(0,s.indexOf("const NATIVE17_ADOPTION_BINDINGS=")),o.slice(0,o.indexOf("const NATIVE16_ADOPTION_BINDINGS=")));
 ck("Binding literal exact",s.includes("const NATIVE17_ADOPTION_BINDINGS="+JSON.stringify(b)+";"));
 const block=(t,a,z)=>{const i=t.indexOf(a),j=t.indexOf(z,i);if(i<0||j<0)throw Error("Missing closed block");return t.slice(i,j);};
 eq("Current member-byte matching loop literal",block(s,"  const members=new Map()","  const targets=plan.targets"),block(o,"  const members=new Map()","  const targets=plan.targets"));
 eq("Disposition and full-type candidate gates literal except exact baseline count",block(s,"  const targets=plan.targets","  const totalProviders=").replaceAll("143","140"),block(o,"  const targets=plan.targets","  const totalProviders="));
 eq("Complete selected-source evidence mapping literal",block(s,"  const selectedEvidence=","  const origin=copy(B.origin)"),block(o,"  const selectedEvidence=","  const origin=copy(B.origin)"));
 eq("New plan binding",b.plan,d.plan.pin);eq("New source binding",b.observer,d.observer.pin);eq("Literal143 baseline",b.prior_providers,d.providers.pin);eq("Literal1053 consumption",b.prior_consumption,d.current.pin);eq("Prior complete Native16 adoption",b.prior_adoption,d.adoption.pin);
 eq("Prior Native16 exact execution accounting",b.prior_native16_observer_execution,d.adoption.data.observer_execution);eq("Exact prior error history",b.prior_native16_observer_history.error_history,d.errorHistory.pin);
 eq("Current observer peer exact",b.observer_peer,d.observerPeer.pin);eq("Current observer peer status",d.observerPeer.data.status,"CLOSED_CURRENT_BYTE_OBSERVER");eq("Current observer peer source",d.observerPeer.data.source,b.observer);eq("Current observer peer plan",d.observerPeer.data.plan,b.plan);eq("Current observer peer findings",d.observerPeer.data.findings,[]);eq("Current actual invocation accounting",b.observer_execution,{actual_observer_invocations:1,complete_results:1,original_job_log_requests:1});
 
 for(const[k,name]of [["observation","observation"],["observer_input","observerInput"],["member_readback","readback"],["custody","custody"],["physical_stage_readback","physicalReadback"]])eq("Exact actual evidence "+k,b.actual_evidence[k],d[name].pin);
 const obs=d.observation.data,inp=d.observerInput.data,rb=d.readback.data,native={},refs={};
 for(const[k,w]of Object.entries(inp.documents)){eq("Whole current document "+k,H.textPin(w.raw),w.pin);native[k]=JSON.parse(w.raw);refs[k]=w.pin;}
 eq("All actual observation refs",obs.documents,refs);eq("Observed input schema",inp.schema,"P196_FINITE196_NATIVE17_OBSERVER_INPUT_V1");
 eq("Actual observation schema",obs.schema,"P196_FINITE196_NATIVE17_OBSERVATION_V1");eq("Complete partition",obs.status,"VERIFIED_COMPLETE_PARTITION_WITH_ADMISSION_CANDIDATES");eq("Actual findings",obs.findings,[]);eq("Actual750 checks",obs.comparisons,750);ck("All actual checks passed",obs.checks.length===750&&obs.checks.every(x=>x.pass===true));
 eq("Actual reviewed plan",obs.plan,b.plan);eq("Actual run/job/head",[obs.run_id,obs.job_id,obs.head],[b.origin.run_id,b.origin.job_id,b.origin.head]);eq("Six explicit source dispositions",obs.source_dispositions.length,6);
 eq("Actual candidates/types/audits",[obs.admitted_source_count,obs.admitted_full_types,obs.admitted_ordered_audits],[2,8,6]);eq("Candidate indices",obs.admitted_candidates.map(x=>x.index),[0,1]);eq("Rejected indices",obs.source_dispositions.filter(x=>x.status==="SOURCE_REJECTED").map(x=>x.index),[2,3,4]);eq("Uninvoked index",obs.source_dispositions.filter(x=>x.status==="EXPLICIT_UNINVOKED").map(x=>x.index),[5]);eq("Actual entered count",obs.source_dispositions.filter(x=>x.consumed).length,5);
 eq("Root exact FULL readback schema",rb.schema,"P196_FINITE196_NATIVE17_FULL_CURRENT_MEMBER_READBACK_V1");eq("Root readback status",rb.status,"ALL_CURRENT_MEMBER_BYTES_HASH_MATCH");ck("Helper exact FULL readback schema",s.includes('"P196_FINITE196_NATIVE17_FULL_CURRENT_MEMBER_READBACK_V1"'));
 eq("Readback counts",[rb.files.length,rb.member_count,rb.unique_blob_count,rb.total_bytes],[58,58,51,1045140]);eq("Inventory counts",[native.inventory.files.length,native.inventory.file_count,native.inventory.unique_blob_count,native.inventory.total_bytes],[58,58,51,1045140]);

 eq("Root custody pin",refs.custody,b.actual_evidence.custody);eq("Inventory pin",rb.inventory,refs.inventory);eq("Custody readback",native.custody.member_readback,d.readback.pin);eq("Physical commit",b.actual_evidence.physical_commit,rb.physical_checkpoint);eq("Raw preserved tree",b.actual_evidence.raw_tree,native.inventory.raw_tree);eq("Physical stage hash",rb.physical_stage_readback,d.physicalReadback.pin);eq("Physical stage commit",d.physicalReadback.data.commit,rb.physical_checkpoint);eq("Physical stage matched",d.physicalReadback.data.mismatches,0);
 const mm=new Map(native.inventory.files.map(x=>[x.path,x.pin]));for(const x of rb.files){eq("Exact actual member "+x.path,x.pin,mm.get(x.path));eq("Whole actual member status "+x.path,x.status,"WHOLE_CURRENT_BYTES_MATCH");}
 for(const st of obs.source_dispositions){eq("Actual frozen identity "+st.index,[st.module,st.source],[d.plan.data.targets[st.index].module,d.plan.data.targets[st.index].source]);eq("Actual source consumption "+st.index,st.consumed,mm.has("source_"+st.index+"/SOURCE_CONSUMED.json"));ck("Fresh before actual entry "+st.index,!d.current.data.excluded_source_ids.includes(st.source.git_blob));}
 eq("Native failure retained",native.result.native_exit_code,1);eq("Complete partition does not assert all-source success",obs.complete_batch,true);

 ck("Fail-closed Root peer gate",s.includes('require(pinOK(B.observer_peer),"final Root observer peer is bound")'));
 ck("Fail-closed actual pin gate",s.includes('require(pinOK(B.actual_evidence[k]),"final actual evidence pin "+k)'));
 ck("Retain first143 full rows",s.includes('exact(providers.slice(0,143),prior.providers,"first143 complete rows remain literal")'));
 ck("Only consumed source IDs count",s.includes('exact(ids.length,1053+consumed.length,"only actually consumed fresh identities added")'));
 ck("Actual source+type candidates only",s.includes('exact(candidates.map(c=>c.index),passStates.map(s=>s.index),"only exact full-PASS states admitted")'));
 ck("Rejected sorryAx is never qualified",s.includes('!r.axioms.includes("sorryAx")'));
 ck("Current result accounting separate from prior16",s.includes("prior_native16_observer_error_history:D.prior_observer_error_history.pin"));
 ck("Syntax only",(()=>{try{new Function(s);return true;}catch{return false;}})());
 return{schema:"P196_FINITE196_NATIVE17_ADOPTER_FINAL_STATIC_CHECKS_V1",status:findings.length?"STATIC_FINDINGS":"ALL_STATIC_COMPARISONS_PASS_ACTUAL_BOUND",comparisons:checks.length,findings,checks,actual_adopter_invocations:0,actual_observer_invocations:0,native_invocations:0,synthetic_replays:0};
}

function reviewNative17AdopterRoot(d,I,oldPeer,H){
 const base=checkNative17AdopterFinal(d,H),checks=base.checks.slice(),findings=base.findings.slice();
 const ck=(label,ok)=>{checks.push({label,matched:!!ok});if(!ok)findings.push(label);};const eq=(l,a,b)=>ck(l,H.equal(a,b));
 const V=d.inverse.data,src=d.source.raw,B=d.bindings.data;
 eq("reused prior independently closed helper",V.before,oldPeer.helper);
 ck("prior helper peer closed",oldPeer.status==="CLOSED_DATA_ONLY_ADOPTER_FOR_EXACT_ACTUAL_OBSERVATION"&&oldPeer.findings.length===0);
 eq("eighty complete derivation edits",V.ordered_edits.length,80);
 const swaps={"NATIVE16":"NATIVE17","native16":"native17","Native16":"Native17","140":"143","1048":"1053","77433688":"79250792","actual138":"actual140","native15_adoption":"native16_adoption","Native15":"Native16"};
 for(let i=1;i<=73;i++)eq("approved identity substitution "+i,V.ordered_edits[i].after,swaps[V.ordered_edits[i].before]);
 eq("final binding substitution",V.ordered_edits[78].after,JSON.stringify(B));
 eq("readback literal only",V.ordered_edits[79].after,'"P196_FINITE196_NATIVE17_FULL_CURRENT_MEMBER_READBACK_V1"');
 eq("interface helper",I.subject.source,d.source.pin);eq("interface bindings",I.subject.bindings,d.bindings.pin);eq("interface inverse",I.subject.whole_inverse,d.inverse.pin);
 eq("interface current accounting",I.current_native17_execution,B.observer_execution);
 eq("interface exact actual evidence",I.actual_evidence,B.actual_evidence);
 ck("pure helper only",!/\b(?:fetch|import|process|tools|eval)\s*\(|\b(?:globalThis|XMLHttpRequest|WebSocket|setTimeout)\b/.test(src));
 const names={plan:"plan",prior_providers:"providers",prior_consumption:"current",prior_adoption:"adoption",observation:"observation",observer_input:"observerInput",member_readback:"readback",prior_observer_error_history:"errorHistory"};
 eq("exact eight input names",Object.keys(I.input.documents).sort(),Object.keys(names).sort());
 for(const [name,key]of Object.entries(names))eq("exact Root input pin "+name,I.input.documents[name],d[key].pin);
 eq("literal prior provider count",d.providers.data.providers.length,143);eq("literal prior consumed count",d.current.data.count,1053);
 return{schema:"P196_FINITE196_NATIVE17_ROOT_ADOPTER_CHECKS_V1",comparisons:checks.length,checks,findings};
}