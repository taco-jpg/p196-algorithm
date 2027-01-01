function checkGuard30Observer(I,H){
 const checks=[],findings=[],eq=(name,a,b)=>{const pass=H.equal(a,b);checks.push({name,pass});if(!pass)findings.push({name});},ok=(n,p)=>eq(n,!!p,true),P=I.plan,O=I.parent_plan,M=I.manifest;
 const dig=x=>{const p=H.textPin(H.canonical(x));return{sha256:p.sha256,bytes:p.bytes};};
 for(const [k,v] of Object.entries(I.raw))eq("Whole input "+k,H.textPin(v),I.pins[k]);
 eq("Frozen status",P.status,"EXACT_FROZEN_CONTROL_EXPECTATIONS_NOT_LIVE_EVIDENCE");
 ok("One plan binding",I.source.split(JSON.stringify(I.pins.plan)).length===2);
 eq("Inverse old",I.inverse.complete_before_utf8,I.parent_source);eq("Inverse new",I.inverse.complete_after_utf8,I.source);eq("Ten edits",I.inverse.edits.length,10);
 let f=I.parent_source;for(const e of I.inverse.edits){eq("Forward "+e.label,f.slice(e.start_utf16,e.start_utf16+e.before.length),e.before);f=f.slice(0,e.start_utf16)+e.after+f.slice(e.start_utf16+e.before.length);}eq("Whole forward",f,I.source);
 let r=I.source;for(const e of I.inverse.edits.slice().reverse()){eq("Reverse "+e.label,r.slice(e.start_utf16,e.start_utf16+e.after.length),e.after);r=r.slice(0,e.start_utf16)+e.before+r.slice(e.start_utf16+e.after.length);}eq("Whole reverse",r,I.parent_source);
 for(const k of ["providers","adopted_guard25","adopted_guard26","adopted_guard27","adopted_guard28","saved_affine","saved_affine_snapshot","prior_scope","restoration_output","limits","runtime","official_sdk_modules","prior_carrier_catalog","prior_catalogue_metadata","omission_contract"])eq("Literal inherited "+k,P[k],O[k]);
 const between=(s,a,b)=>s.slice(s.indexOf(a),s.indexOf(b,s.indexOf(a)));
 eq("All provider reader bodies literal",between(I.source," const restored=[],ready=new Set();"," for(const t of P.targets){"),between(I.parent_source," const restored=[],ready=new Set();"," for(const t of P.targets){"));
 for(const k of ["controller","authority","workflow"]){eq("Frozen "+k,P.frozen[k],I.pins[k]);eq("Closed control "+k,I.control_peer.subject[k],I.pins[k]);}
 eq("Current closed peer",P.current_control_review.review,I.pins.control_peer);eq("Current manifest",P.manifest,I.pins.manifest);eq("Current counts",P.counts,M.counts);
 for(let i=0;i<14;i++){const t=P.targets[i],m=M.build_order[i];eq("Source "+i,t.source,m.source);eq("Whole target "+i,t.whole_target_digest,dig(m));eq("Driver literal "+i,t.driver,O.targets[i].driver);eq("Audits literal "+i,t.ordered_audits,O.targets[i].ordered_audits);if(i)eq("Unchanged target "+i,t,O.targets[i]);}
 eq("Fresh source0",P.targets[0].source.git_blob,"f4b1596b17e2677983caaaed175a114ad6d71314");
 eq("Actual29 no admissions",I.adoption.source_and_type_admissions,[]);eq("Actual29 closed status",I.adoption.status,"VERIFIED_ORIGINAL_PARTITION_ZERO_NEW_ADMISSIONS");
 eq("Actual29 consumed prior source0",I.adoption.consumed[0].source,O.targets[0].source);eq("Current941",I.context.count,941);eq("Whole941 exclusions",I.context.excluded_source_ids.length,941);
 eq("Current context pin",P.current_consumption_context,I.pins.context);eq("Saved actual29 qualifier",P.prior_guard29_qualification.adoption,I.pins.adoption);
 eq("Latest29 snapshot",P.guard29_consumption_snapshot,M.guard29_consumption_snapshot);
 for(let i=0;i<14;i++){ok("Current unconsumed "+i,!I.context.excluded_source_ids.includes(P.targets[i].source.git_blob));if(i)eq("Prior explicit uninvoked "+i,I.adoption.uninvoked[i-1].source,P.targets[i].source);}
 const prefix='save(OUT/"INPUTS_VERIFIED.json",',start=I.controller.indexOf(prefix)+prefix.length,end=I.controller.indexOf(')\n    return m',start);
 const emitted=JSON.parse(I.controller.slice(start,end).replace(/m\["([^"]+)"\]/g,(_,key)=>JSON.stringify(M[key])));
 const marker='eq("Actual current input verification",iv,',a=I.source.indexOf(marker)+marker.length,b=I.source.indexOf(');\n if(findings.length!==inputBefore)',a);
 const expected=Function("m","P","return ("+I.source.slice(a,b)+");")(M,P);
 eq("Whole39-field emitted record",expected,emitted);eq("39 fields",Object.keys(emitted).length,39);
 ok("No invented adopted29 folder",!I.source.includes("adopted_guard29_evidence"));
 ok("Both final records join latest29",I.source.includes('eq(label+" exact latest29 zero-admission consumption",record.guard29_consumption_snapshot,P.guard29_consumption_snapshot);'));
 const apply=(v,rows,forward)=>{v=JSON.parse(JSON.stringify(v));for(const e of rows){let p=v;for(const k of e.path.slice(0,-1))p=p[k];const k=e.path.at(-1);if(forward?e.after_present:e.before_present)p[k]=JSON.parse(JSON.stringify(forward?e.after:e.before));else delete p[k];}return JSON.stringify(v,null,2)+"\n";};
 eq("Whole plan forward",apply(O,I.plan_inverse.changes,true),I.raw.plan);eq("Whole plan reverse",apply(P,I.plan_inverse.changes.slice().reverse(),false),I.raw.parent_plan);
 eq("Four focused cases",I.results.cases.length,4);for(const x of I.results.cases){ok("Focused "+x.name,x.pass);eq("Synthetic only "+x.name,x.actual_evidence_used,false);}
 return{schema:"P196_GUARD30_OBSERVER_AUTHOR_STATIC_CHECKS_V1",comparisons:checks.length,checks,findings,source:I.pins.source,plan:I.pins.plan,execution:{actual_observer:0,controller:0,source_provider_type:0,endpoint:0,ref:0}};
}
