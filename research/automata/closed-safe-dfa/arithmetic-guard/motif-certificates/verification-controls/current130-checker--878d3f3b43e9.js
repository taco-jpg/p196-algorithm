function checkSquareChainCurrent(I,H) {
 const checks=[], ck=(name,ok)=>checks.push({name,ok:!!ok});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const pinEq=(a,b)=>!!a&&!!b&&a.git_blob===b.git_blob&&a.bytes===b.bytes&&a.sha256===b.sha256;
 const rows=I.providers.providers, old=I.historical_providers.providers;
 ck("actual130 row count",rows.length===130&&I.providers.counts.providers===130);
 ck("current1036 exact cardinality",I.context.count===1036&&I.context.excluded_source_ids.length===1036&&new Set(I.context.excluded_source_ids).size===1036);
 ck("all 127 historical provider rows literal",eq(rows.slice(0,127),old));
 ck("Root ratification provider pin",pinEq(I.ratification.providers,I.pins.providers));
 ck("Root ratification context pin",pinEq(I.ratification.current1036,I.pins.context));
 ck("Root ratification held adoption pin",pinEq(I.ratification.held_adoption,I.pins.held_adoption));
 ck("Root ratification native12 adoption pin",pinEq(I.ratification.native12_adoption,I.pins.native12_adoption));
 ck("current table historical context pin",pinEq(I.providers.current1036,I.pins.context));
 ck("held adoption no source consumption",I.held_adoption.source_consumption_delta===0);
 ck("held adoption no source replay",I.held_adoption.source_recompilations===0&&I.held_adoption.provider_recompilations===0);
 ck("native12 two admissions",I.native12_adoption.source_and_type_admissions.length===2&&I.native12_adoption.provider_count_after_admission===129);
 ck("held one admission",I.held_adoption.source_and_type_admissions.length===1&&I.held_adoption.provider_count_after_admission===130);
 const base=rows.find(r=>r.module==="P196.OriginalMotifBaseSafety"), positive=rows.find(r=>r.module==="P196.OriginalMotifPositiveMass");
 ck("BaseSafety held original object retained",pinEq(base.object,I.base_readiness.subject.held_object));
 ck("BaseSafety exact compiled source retained",pinEq(base.source,I.base_API.subject.source));
 ck("BaseSafety corrected full driver retained",pinEq(base.driver,I.base_API.subject.driver));
 ck("BaseSafety 11 complete types and 4 fields",base.public_types===11&&base.structure_fields===4);
 ck("BaseSafety exact five ordered audits",base.ordered_source_audits.length===5&&eq(base.ordered_source_audits,base.ordered_type_audits));
 ck("BaseSafety no recompilation",base.source_recompilations===0&&base.provider_recompilations===0&&base.source_consumption_delta===0);
 ck("PositiveMass exact source",pinEq(positive.source,I.positive_API.subject.source));
 ck("PositiveMass exact driver",pinEq(positive.driver,I.positive_API.subject.driver));
 ck("PositiveMass one full type",positive.public_types===1);
 const joins=[];
 for(const lane of I.lanes) {
   const bindings=[];let qualified=0,pending=0;
   const own=lane.API.subject;
   if(lane.peer){
     ck(lane.closure.root+" current API source",pinEq(own.source,lane.peer.subject.source));
     ck(lane.closure.root+" current API driver",pinEq(own.driver,lane.peer.subject.driver));
     ck(lane.closure.root+" exact peer API",pinEq(lane.API_pin,lane.peer.subject.API));
   }
   ck(lane.closure.root+" remains absent from consumed IDs",!I.context.excluded_source_ids.includes(own.source.git_blob));
   for(const node of lane.closure.nodes) {
     const idx=rows.findIndex(r=>r.module===node.module);
     if(idx>=0){
       const p=rows[idx];qualified++;
       ck(lane.closure.root+" "+node.module+" current source identity",pinEq(node.source,p.source));
       ck(lane.closure.root+" "+node.module+" unchanged historical object",!node.object||pinEq(node.object,p.object));
       bindings.push({module:node.module,source:node.source,object:p.object,status:"QUALIFIED_ACTUAL130_EXACT_SOURCE_AND_OBJECT",qualification:{document:I.pins.providers,path:["providers",idx]}});
     }else {
       const supplier=I.lanes.find(l=>l.closure.root===node.module);
       ck(lane.closure.root+" "+node.module+" complete pending API",!!supplier&&pinEq(node.source,supplier.API.subject.source));
       ck(lane.closure.root+" "+node.module+" no invented object",node.object==null);
       ck(lane.closure.root+" "+node.module+" fresh source identity",!I.context.excluded_source_ids.includes(node.source.git_blob));
       if(node.module!==lane.closure.root)pending++;
       bindings.push({module:node.module,source:node.source,object:null,status:node.module===lane.closure.root?"OWN_SOURCE_ONLY_NATIVE_PENDING":"PEER_CLOSED_SOURCE_AND_IMPORTED_TYPE_NATIVE_PENDING",driver:supplier.API.subject.driver,API:supplier.API_pin,peer:supplier.peer_pin||null,peer_binding:supplier.peer_pin?{source:["subject","source"],driver:["subject","driver"],API:["subject","API"]}:null});
     }
   }
   const expected=lane.expected;
   ck(lane.closure.root+" qualified count",qualified===expected.qualified);
   ck(lane.closure.root+" pending parent count",pending===expected.pending);
   ck(lane.closure.root+" complete module count",bindings.length===qualified+pending+1);
   joins.push({module:lane.closure.root,subject:{source:own.source,driver:own.driver,API:lane.API_pin},historical_closure:lane.closure_pin,current_nodes:bindings,counts:{modules:bindings.length,qualified_parents:qualified,pending_parents:pending,own_pending:1}});
 }
 return {schema:"P196_SQUARE_CHAIN_ACTUAL130_ADDITIVE_CHECKS_V1",status:checks.every(x=>x.ok)?"PASS":"FAIL",checks,joins,counts:{comparisons:checks.length,passed:checks.filter(x=>x.ok).length,findings:checks.filter(x=>!x.ok).length},execution:{native_invocations:0,source_compiler_invocations:0,provider_recompilations:0,original_endpoint_requests:0,ref_mutations:0}};
}