function checkNative97CoreProjection(E,H){
 const rows=[],check=(id,pass,detail)=>rows.push({id,pass:!!pass,...(detail===undefined?{}:{detail})}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const canonical=x=>Array.isArray(x)?x.map(canonical):(x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canonical(x[k])])):x),objectEq=(a,b)=>eq(canonical(a),canonical(b));
 const P=E.projection,C=E.cone,byName=new Map(C.rows.map(r=>[r.module,r])),needed=new Set(),external=new Set(),missing=[];
 function visit(m){if(needed.has(m))return;const r=byName.get(m);if(!r){if(m==="Std")external.add(m);else missing.push(m);return;}needed.add(m);r.imports.forEach(visit);}
 P.targets.forEach(visit);
 check("closure.complete",missing.length===0);
 check("closure.exact_minimal",eq(P.dependency_order,C.dependency_order.filter(m=>needed.has(m))));
 check("closure.count",needed.size===47&&P.rows.length===47);
 check("closure.external",eq(P.external,[...external])&&eq(P.external,["Std"]));
 check("scope.exact",P.scope.subjects===2&&P.scope.original_dependencies===45&&P.scope.accepted191_dependencies===37&&P.scope.other_original_dependencies===8&&P.scope.total_modules===47&&P.scope.new_source_axiom_commands===4);
 check("subjects.order",eq(P.subjects.map(r=>r.module),P.targets));
 check("subjects.first_invocations",P.subjects.every(r=>r.status==="NOT_INVOKED"&&r.prior_status==="NOT_INVOKED"&&r.verification_kind==="CURRENT_SOURCE_FIRST_INVOCATION"));
 check("print.count",P.subjects.reduce((n,r)=>n+r.axiom_commands.length,0)===4);
 check("order.originals",eq(P.original_order,P.dependency_order.filter(m=>!P.targets.includes(m)))&&P.original_order.length===45);
 check("no.activation",P.ready===false&&P.activation===null&&P.controller===null&&P.workflow===null&&P.fixture_contract===null);
 check("limits.unchanged",eq(P.limits,E.guard.limits)&&eq(P.limits,E.small.limits));
 const oldFoundation=new Map();
 for(const base of [E.guard,E.small])for(const r of base.foundation_bundle.selected){
  if(oldFoundation.has(r.module))check("foundation.overlap."+r.module,eq(oldFoundation.get(r.module),r));else oldFoundation.set(r.module,r);
 }
 check("foundation.count",P.foundation_bundle.selected.length===37);
 for(const [key,v]of Object.entries(E.guard.foundation_bundle))if(key!=="selected")check("foundation.basis."+key,eq(P.foundation_bundle[key],v)&&eq(E.small.foundation_bundle[key],v));
 const ix=new Map(P.dependency_order.map((m,i)=>[m,i]));
 for(const r of P.rows){
  const old=byName.get(r.module);
  check("row.name."+r.module,!!old);
  check("imports.retained."+r.module,eq(r.imports,old.imports)&&eq(P.imports[r.module],old.imports));
  for(const dep of r.imports)check("order."+r.module+"."+dep,dep==="Std"||ix.has(dep)&&ix.get(dep)<ix.get(r.module));
  const baseImports=E.guard.imports[r.module]??E.small.imports[r.module];
  if(baseImports)check("imports.baseline."+r.module,eq(r.imports,baseImports));
  if(r.category==="FOUNDATION_ORIGINAL"){
   check("foundation.row."+r.module,eq(r.record,oldFoundation.get(r.module)));
   check("foundation.selected."+r.module,eq(r.record,P.foundation_bundle.selected.find(x=>x.module===r.module)));
  }else if(r.module!==E.carryName)check("row.retained."+r.module,eq(r,old));
  else check("carry.old_pending_preserved",eq(r.history.retained_pre_result_row,old));
 }
 const denied=[P.excluded_modules.failed_four_guard,...P.excluded_modules.unneeded_guard4_successes];
 for(const m of denied)check("excluded."+m,!needed.has(m)&&!P.original_order.includes(m)&&!P.targets.includes(m));
 check("only.two.pending",P.rows.filter(r=>r.category==="PENDING_SOURCE").length===2);
 check("other.originals.count",P.original_objects.length===8);
 for(const r of P.original_objects){
  if(r.module!==E.carryName){
   const old=byName.get(r.module).record;
   check("original.source."+r.module,eq(r.source,old.source));
   check("original.raw."+r.module,eq(r.object,old.object));
   check("original.qualification."+r.module,r.qualification===old.qualification);
   for(const[k,v]of Object.entries(old))check("original.preserved."+r.module+"."+k,eq(r[k],v));
  }
 }
 for(const s of P.subjects){
  const f=E.source_texts[s.module],ns=f.text.match(/^namespace (.+)$/m)[1];
  check("source.pin."+s.module,eq(H.pin(f.text),s.source)&&eq(s.source,byName.get(s.module).record.source));
  check("source.imports."+s.module,eq(f.text.split("\n").filter(x=>x.startsWith("import ")).map(x=>x.slice(7)),s.imports));
  check("source.namespace."+s.module,s.namespace===ns);
  check("source.prints."+s.module,eq([...f.text.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1].includes(".")?m[1]:ns+"."+m[1]),s.axiom_commands));
 }
 for(const m of [E.carryName,E.lateGuardName]){
  const f=E.source_texts[m];
  check("reference.pin."+m,objectEq(H.pin(f.text),byName.get(m).record.source));
  check("reference.imports."+m,eq(f.text.split("\n").filter(x=>x.startsWith("import ")).map(x=>x.slice(7)),P.imports[m]));
 }
 const carry=P.original_objects.find(r=>r.module===E.carryName),a=E.auth.successful_subjects.find(r=>r.module===E.carryName),l=E.locators.objects.find(r=>r.module===E.carryName),s=E.result.subjects.find(r=>r.module===E.carryName);
 check("carry.auth.source",objectEq(carry.source,a.source)&&objectEq(carry.source,s.source));
 check("carry.auth.raw",eq(carry.object,a.object)&&eq(carry.object,l.raw_object)&&eq(carry.object,s.object));
 check("carry.auth.execution",eq(carry.original_execution,a.execution)&&eq(a.execution,s.execution)&&a.execution.returncode===0);
 check("carry.auth.axioms",objectEq(carry.printed_axioms,a.printed_axioms)&&objectEq(a.printed_axioms,s.axioms)&&a.printed_axioms.length===8);
 check("carry.auth.status",carry.qualification==="OFFICIAL_COMPILE_AND_PRINTED_AXIOMS_PASS"&&s.status===carry.qualification&&E.auth.checks_passed===234);
 check("carry.compressed",eq(carry.transport.pin,l.compressed)&&eq(carry.transport.expected_raw_object,l.raw_object));
 check("carry.custody",carry.transport.retained_commit===E.custody.candidate&&carry.transport.retained_path===l.compressed_path);
 check("carry.readback",E.custody.compressed_objects.some(r=>r.module===E.carryName&&eq(r.compressed,l.compressed)&&r.committed_full_readback.commit===carry.transport.retained_commit));
 check("carry.raw.pending",carry.transport.bounded_decode_and_raw_identity_check_required_before_installation===true&&carry.raw_identity_verified===false&&carry.installed===false);
 check("carry.publication.pending",carry.transport.custody_status==="COMPLETE_COMMITTED_COMPRESSED_READBACK_PUBLICATION_PENDING");
 check("metadata.selected_carry_only",eq(E.carry_metadata.selected_modules,[E.carryName])&&E.carry_metadata.original_objects.length===1&&eq(E.carry_metadata.original_objects[0],carry));
 check("metadata.full_four_subjects",eq(E.carry_metadata.original_subjects,E.result.subjects)&&E.carry_metadata.original_subjects.length===4);
 check("metadata.failures_retained",eq(E.carry_metadata.failed_subjects,E.auth.failed_subjects)&&E.carry_metadata.failed_subjects.length===1);
 check("metadata.full_toolchain",eq(E.carry_metadata.original_toolchain,E.result.toolchain));
 check("metadata.full_auth",eq(E.carry_metadata.full_authentication,E.auth));
 check("metadata.full_locator",eq(E.carry_metadata.full_object_locators,E.locators));
 check("metadata.full_custody",eq(E.carry_metadata.full_custody_handoff,E.custody));
 return {schema:"p196-remaining97-core-projection-comparison-v1",status:rows.every(x=>x.pass)?"PASS":"FAIL",checks:rows.length,failed:rows.filter(x=>!x.pass).length,scope:P.scope,source_maths_reused:E.source_peer,operations:{native:0,lean:0,predicate:0,raw_object_read:0,original_endpoint:0,artifact_request:0,activation:0},rows};
}
