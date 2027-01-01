function checkGrowthMeasuredDelta(i,H){
 const out=[];const ck=(name,ok)=>out.push({name,pass:!!ok});
 const eq=(a,b)=>H.canonical(a)===H.canonical(b);const id=p=>({git_blob:p.git_blob,bytes:p.bytes,sha256:p.sha256});
 const before=i.parent_source.raw,after=i.source.raw,a=i.prior_api,inv=i.inverse;
 for(const key of ["parent_source","source","driver","original_stdout","original_receipt","prior_api_file","prior_peer_file","adoption_file","context_file"])ck("immutable "+key,eq(H.textPin(i[key].raw),id(i[key].pin)));
 ck("whole before literal",inv.whole_before===before);ck("whole after literal",inv.whole_after===after);
 ck("original source identity",eq(id(inv.original_source),id(i.parent_source.pin)));ck("current source identity",eq(id(inv.new_source),id(i.source.pin)));
 ck("exactly two measured lines",inv.changes.length===2);
 const expected=[
  {before:"  · simp only [centerWord, if_pos he, List.length_nil, he]",after:"  · simp [centerWord, he]"},
  {before:"    simp only [centerWord, if_neg he, List.length_cons, List.length_nil, ho]",after:"    simp [centerWord, ho]"}];
 ck("exact line deltas",eq(inv.changes,expected));let s=before;
 for(let j=0;j<inv.changes.length;j++){const r=inv.changes[j];ck("forward unique "+j,s.split(r.before).length===2);s=s.replace(r.before,r.after);}
 ck("whole forward equality",s===after);
 for(let j=inv.changes.length-1;j>=0;j--){const r=inv.changes[j];ck("reverse unique "+j,s.split(r.after).length===2);s=s.replace(r.after,r.before);}
 ck("whole reverse equality",s===before);
 ck("prior API source full text",a.subject.full_source===before);ck("prior API source pin",eq(id(a.subject.source),id(i.parent_source.pin)));
 ck("15 prior declarations",a.own_declarations.length===15);
 let publicCount=0,unchangedBodies=0;
 for(const d of a.own_declarations){
  ck(d.name+" original exact extent",before.slice(d.source_start_utf16,d.source_end_utf16)===d.full_declaration);
  ck(d.name+" unchanged complete header",after.includes(d.full_header));ck(d.name+" header identity",eq(H.textPin(d.full_header),id(d.header_identity)));
  if(d.visibility==="public")publicCount++;
  if(d.name!=="center_length"){ck(d.name+" entire body unchanged",after.includes(d.full_declaration));unchangedBodies++;}
  else{let want=d.full_declaration;for(const r of expected)want=want.replace(r.before,r.after);ck("center_length exact repaired body",after.includes(want));}
 }
 ck("13 public declarations",publicCount===13);ck("14 other full declarations",unchangedBodies===14);
 ck("unchanged lexical scope",before.slice(0,before.indexOf("def profileGrowth"))===after.slice(0,after.indexOf("def profileGrowth")));
 ck("current declaration names/order",eq([...after.matchAll(/^(?:private )?(?:noncomputable )?(?:def|theorem) ([^\s(:]+)/gm)].map(m=>m[1]),a.own_declarations.map(d=>d.name)));
 const drv=i.driver.raw;ck("whole driver literal",drv===a.complete_public_type_driver.full_source);ck("driver pin literal",eq(id(i.driver.pin),id(a.complete_public_type_driver.source)));
 ck("13 full driver types",a.complete_public_type_driver.types.length===13);
 for(const t of a.complete_public_type_driver.types){
  ck(t.name+" exact imported example",drv.slice(t.driver_start_utf16,t.driver_end_utf16)===t.imported_example);
  ck(t.name+" full type retained",t.imported_example.includes(t.full_type));
  ck(t.name+" imported example identity",eq(H.textPin(t.imported_example),id(t.imported_example_identity)));
 }
 const labels=x=>[...x.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]);
 ck("11 source audits",labels(after).length===11);ck("source audits literal",eq(labels(after),labels(before)));ck("11 driver audits",labels(drv).length===11);
 ck("source/driver audit name join",eq(labels(drv),labels(after).map(n=>a.subject.namespace+"."+n)));
 const c=a.direct_defining_contracts.project_contracts.find(c=>c.qualified_name==="N152CarrySeparation.CarrySwitchPhysicalSeeds.centerWord");
 ck("centerWord exact actual definition",c.full_declaration==="def centerWord (q : Nat → Nat) (L : Nat) : List Nat :=\n  if L % 2 = 0 then [] else [q (L / 2)]");
 ck("original reject retained",i.receipt.status==="REJECTED"&&i.receipt.exit_code===1&&i.receipt.adoptable_object===false);
 ck("original source entered once",i.receipt.new_guard_source_compiler_invocations===1&&i.receipt.original_invocations===1);
 ck("receipt source identity",eq(id(i.receipt.source),id(i.parent_source.pin)));
 ck("receipt stdout bytes/hash",i.receipt.stdout.bytes===i.original_stdout.pin.bytes&&i.receipt.stdout.sha256===i.original_stdout.pin.sha256);
 ck("both measured branch errors",i.original_stdout.raw.includes(":56:2: error: unsolved goals")&&i.original_stdout.raw.includes(":57:2: error: unsolved goals"));
 ck("failed original axiom output retained",i.original_stdout.raw.includes("sorryAx"));
 ck("prior full peer scope",i.peer.status==="CLOSED_SOURCE_AND_COMPLETE_TYPE_REVIEW_NATIVE_PENDING"&&i.peer.comparisons===445);
 ck("prior peer exact old source",eq(id(i.peer.subject.source),id(i.parent_source.pin)));ck("prior peer exact unchanged driver",eq(id(i.peer.subject.driver),id(i.driver.pin)));
 ck("actual30 adoption two passes",i.adoption.source_and_type_admissions.length===2);
 ck("actual30 Growth reject exact",i.adoption.rejected_sources.some(r=>r.module===a.subject.module&&r.status==="REJECTED"&&r.source.git_blob===i.parent_source.pin.git_blob));
 ck("actual30 adopted source excludes rejected/new Growth",!i.adoption.source_and_type_admissions.some(r=>r.source.git_blob===i.source.pin.git_blob||r.source.git_blob===i.parent_source.pin.git_blob));
 ck("945 current exclusions",i.context.count===945&&i.context.excluded_source_ids.length===945);
 ck("rejected Growth remains excluded",i.context.excluded_source_ids.includes(i.parent_source.pin.git_blob));ck("fresh Growth remains unconsumed",!i.context.excluded_source_ids.includes(i.source.pin.git_blob));
 return {schema:"P196_GROWTH_GUARD31_MEASURED_DELTA_PEER_CHECKS_V1",comparisons:out.length,findings:out.filter(x=>!x.pass),checks:out,execution:{lean:0,provider:0,imported_type:0,observer:0,original_endpoint:0,refs:0}};
}