function reviewOneRootFiniteAPIs(input,H){
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),checks=[],records=[];
 function ck(id,ok){checks.push({id,pass:!!ok});if(!ok)throw Error("API check failed: "+id);}
 for(const r of input.records){
  const s=input.sources[r.source.git_blob];ck("source-pin:"+r.module+"."+r.name,!!s&&eq(H.pin(s.text),r.source));
  ck("whole-declaration-substring:"+r.module+"."+r.name,s.text.split(r.full).length===2);
  ck("full-pin:"+r.name,eq(H.pin(r.full),r.full_pin));ck("type-pin:"+r.name,eq(H.pin(r.type),r.type_pin));ck("body-pin:"+r.name,r.body===null?(r.kind==="inductive"&&r.body_pin===null&&r.full===r.type):eq(H.pin(r.body),r.body_pin));
  const canonical=input.graph.original_records.concat(input.graph.source_records).find(n=>(n.source?.sha256??n.record?.source?.sha256??n.record?.source_sha256)===r.source.sha256);
  ck("canonical-source-module:"+r.name,!!canonical);
  records.push({...r,module:canonical.module,...(r.module===canonical.module?{}:{retained_descriptor_module_alias:r.module})});
 }
 const get=n=>records.find(r=>r.name===n);
 ck("entire-target-conjunction",input.guard.includes("((Terminal22N12OneCoefficientRestriction.restrictionGuard s q &&")&&input.guard.endsWith("else true))"));
 ck("phase53-pair-keeps-third-coordinate",input.guard.includes("(q.getD 1 0,q.getD 2 0)")&&input.depth53===4);
 ck("profile-width-exact",get("profileWidth").body==="if s ≤ 48 then 4 else if s ≤ 52 then 3 else 2");
 ck("conditional-boundary-no-extra-origin",!input.guard.includes("TwelveFourteen")&&!input.guard.includes("branch"));
 ck("initial-claim-universal-two-bits",get("taggedStepClaim").full.includes("∀ c d : Fin 2"));
 ck("two-step-claim-universal-three-bits",get("twoStepClaim").full.includes("∀ c d e : Fin 2"));
 ck("step-model-contains-two-edges",get("twoStepClaim").full.includes("partialEdgeB s q r c.val=true")&&get("twoStepClaim").full.includes("partialEdgeB (s+1) r z d.val=true"));
 ck("both-compatibility-predicates",get("twoStepClaim").full.includes("ClockOneBoundaryCompatibility.boundaryCompatible")&&get("twoStepClaim").full.includes("ClockZeroThreeRowBoundaryCompatibility.boundaryCompatible"));
 ck("retained-base-guards",get("restrictionGuard").full.includes("q.take 7 = [14,13,6,4,6,5,2]")&&get("restrictionGuard").full.includes("q.getD 4 0 = 13")&&get("restrictionGuard").full.includes("q.take 4 ≠ [4,5,10,9]"));
 return{schema:"p196-one-root-finite34-complete-api-comparison-v1",status:"PASS_SOURCE_ONLY",checks,records,count:records.length,closed_generic_review:input.closed_generic_review,qualification:"Original sources and closed generic source peers are reused. No existing proof was recompiled or reevaluated."};
}
