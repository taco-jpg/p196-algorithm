function reviewScopeSuccessor(oldInput,current,repair,baseUtility,H) {
 const clone=x=>JSON.parse(JSON.stringify(x)), same=(x,y)=>JSON.stringify(x)===JSON.stringify(y);
 const checks=[],check=(name,pass,detail)=>checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});
 const before="open ExceptionalPrefix PrefixWindow45 PrefixTreeMembership\n";
 const after="open ExceptionalPrefix PrefixWindow45 PrefixTreeMembership JointChargeSupport\n";
 const roles=[["subject","output"],["one","one_coefficient_actual"],["B31","corrected_B31"]];
 const inverse=[];
 for (const [role] of roles) {
  const old=oldInput[role],now=current[role];
  check("original full identity "+role,same(H.pin(old.text),old.pin));
  check("current full identity "+role,same(H.pin(now.text),now.pin));
  check("one original open target "+role,old.text.split(before).length===2);
  check("one current open target "+role,now.text.split(after).length===2);
  check("whole forward source "+role,old.text.replace(before,after)===now.text);
  check("whole inverse source "+role,now.text.replace(after,before)===old.text);
  check("all declaration and option bytes exact "+role,old.text.slice(old.text.indexOf("set_option"))===now.text.slice(now.text.indexOf("set_option")));
  check("exact import lists "+role,same([...old.text.matchAll(/^import (\S+)/gm)].map(m=>m[1]),[...now.text.matchAll(/^import (\S+)/gm)].map(m=>m[1])));
  check("exact axiom print commands "+role,same([...old.text.matchAll(/^#print axioms (\S+)/gm)].map(m=>m[1]),[...now.text.matchAll(/^#print axioms (\S+)/gm)].map(m=>m[1])));
  check("explicit defining namespace visible "+role,/^open .* JointChargeSupport$/m.test(now.text));
  const r=repair.value.repairs.find(r=>r.old.git_blob===old.pin.git_blob);
  check("exact root repair row "+role,!!r&&same(r.old,old.pin)&&same(r.current,now.pin));
  inverse.push({role,old:old.pin,current:now.pin,before,after,whole_forward:true,whole_inverse:true});
 }
 check("repair metadata full identity",same(H.pin(repair.text),repair.pin));
 check("all three root repair rows bound",repair.value.repairs.length===3);
 check("actual highCarry definition namespace",
  current.joint.text.includes("namespace W20ScalarT240.JointChargeSupport")&&
  current.joint.text.includes("def highCarry (t : Nat) (Q : List Nat) (j : Nat) : Nat :=\n  (norm (Q.drop j).reverse (scalarCarry t)).2"));
 check("Spec root capsB scope",current.spec.text.includes("namespace W20ScalarT240\n")&&current.spec.text.includes("def capsB (width : Nat) (rows : List (List Nat)) : Bool :="));
 const input=clone(oldInput),a=clone(oldInput.assembly.value);
 for(const [role,field] of roles){input[role]=clone(current[role]);a[field]=clone(current[role].pin);}
 for(const k of Object.keys(a.ordered_sections))a.ordered_sections[k]=a.ordered_sections[k].replace(before,after);
 a.schema="p196-v11-actual74-reviewer-derived-current-assembly-v1";
 a.original_author_assembly=oldInput.assembly.pin;
 a.name_resolution_repair=repair.pin;
 a.projection_only="Derived only from the original ordered sections and exact one-open source correction; not a newly authored mathematical source or a replacement for the original author descriptor.";
 const at=JSON.stringify(a,null,2)+"\n";input.assembly={pin:H.pin(at),text:at,value:a};
 check("reviewer projection reconstructs current whole source",Object.values(a.ordered_sections).join("")===current.subject.text);
 const run=(new Function("return ("+baseUtility+")"))();
 const full=run(input,H);
 check("all existing source/math/API checks on current text",full.counts.failed===0);
 const oldRun=run(oldInput,H);
 const projections=d=>d.map(x=>({name:x.name,kind:x.kind,private:x.private,type:x.type_pin,body:x.body_pin,full:x.full_source_pin}));
 check("all ten current declarations equal original complete records",same(projections(full.declarations),projections(oldRun.declarations)));
 for(const role of ["one","B31"]){
  const od=oldRun.direct_dependency_declarations.find(x=>x.key===role),nd=full.direct_dependency_declarations.find(x=>x.key===role);
  check("every complete dependency declaration exact "+role,same(projections(od.declarations),projections(nd.declarations)));
 }
 const output={...full,schema:"p196-v11-actual74-current-source-comparison-v2",status:full.counts.failed===0&&checks.every(c=>c.pass)?"PASS":"FAIL",
  counts:{...full.counts,prior_source_checks:full.counts.checks,scope_correction_checks:checks.length,checks:full.counts.checks+checks.length,failed:full.counts.failed+checks.filter(c=>!c.pass).length},
  scope_correction:{root_repair:repair.pin,checks,inverse,defining_source:current.joint.pin,spec_source:current.spec.pin,reviewer_assembly_projection:input.assembly.pin},
  historical_review_correction:{prior_peer_status:"SUPERSEDED_MISSED_NAME_RESOLUTION_REQUIREMENT",cause:"The previous source-only peer missed unqualified highCarry without a local JointChargeSupport open. The three exact namespace repairs are now checked; no historical native outcome is asserted.",old_subject:oldInput.subject.pin,current_subject:current.subject.pin}
 };
 return {comparison:output,assembly_projection:input.assembly,input};
}