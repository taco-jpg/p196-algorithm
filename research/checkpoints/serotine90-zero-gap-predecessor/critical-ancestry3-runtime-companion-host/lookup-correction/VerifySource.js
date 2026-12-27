function checkAncestryReceiptLookupCorrection(input,U) {
  const checks=[]; function ok(name,value){checks.push({name,pass:!!value});if(!value)throw Error(name);}
  const ident=body=>U.rawIdentity(U.utf8Encode(body,33554432));
  const same=(a,b)=>a.bytes===b.bytes&&a.sha256===b.sha256&&(a.git_blob||a.computed_git_blob)===(b.git_blob||b.computed_git_blob);
  const hash=f=>{ok("complete bytes "+f.record.computed_git_blob,same(ident(f.body),f.record));return f.body;};
  ok("source-only input",input.schema==="p196-critical-ancestry3-collector-lookup-source-input-v1");
  const inverse=input.inverse;ok("three pairs",inverse.pairs.length===3);ok("four stages",inverse.pairs.reduce((n,p)=>n+p.stages.length,0)===4);
  const selected={};
  for(const p of inverse.pairs){let raw=hash(p.before);hash(p.after);
    for(const [i,s] of p.stages.entries()){ok(p.name+" stage before "+i,same(ident(raw),s.before_record));ok(p.name+" removed span "+i,raw.slice(s.offset_utf16,s.offset_utf16+s.removed.length)===s.removed);raw=raw.slice(0,s.offset_utf16)+s.inserted+raw.slice(s.offset_utf16+s.removed.length);ok(p.name+" stage after "+i,same(ident(raw),s.after_record));}
    ok(p.name+" whole forward",raw===p.after.body);
    for(const [i,s] of [...p.stages].reverse().entries()){ok(p.name+" inverse span "+i,raw.slice(s.offset_utf16,s.offset_utf16+s.inserted.length)===s.inserted);raw=raw.slice(0,s.offset_utf16)+s.removed+raw.slice(s.offset_utf16+s.inserted.length);}
    ok(p.name+" whole inverse",raw===p.before.body);selected[p.name]=p.after;
  }
  const specRaw=hash(inverse.unchanged_spec),spec=JSON.parse(specRaw),c=selected.controller.body,w=selected.workflow.body,a=JSON.parse(selected.activation.body);
  ok("same spec Git",inverse.unchanged_spec.record.computed_git_blob==="5b8826bf0e73eb23177db0ad2d0125c624c9f23f");
  const p=inverse.pairs.find(p=>p.name==="controller");
  ok("only source span",p.stages.length===1);
  ok("exact old lookup",p.stages[0].removed==='"observed_compact_runtime_selection":files.get("receipts/compact320-runtime-only-view.json")');
  ok("exact new lookup",p.stages[0].inserted==='"observed_compact_runtime_selection":files.get("receipts/compact320-foundation-runtime-view.json")');
  ok("actual writer preserved",c.includes('new_json(self.out/"receipts/compact320-foundation-runtime-view.json",{'));
  ok("correct collector once",c.split(p.stages[0].inserted).length===2);
  ok("stale collector absent",!c.includes(p.stages[0].removed));
  ok("workflow controller pin",w.includes(selected.controller.record.computed_git_blob));
  ok("activation controller",a.controller_git_blob===selected.controller.record.computed_git_blob);
  ok("activation workflow",a.workflow_git_blob===selected.workflow.record.computed_git_blob);
  ok("activation unchanged spec",a.spec_git_blob===inverse.unchanged_spec.record.computed_git_blob);
  for(const key of ["parent_artifact_id","base_commit","root_host_review","fresh_carrier_clearance"])ok("inactive "+key,a[key]===null);
  for(const [key,f] of Object.entries(input.native)){hash(f);ok("unchanged native "+key,JSON.stringify(spec.component).includes(f.record.computed_git_blob)||key==="inactive");}
  ok("native selected scope",input.native.scope.record.computed_git_blob==="e0a1225ace0de40d1951a16058f9a1fc9fba61eb");
  ok("native selected controller",input.native.controller.record.computed_git_blob==="b9b2bc84d84000076dd5ae0182e6e7ce0e767464");
  ok("native selected inactive",input.native.inactive.record.computed_git_blob==="d21657b1df0faacb9db44839eab82a5d9d1cbaa3");
  ok("baseline479 not rerun",input.operations.baseline479_invocations===0);
  for(const key of ["actual_fixture_invocations","native_calls","provider_calls","ref_mutations"])ok("zero "+key,input.operations[key]===0);
  return {schema:"p196-critical-ancestry3-collector-lookup-source-checks-v1",status:"PASS_SOURCE_ONLY_COLLECTOR_RECEIPT_LOOKUP_CORRECTION",checks,check_count:checks.length,failures:0,selected:{controller:selected.controller.record,spec:inverse.unchanged_spec.record,workflow:selected.workflow.record,activation:selected.activation.record},correction:"Only the collector lookup is aligned to the existing written receipt; dependent host pins are propagated.",native_changed:false,operations:input.operations};
}
