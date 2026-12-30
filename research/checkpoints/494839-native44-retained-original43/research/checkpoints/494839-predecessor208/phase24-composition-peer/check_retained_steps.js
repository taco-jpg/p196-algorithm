function checkRetainedProviderSteps(b,H){
 const checks=[],add=(id,pass,evidence)=>checks.push({id,pass:!!pass,evidence}),compact=s=>s.replace(/\s+/g,""),pe=(a,z)=>["git_blob","bytes","sha256"].every(k=>a[k]===z[k]);
 const get=n=>b.api.own.find(r=>r.name.endsWith("."+n)),called=n=>b.inherited.called.find(r=>r.qualified_name==="W20ScalarT240.Terminal22Preimage171Earlier."+n);
 for(const name of ["oneSequence","twoSequence","fullDepth","guardSequence","empty_one53","empty_two53"]){
  const r=get(name),old=b.inherited.own.find(x=>x.name===name);
  add("helper-body:"+name,compact(r.body)===compact(old.body),{old:old.body_pin,current:r.body_pin});
  add("helper-type:"+name,compact(r.type.replace(/^private /,""))===compact(old.type.replace(/^private /,"")),{old:old.type,current:r.type});
 }
 const retained=get("retained_steps"),prior=b.files.find(f=>f.module.endsWith(".Terminal22Selected16EarlierTwoExclusion")).text;
 const start=prior.indexOf("  have hsteps :"),end=prior.indexOf("  have hguards :",start);
 const block=prior.slice(start,end).trim().replace(/^have hsteps/,"theorem retained_steps");
 add("whole-retained-proof-block",compact(block)===compact(retained.full),{prior_fragment_pin:H.pin(block),current:retained.full_pin});
 for(let s=22;s<=53;s++){
  for(const side of ["one","two"]){
   const t=called(side+"Tree"+s),a=called(side+"At"+s);
   add("tree-type:"+side+s,!!t&&compact(t.type)==="def"+side+"Tree"+s+":Forest",t&&t.source);
   add("members-definition:"+side+s,!!a&&compact(a.body)==="forestMembers"+side+"Tree"+s,a&&a.full_pin);
   add("sequence-reference:"+side+s,get(side+"Sequence").body.includes(side+"Tree"+s+(s===53?" ]":",")),side+"Tree"+s);
  }
  if(s<53){
   for(const side of ["one","two"]){
    const r=called(side+"Step"+s);
    const expected="theorem"+side+"Step"+s+":"+(side==="one"?"forestStepClaim"+s+"oneAt"+s+"oneTree"+(s+1):"projectedForestStepClaim"+s+"twoAt"+s+"oneTree"+(s+1)+"twoTree"+(s+1))+"(oneGuard"+(s+1)+")";
    add("step-type:"+side+s,!!r&&compact(r.type)===expected,r&&r.type);
    add("step-source:"+side+s,!!r&&b.finite.records.some(f=>f.module===r.module&&pe(f.pin,r.source)),r&&r.source);
   }
   add("step-pair:"+s,retained.body.includes("refine ⟨oneStep"+s+",twoStep"+s+",?_⟩"),{one:called("oneStep"+s).source,two:called("twoStep"+s).source});
   add("step-target-guard:"+s,compact(retained.body).includes("changeStepClaim"+s+"oneTree"+s+"twoTree"+s+"(.leaf.empty)oneTree"+(s+1)+"twoTree"+(s+1)+"(.leaf.empty)(oneGuard"+(s+1)+")"),{phase:s,target:s+1});
  }
 }
 const at=(ns,n)=>b.inherited.called.find(r=>r.qualified_name===ns+"."+n);
 for(const [ns,n]of [["W20ScalarT240.Terminal22Preimage171Earlier","aTree53"],["W20ScalarT240.Terminal22Preimage171Earlier","bTree53"],["W20ScalarT240.Terminal22PersistentThreeColumnFourCut","aTree53"],["W20ScalarT240.Terminal22PersistentThreeColumnFourCut","bTree53"],["W20ScalarT240.Terminal22PersistentTwoColumnFourCut","aTree53"],["W20ScalarT240.Terminal22PersistentTwoColumnFourCut","twoTree53"]]){
  const r=at(ns,n);add("empty-leaf:"+ns+"."+n,!!r&&compact(r.body)===".empty",r&&r.full_pin);
 }
 add("empty-prior",compact(at("W20ScalarT240.Terminal22PersistentTwoColumnFourCut","priorTree53").body)===".leaf.empty","all terminal joins retain their exact empty leaves");
 const seq=at("W20ScalarT240.ActualThreeForestSequence","caps_sequence");
 add("generic-horizon",compact(seq.type).includes("(hend:start+steps≤53)"),seq.type);
 add("generic-final-cover",compact(seq.type).endsWith("Coverrowsb(start+steps)(depthsteps)(onesteps)(twosteps)(threesteps)"),seq.type);
 const guard=at("W20ScalarT240.Terminal22Selected16ShorterProviders","caps_shorter_guards");
 add("guard-range",compact(guard.type).includes("∀s:Nat,23≤s→s≤53→oneGuards((rows.getD(b+s)[]).take(thirdDepths-2))=true"),guard.type);
 return checks;
}
