
function buildDisabled230Scope(baselineRunner,transportWorkflow,target,scope,H){
 const groups=[],workflowGroups=[];
 function apply(text,list,id,oldValue,newValue,expected){
  const count=text.split(oldValue).length-1;
  if(count!==expected)throw Error(id+" expected "+expected+" occurrences, got "+count);
  list.push({id,old:oldValue,new:newValue,occurrences:count});
  return text.split(oldValue).join(newValue);
 }
 let r=baselineRunner;
 r=apply(r,groups,"purpose",r.split("\n")[1],
   '"""Disabled sole230 core16/adapter18 preparation; exact accepted-provider reuse with repaired228 admission still unresolved."""',1);
 r=apply(r,groups,"packet",'PACKET = "research/checkpoints/small-low110-survivor-successor-core-hosted228-repair01"',
   'PACKET = "'+scope.proposed_root+'"',1);
 const custody=r.match(/^PHYSICAL_CUSTODY = .+$/m)[0],custodyGit=r.match(/^PHYSICAL_CUSTODY_GIT = .+$/m)[0];
 r=apply(r,groups,"unresolved physical custody pin",custody,"PHYSICAL_CUSTODY = (None, None)",1);
 r=apply(r,groups,"unresolved physical custody Git pin",custodyGit,"PHYSICAL_CUSTODY_GIT = None",1);
 const selection=r.match(/^SELECTED_PROVIDERS = (.+)$/m),providers=JSON.parse(selection[1]);
 if(providers.length!==35||providers.includes("OneEightLow111SmallSurvivorSuccessor"))throw Error("old provider selection");
 r=apply(r,groups,"sole new prospective provider",selection[0],
   "SELECTED_PROVIDERS = "+JSON.stringify([...providers,"OneEightLow111SmallSurvivorSuccessor"]),1);
 const begin=r.indexOf("TARGETS = "),end=r.indexOf("\nSTANDARD_PINS = ",begin);
 if(begin<0||end<0)throw Error("target block");
 r=apply(r,groups,"sole230 target and unchanged source/audit inventory",r.slice(begin,end),"TARGETS = "+JSON.stringify([target],null,2),1);
 r=apply(r,groups,"historical identity count",'len(recorded) == 51 and len({row["module"] for row in recorded}) == 51',
   'len(recorded) == 52 and len({row["module"] for row in recorded}) == 52',1);
 r=apply(r,groups,"selection count","len(SELECTED_PROVIDERS) == 35 and len(set(SELECTED_PROVIDERS)) == 35",
   "len(SELECTED_PROVIDERS) == 36 and len(set(SELECTED_PROVIDERS)) == 36",1);
 r=apply(r,groups,"carrier count",'len(carriers) == 35 and len({row["module"] for row in carriers}) == 35',
   'len(carriers) == 36 and len({row["module"] for row in carriers}) == 36',1);
 r=apply(r,groups,"result schema","p196-small-low110-survivor-successor-228r1-native-result-v1",scope.native_result_schema,1);
 r=apply(r,groups,"restoration count",'len(self.provider_paths) == 35','len(self.provider_paths) == 36',1);
 r=apply(r,groups,"finalization count",'len(self.report["restored_accepted_objects"]) == 35',
   'len(self.report["restored_accepted_objects"]) == 36',1);
 r=apply(r,groups,"fresh sole230 authority label",
   "ROOT_APPROVED_SMALL_LOW110_SURVIVOR_SUCCESSOR_REPAIR01_CORE_ACCEPTED_OBJECTS_ONLY",
   "ROOT_APPROVED_UPPER_TWELVE_POSITIVE_RETURN_CORE_ACCEPTED_OBJECTS_ONLY",1);
 r=apply(r,groups,"grant provider count",'"accepted_modules": 35','"accepted_modules": 36',1);
 r=apply(r,groups,"future identity filename","ACCEPTED_OBJECT_IDENTITIES_51.json","ACCEPTED_OBJECT_IDENTITIES_52.json",1);
 r=apply(r,groups,"custody description","Pinned historical50 identities plus221 custody","Pinned historical51 identities plus admitted228 custody",1);
 let w=transportWorkflow;
 w=apply(w,workflowGroups,"workflow title","name: P196 sole small low110 survivor successor repair01 with admitted parent reuse",
  "name: P196 sole upper twelve positive return with admitted parent reuse",1);
 w=apply(w,workflowGroups,"packet paths","research/checkpoints/small-low110-survivor-successor-core-hosted228-repair01",scope.proposed_root,2);
 w=apply(w,workflowGroups,"distinct workflow/temp/artifact/concurrency scope","p196-small-low110-survivor-successor-repair01","p196-upper-twelve-positive-return",5);
 w=apply(w,workflowGroups,"step title","Verify the exact activated runner and the sole small low110 survivor successor repair01 core",
  "Verify the exact activated runner and the sole upper twelve positive return core",1);
 w=apply(w,workflowGroups,"runner SHA pin","065a4e00fe10fea46b05ee83df3c52c99214ed2e43ca0a7e62e604231bf3cb13",H.fingerprint(r).sha256,2);
 w=apply(w,workflowGroups,"future identity filename","ACCEPTED_OBJECT_IDENTITIES_51.json","ACCEPTED_OBJECT_IDENTITIES_52.json",2);
 w=apply(w,workflowGroups,"unresolved exact physical custody gate",
  'assert len(custody)==51809 and hashlib.sha256(custody).hexdigest()=="b8256d5ddfb48a3b805d8b23d53ffa1126e945220110e0be04a8d3ebf5c4e058"',
  'assert len(custody)==None and hashlib.sha256(custody).hexdigest()==None',1);
 function invert(text,list){
  for(const g of [...list].reverse()){
   const n=text.split(g.new).length-1;if(n!==g.occurrences)throw Error("inverse occurrence "+g.id);
   text=text.split(g.new).join(g.old);
  }return text;
 }
 if(invert(r,groups)!==baselineRunner||invert(w,workflowGroups)!==transportWorkflow)throw Error("whole inverse");
 return {runner:r,workflow:w,delta:{schema:"p196-sole230-disabled-pending-scope-delta-v1",status:"DRAFT_PARENT_OBJECT_AND_LEDGER_UNRESOLVED",runner:{before:H.fingerprint(baselineRunner),after:H.fingerprint(r),groups,whole_inverse_exact:true},workflow:{before:H.fingerprint(transportWorkflow),after:H.fingerprint(w),groups:workflowGroups,whole_inverse_exact:true},
 pending_physical_values_are_null:true,operational_publication:false,native_execution:0}};
}
