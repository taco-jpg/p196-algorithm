function reviewPartialContinuationSource(){
 const k="rootOriginal196PartialContinuation0001",H=eval(load("rootHashModuleCode")+";({describe})");
 const src=load(k+"SourceRaw"),donor=load(k+"File:history/original196_sparse_sink_constructor_13560.mjsRaw"),d=load(k+"Derivative"),h=load(k+"Handoff"),api=load(k+"API"),req=load(k+"CurrentRequest"),rest=load(k+"Restart"),checks=[];
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 function check(name,actual,expected){const pass=eq(actual,expected);checks.push({name,pass,actual,expected});if(!pass){store(k+"RootSourceChecksPartial",checks);throw Error(name);}}
 check("current whole source",H.describe(src),{bytes:36813,sha256:"6adf87f41b4ede563f8b6df9320ae1b42af4f6f484c3bdee070c4fb0e4fcf607",git_blob:"dde9dae9b9f3f4cb6890696055ba32b8e80c25e1"});
 check("donor identity",H.describe(donor),{bytes:13560,sha256:"b47ad7f00998a53651a9fd62581af47178b1bc29456f99f860a23011a1366f18",git_blob:"7a5b0c3df0df151ee72b76c703f4123462d76aef"});
 let forward=donor;for(const [i,e]of d.operations.entries()){check("forward unique edit "+i,forward.split(e.before).length-1,1);forward=forward.replace(e.before,e.after);}check("forward byte exact",forward,src);
 let backward=src;for(const [i,e]of [...d.operations].reverse().entries()){check("inverse unique edit "+i,backward.split(e.after).length-1,1);backward=backward.replace(e.after,e.before);}check("inverse byte exact",backward,donor);
 const actualFields={...api,reviewed_commit:h.main.commit,reviewed_tree:h.main.tree,reviewed_owned_tree:h.main.owned_tree,reviewed_parent:h.main.parent,publication_readback_pass:load(k+"PublicationReadbackResult")?.status==="PASS"};
 for(const [name,expected]of Object.entries(req.required_fields))check("required."+name,actualFields[name],expected);
 check("required fields count",Object.keys(req.required_fields).length,79);
 const spans=[
 ["construction_bindings","export const CONSTRUCTION_BINDINGS",";\n\nfunction fail",1],
 ["resource_validator","function limitsOf","\nfunction nextMonitor",0],
 ["monitor_center_and_physical_literals","function nextMonitor","\n\n/** One fresh construction",0],
 ["frozen_input_and_physical_setup","  if (!rawInputs","  const started = performance.now();",0],
 ["append_and_Horn_helpers","  function productParts","  appendProduct(transport.productKey",0],
 ["channels_and_fair_scheduler","  function performProduct","  return {\n    schema: \"p196.symbol8.original196.sparse_sink_construction_result.v1\"",0]
 ];
 const sections=[];
 for(const [name,start,end,extra]of spans){
  const a=donor.indexOf(start),b=donor.indexOf(end,a);if(a<0||b<a)throw Error("section markers "+name);
  let body=donor.slice(a,b+extra);
  const expected=d.preserved_sections.find(x=>x.section===name);
  if(H.describe(body).sha256!==expected.before.sha256){
   let match=null;
   for(const left of [0,1,2])for(const right of [-2,-1,0,1,2]){
    const c=donor.slice(a+left,b+extra+right);if(H.describe(c).sha256===expected.before.sha256)match=c;
   }if(match===null)throw Error("section framing "+name);body=match;
  }
  check("preserved occurrence "+name,src.split(body).length-1,1);
  check("preserved section pin "+name,H.describe(body),expected.before);
  sections.push({name,...H.describe(body)});
 }
 for(const c of d.preserved_transition_call_sites){check("donor transition site "+c.text,donor.split(c.text).length-1,c.before);check("current transition site "+c.text,src.split(c.text).length-1,c.after);}
 check("fresh seed query removed",src.includes("supplier.wordSlot("),false);
 check("five arrays",rest.array_restoration.map(x=>x.array),["productRows","safetyRows","implications","forcedSlots","forbiddenSlots"]);
 check("nine cursor fields",rest.cursors.exact_fields.length,9);check("eight counter fields",rest.counters.exact_fields.length,8);
 const supp=load(k+"File:source/lengthfive_symbol8_supplier.mjsRaw");
 const ia=supp.indexOf("const EXACT_INPUTS = Object.freeze(")+"const EXACT_INPUTS = Object.freeze(".length,ib=supp.indexOf(".map(row => Object.freeze(row)))",ia);
 check("frozen input literals",JSON.parse(supp.slice(ia,ib)),rest.frozen_inputs.descriptors);
 check("independent descriptor file",load(k+"File:frozen_input_descriptors.json").descriptors,rest.frozen_inputs.descriptors);
 const template=load(k+"File:Root_continuation_binding.template.json"),rt=load(k+"File:runtime_identity.template.json");
 check("template inactive",template.source_only,true);check("template unauthorized",template.authorized,false);check("template actual",template.current_actual,null);check("runtime actual",rt.actual,null);
 const anchors=[
 ["full prior pin before parse",src.indexOf('exactTextPin(priorRaw, descriptor.result, cap')<src.indexOf('const prior = JSON.parse(priorRaw)')],
 ["only partial accepted",src.includes('prior.status !== CONTINUATION_BINDINGS.acceptedPriorStatus')&&src.includes('acceptedPriorStatus: "PARTIAL_RESOURCE_LIMIT_UNVERIFIED"')],
 ["no previous transition replay in restore",!src.slice(src.indexOf("  function restoreSavedState()"),src.indexOf("  function performProduct")).includes("supplier.")],
 ["saved force subcursor",src.includes('const cursors = {...prior.cursors};')&&src.includes('successors.get(row.from).push(i);')],
 ["whole result trust separate",src.includes('resultWholePin: null')&&src.includes('proofAcceptance: false')],
 ["cumulative headroom",src.includes('used > oldLimits[name] || limits[name] < oldLimits[name] || limits[name] <= used')],
 ["fresh wall cumulative output",src.includes('performance.now() - started >= limits.maxWallMilliseconds')&&src.includes('prior.elapsedMilliseconds + segmentElapsedMilliseconds')],
 ["exact seed restored",src.includes('const seedSlot = prior.seedSlot;')&&!src.includes('force(seedSlot.key, -1, -1);')],
 ["actual executed source precondition",src.includes('EXACT_EXECUTED_SOURCE_SET_AND_CURRENT_ACTUAL_VERIFIED')&&src.includes('runtimeIdentity.current_source_review !== authority.current_source_review')],
 ["same continuation predecessor",src.includes('descriptor.producer_kind === "SAME_CONTINUATION_SOURCE"')&&src.includes('!sameData(descriptor.producer_source, authority.current_source)')]
 ];
 for(const[n,v]of anchors)check(n,v,true);
 store(k+"RootSourceChecks",checks);store(k+"RootSourceSections",sections);store(k+"RootSourceFields",Object.fromEntries(Object.keys(req.required_fields).map(n=>[n,actualFields[n]])));
 return {status:"PASS",checks:checks.length,sections:sections.length,source_only:true,subject_calls:0};
}
