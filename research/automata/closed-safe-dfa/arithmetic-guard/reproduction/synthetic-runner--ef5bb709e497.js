async function runObserver38AddedCases(observerSource,fixtureBuilder,scope){
 const prelude=observerSource.slice(0,observerSource.indexOf("async function observeOriginalGuard38("));
 const helperStart=observerSource.indexOf(" async function bytes("),helperEnd=observerSource.indexOf("\n\n\n const expectedCatalogue=",helperStart);
 const helpers=observerSource.slice(helperStart,helperEnd);
 const blockStart=observerSource.indexOf("\n let addedResult37=null;"),blockEnd=observerSource.indexOf("\n const savedRestored=",blockStart);
 if(helperStart<0||helperEnd<0||blockStart<0||blockEnd<0)throw Error("Exact isolated boundaries missing");
 const block=observerSource.slice(blockStart,blockEnd);
 const test=Function(prelude+"return async function(F){"+
  "const P=F.P,checks=[],findings=[],notes=[],cat=new Map(Object.entries(F.cat)),verified=new Map(),js=new Map(),limit=67108864,restored=F.restored.slice(),ready=new Set(F.ready),priorWitnesses=new Map(F.priorWitnesses),expectedPrior=[],cloudInventory=F.cloudInventory;"+
  'function ok(name,pass){const r={name,pass:!!pass};checks.push(r);if(!r.pass)findings.push(r);return r.pass;}'+
  'const eq=(n,a,b)=>ok(n,equal(a,b)),zero=(n,o,ks)=>ok(n,ks.every(k=>o[k]===0)),pin=p=>p&&({git_blob:p.git_blob,bytes:p.bytes,sha256:p.sha256});'+
  'const exists=p=>cat.has(p);async function readMember(path){if(!Object.hasOwn(F.members,path))throw Error("missing synthetic member");return utf8(F.members[path]);}'+
  helpers+block+
  'return {comparisons:checks.length,findings,ready:ready.size,restored:restored.length,fixture_only:true};};')();
 const H=Function(prelude+"return {textPin};")(),make=Function(fixtureBuilder+";return makeObserver38AddedFixture;")();
 const modes=["valid-eighteen","missing-last-object","wrong-original-index","false-zero-recovery","type-rejected","illegal-added-omission"],records=[];
 for(const mode of modes){
  const fixture=make(H,scope,mode),r=await test(fixture),want=mode==="valid-eighteen";
  records.push({case:mode,expected:want?"ACCEPT_SYNTHETIC_COMPLETE18":"REJECT_SYNTHETIC_MUTATION",
   pass:want?r.findings.length===0&&r.ready===77&&r.restored===77:r.findings.length>0,
   comparisons:r.comparisons,findings:r.findings.length,finding_names:r.findings.map(x=>x.name),ready:r.ready,restored:r.restored});
 }
 return{schema:"P196_GUARD38_ADDED37_ISOLATED_SYNTHETIC_RESULTS_V1",status:records.every(x=>x.pass)?"PASS":"FINDINGS",cases:records.length,passed:records.filter(x=>x.pass).length,records,
  scope:"Only the exact newly inserted original37 block plus literal byte/JSON/audit primitives. All inputs are fabricated fixtures; no complete actual observer or historical case suite is invoked.",
  execution:{synthetic_added_block_runs:records.length,old_case_reruns:0,actual_observer_calls:0,native_helper_or_source_calls:0,original_endpoints:0}};
}