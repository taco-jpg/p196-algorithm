function testCyclePortSearch(codecSource,harnessSource,beforeSource,afterSource) {
const harness=eval("("+harnessSource+")"),prior=harness(codecSource,beforeSource),next=harness(codecSource,afterSource), checks=[];
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),copy=x=>JSON.parse(JSON.stringify(x)),ck=(label,pass,detail)=>checks.push({label,pass:!!pass,...(detail===undefined?{}:{detail})});
const model=next.graph(8,[[0,4]]),roots=[{vertex:4,rotation:7,prelude:[{edge:0},{edge:1},{edge:2}]}],known=[{vertex:0,prefixColumns:7}];
const oldFound=prior.run(model,roots,known,null,5,20),oldResumed=prior.run(model,roots,known,copy(oldFound),5,20);
ck("reproduce old FOUND status regression",oldFound.status==="FOUND"&&oldResumed.status==="CLOSED_NO_PATH"&&oldResumed.hits.length===1);
const found=next.run(model,roots,known,null,5,20),again=next.run(model,roots,known,copy(found),5,20);
ck("repaired FOUND stays terminal with identical witness",found.status==="FOUND"&&again.status==="FOUND"&&eq(again.hits,found.hits));
ck("prelude is included in exact exit length",found.hits[0].cycleMacroExitColumns===3+(32-7)+12);
ck("bridge edge choices preserved",eq(found.hits[0].bridge,[{from:0,to:4,baseEdge:0,extraChoice:0,fourteenChoice:0,fifteenChoice:0,sixteenChoice:0}]));
ck("v2 root authority stored exactly",found.schema==="sixteenth-entry-cycle-ports-v2"&&eq(found.rootVertices,[4]));
let rejected=false;try{next.run(model,[{...roots[0],vertex:0}],known,copy(found),5,20);}catch(e){rejected=String(e).includes("packed root identity");}
ck("v2 rejects changed root ordering/value",rejected);
const doneOld=prior.run(model,roots,[],null,5,20),cappedOld=prior.run(model,roots,[],copy(doneOld),5,doneOld.records.count);
ck("reproduce old completed CAP regression",doneOld.status==="CLOSED_NO_PATH"&&cappedOld.status==="CAP");
const done=next.run(model,roots,[],null,5,20),doneAgain=next.run(model,roots,[],copy(done),5,done.records.count);
ck("completed queue remains closed at exact capacity",doneAgain.status==="CLOSED_NO_PATH"&&eq(doneAgain.records,done.records)&&doneAgain.position===done.position);
const larger=next.graph(24,[[0,4],[4,20],[8,20],[12,4],[16,8],[0,16]]),rs=[{vertex:20,rotation:0,prelude:[]}];
const full=next.run(larger,rs,[],null,20,50);let bounded=null,trace=[];
for(const cap of [2,3,4,5,6,7]){bounded=next.run(larger,rs,[],bounded,20,cap);trace.push({cap,status:bounded.status,count:bounded.records.count,position:bounded.position});}
ck("bounded resumes equal uninterrupted records",eq(bounded.records,full.records)&&bounded.status==="CLOSED_NO_PATH",trace);
ck("bounded resumes equal completed depth accounting",eq(bounded.counts,full.counts)&&bounded.depth===full.depth&&bounded.position===full.position);
let depth=next.run(larger,rs,[],null,1,50);ck("depth bound retained",depth.status==="DEPTH_BOUND"&&depth.depth===1);
depth=next.run(larger,rs,[],depth,20,50);ck("depth resume equals uninterrupted records",eq(depth.records,full.records)&&eq(depth.counts,full.counts));
const capped=next.run(larger,rs,[],null,20,2),sameCap=next.run(larger,rs,[],copy(capped),20,2);
ck("same cap preserves saved partial state",sameCap.status==="CAP"&&eq(sameCap.records,capped.records)&&sameCap.position===capped.position);
const empty=next.run(larger,rs,[{vertex:20,prefixColumns:9}],null,0,50);
ck("known root gives empty valid bridge",empty.status==="FOUND"&&empty.hits[0].bridge.length===0&&empty.hits[0].cycleMacroExitColumns===12);
return {schema:"p196.sixteen-entry-cycle-ports-terminal-repair-checks.v1",checks,passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass),full_graph_loaded:false,full_graph_advanced:false,Lean_executed:false};
}
