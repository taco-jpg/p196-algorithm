function right17CSPFixtures(library, frames, fixtureData, options) {
  "use strict";
  const assert=(b,s)=>{if(!b)throw new Error(s);},bit=x=>1<<x;
  const started=Date.now(),timeCheck=()=>assert(Date.now()-started<30000,"Fixture wall threshold reached.");
  const eq=(a,b)=>a.length===b.length&&a.every((x,i)=>x===b[i]);
  const mask=a=>a.reduce((m,x)=>m|bit(x),0);
  const values=m=>{const a=[];for(let i=0;i<19;i++)if(m&bit(i))a.push(i);return a;};
  const tablePredicates={
    norm:a=>a[0]<=18&&a[1]<=1&&a[2]<=9&&a[3]<=1&&a[0]+a[1]===a[2]+10*a[3],
    sum:a=>a[0]<=9&&a[1]<=9&&a[2]===a[0]+a[1],
    highNonNine:a=>a[0]===9||a[1]===9||
      a[2]===a[0]%10+a[1]%10+Number(a[0]>=10)+Number(a[1]>=10),
    lowParity:a=>a[0]===9||a[1]===9||
      a[2]%2===(Number(a[0]>=10)+Number(a[1]>=10))%2,
    lowNineImage:a=>a[0]!==9||[0,9,18].includes(a[1]),
    lowNinePair:a=>a[0]!==9||a[1]!==9||a[2]===a[3],
    exactNine:a=>a[1]!==9||a[0]===9||a[2]===9||
      a[3]===18-9*(Number(a[0]>=10)+Number(a[2]>=10))
  };
  const ranges={
    norm:[19,2,10,2],sum:[10,10,19],highNonNine:[19,19,19],
    lowParity:[19,19,19],lowNineImage:[19,19],lowNinePair:[19,19,19,19],
    exactNine:[19,19,19,19]
  };
  const factorChecks={};let seed=0x19622817;
  function next(){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed;}
  function reference(kind,domains){
    const out=domains.map(()=>0),tuple=[];
    function visit(k){
      if(k===domains.length){
        if(tablePredicates[kind](tuple))for(let i=0;i<tuple.length;i++)out[i]|=bit(tuple[i]);
        return;
      }
      for(const v of values(domains[k])){tuple[k]=v;visit(k+1);}
    }
    visit(0);return out;
  }
  for(const [kind,range] of Object.entries(ranges)){
    if(kind==="exactNine"&&!options.exactNine)continue;
    let singletonCases=0,mixedCases=0,emptyCases=0;
    const tuple=[];
    function point(k){
      if(k===range.length){
        const D=tuple.map(bit),expected=tablePredicates[kind](tuple)?D:D.map(()=>0);
        const actual=library.support({kind,vars:range.map((_,i)=>i)},D);
        assert(eq(actual,expected),"Singleton support mismatch: "+kind+" "+tuple);
        singletonCases++;if(singletonCases%1024===0)timeCheck();return;
      }
      for(let v=0;v<range[k];v++){tuple[k]=v;point(k+1);}
    }
    point(0);
    for(let k=0;k<128;k++){
      timeCheck();
      const D=range.map(n=>{const a=[];for(let j=0;j<4;j++)a.push(next()%n);return mask(a);});
      const actual=library.support({kind,vars:range.map((_,i)=>i)},D);
      assert(eq(actual,reference(kind,D)),"Mixed-domain exact support mismatch: "+kind);
      mixedCases++;
    }
    for(let k=0;k<range.length;k++){
      const D=range.map(n=>(1<<n)-1);D[k]=0;
      assert(library.support({kind,vars:range.map((_,i)=>i)},D).every(x=>x===0),
        "Empty-domain support mismatch: "+kind);
      emptyCases++;
    }
    factorChecks[kind]={singletonCases,mixedCases,emptyCases};
  }
  // This one model build is fixture preparation. No unassigned full-board closure runs here.
  const base=library.build(options),edgeChecks=[];
  function isolatedEdge(fixture,target,expected,label){
    const t=fixture.t,next=(t+1)%228;
    const chosen=base.factors.filter(f=>f.tag[1]===t);
    const model={...base,factors:chosen,adj:base.adj.map(()=>[]),initialDomains:base.initialDomains.slice()};
    for(let fid=0;fid<chosen.length;fid++)for(const v of new Set(chosen[fid].vars))model.adj[v].push(fid);
    for(let j=0;j<17;j++){
      model.initialDomains[base.rows[t][j]]=bit(fixture.row[j]);
      model.initialDomains[base.rows[next][j]]=bit(target[j]);
    }
    let state=library.initialState(model),calls=0;
    while(state.stage==="PROPAGATING"&&calls<4){timeCheck();state=library.runChunk(model,state,null);calls++;}
    assert(state.stage!=="PROPAGATING"&&state.stage!=="BOUNDED_PROPAGATION_PAUSED",
      "Fixture failed to reach its finite result.");
    const passed=state.stage==="ARC_CONSISTENT_FIXED_POINT";
    assert(passed===expected,"Literal point mismatch: "+label);
    if(passed){
      const active=new Set(chosen.flatMap(f=>f.vars));
      assert([...active].every(v=>state.domains[v]!==0&&
        (state.domains[v]&(state.domains[v]-1))===0),"Active fixture variable unresolved.");
      const val=v=>31-Math.clz32(state.domains[v]);
      assert(val(base.lowCarries[t][19])===fixture.lowExit,"Actual low-exit fixture mismatch.");
      assert(val(base.highCarries[t][0])===fixture.highExit,"Actual reverse-exit fixture mismatch.");
    }
    edgeChecks.push({name:label,t,expectedAccepted:expected,stage:state.stage,
      revisions:state.revisions,removedValues:state.removedValues,calls});
  }
  for(const f of fixtureData){
    isolatedEdge(f,f.next,f.accepted,f.name);
    if(f.accepted){
      const altered=f.next.slice();altered[0]=(altered[0]+1)%19;
      isolatedEdge(f,altered,false,f.name+"_changed_first_target_cell");
    }
  }
  return {schema:"p196.right17.cell_csp.implementation_fixtures.v1",status:"PASS",
    factorChecks,edgeChecks,modelVariables:base.initialDomains.length,
    modelFactors:base.factors.length,factorCounts:base.counts,
    exactNineEnabled:options.exactNine,elapsedMilliseconds:Date.now()-started,
    wallThresholdMilliseconds:30000,fullBoardClosureInvocations:0,
    nativeSolverCalls:0,LeanBuilds:0,capExistenceClaimed:false,P196Decided:false};
}
