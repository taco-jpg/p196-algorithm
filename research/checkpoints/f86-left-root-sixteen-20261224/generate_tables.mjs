// Candidate generator for the new finite LEFT prefix tables.
// It is not an Accept equivalence or a proof. Certificate.lean.txt checks
// all bounded inputs against the original Lean prefixFrame and tableFrame.
import fs from "node:fs";
import assert from "node:assert/strict";
const frames=JSON.parse(fs.readFileSync(process.argv[2],"utf8"));
assert.equal(frames.length,16);
const inspect=t=>t<8?2:t<16?1:0;
const norm=(xs,c)=>{
  const ds=[];
  for(const x of xs){const v=x+c;ds.push(v%10);c=Math.floor(v/10);}
  return {digits:ds,exit:c};
};
const rawPrefix=(t,P,b)=>{
  const f=frames[t],lo=norm(P,f.lowIn),hi=norm([...P].reverse(),b);
  const H=hi.exit===0?f.highLeft0:f.highLeft1;
  const upper=H.concat([...hi.digits].reverse());
  return {out:lo.digits.map((x,i)=>x+upper[i]),
    guard:hi.exit===0?f.prefix0:f.prefix1,highExit:hi.exit};
};
const all=n=>n===0?[[]]:all(n-1).flatMap(xs=>
  Array.from({length:19},(_,x)=>xs.concat(x)));
const tables=Array(17);tables[16]=[[]];const edges=[];
for(let t=15;t>=0;t--){
  assert.equal(frames[t].targetLeft.length+inspect(t+1),inspect(t));
  const next=new Set(tables[t+1].map(x=>JSON.stringify(x)));
  const target=frames[t].targetLeft,accepted=[];let good=0;
  for(const P of all(inspect(t))){
    let ok=false;
    for(const b of [0,1]){
      const v=rawPrefix(t,P,b);
      const a=v.guard&&
        JSON.stringify(v.out.slice(0,target.length))===JSON.stringify(target)&&
        next.has(JSON.stringify(v.out.slice(target.length)));
      if(a){ok=true;good++;}
    }
    if(ok)accepted.push(P);
  }
  tables[t]=accepted;
  edges.push({phase:t,n:inspect(t),sourcePrefixCount:19**inspect(t),
    allowedPrefixCount:accepted.length,admissibleTransitions:good});
}
const diagnostic={
  status:"COMPUTATIONAL_TABLE_ONLY_PENDING_LEAN",
  edges:edges.reverse(),rootPairs:tables[0],tables,
  distinctPhaseChecks:6080,
  scope:"16 actual original-clock LEFT prefix edges, binary omitted reverse suffix inlet, actual prefix guard and target-left crop; no complete cap/root query."
};
process.stdout.write(JSON.stringify(diagnostic,null,2)+"\n");
