import { V, cap, eq, reached9, maximal } from "./right_core.mjs";

const maximumSteps=Number(process.argv.find(x=>x.startsWith("--max-steps="))?.split("=")[1]??1000);
const maximumWidth=Number(process.argv.find(x=>x.startsWith("--max-width="))?.split("=")[1]??180);
const known=[
[15,4,1,4,10,10],[5,10,5,5,5,2],[12,0,11,10,10,4],
[2,3,2,3,2,5],[5,6,4,6,4,10],[15,11,10,10,10,5],[11,4,2,2,1,11]
];
for(let i=0;i<6;i++)if(!eq(cap(4+i,known[i]).next,known[i+1]))throw Error("Public control mismatch");
const receipts=[];
for(let a=0;a<8;a++){
 let R=reached9(a),seen=new Map(),events=[],steps=0,outcome="STEP_LIMIT";
 const initial=R;
 for(let t=9;t<9+maximumSteps;t++){
 const key=(t%6)+":"+R.join(",");
 if(seen.has(key)){outcome="RIGHT_ONLY_CYCLE";events.push({cycleStart:seen.get(key),cycleEnd:t});break;}
 seen.set(key,t);
 const m=maximal(t,R);
 if(m.p>1||m.j>0)events.push({t,j:m.j,p:m.p,length:m.row.length});
 R=m.row;steps++;
 if(R.length>maximumWidth){outcome="WIDTH_LIMIT";break;}
 }
 receipts.push({parameter:a,initial,phase9:cap(9,initial),phase9Maximal:maximal(9,initial),steps,outcome,finalWidth:R.length,events});
}
console.log(JSON.stringify({sourceCommit:"f0226331937874c910faa84d6bf48c4f426e94a3",scope:"Bounded canonical RIGHT-map exploration; no physical LEFT conditions or global exclusion",maximumSteps,maximumWidth,receipts},null,2));
