// Exploratory RIGHT-cap construction map. Source pin:
// f0226331937874c910faa84d6bf48c4f426e94a3.
// Translation of public V3NeutralChannel capNext/capPort definitions.
// No physical LEFT-compatible orbit or all-time return is claimed.
// Lean candidate: P196.V3LateRefill.RightRefund.

const V=[[10,10,4],[5,2,5],[10,4,10],[2,5,5],[4,10,10],[5,5,2]];
const rc=[1,0,1,0,0,0];
function norm(A,c){const d=[];for(const x of A){let z=x+c;d.push(z%10);c=Math.floor(z/10);}return [d,c];}
function zip(A,B){return A.slice(0,Math.min(A.length,B.length)).map((x,i)=>x+B[i]);}
function cap(t,R){const h=norm([...R].reverse(),rc[t%6]);const d=h[1],e=1-d;const l=norm(R,e);
 const next=t%2?zip(l[0],[...h[0]].reverse()):zip(l[0],[9*(1-d),...[...h[0]].reverse()]);
 let port;
 if(t%2){port=zip(norm(V[t%6],l[1])[0],[...norm([...V[t%6]].reverse(),rc[t%6])[0]].reverse());}
 else{const x=R[R.length-1],c=norm(R.slice(0,-1),e)[1];
 port=zip(norm(V[t%6],Math.floor((x+c)/10))[0],[(x+rc[t%6])%10,...norm([...V[t%6]].reverse(),rc[t%6])[0].slice(1).reverse()]);}
 return {next,port,high:d,low:l[1],inlet:e};
}
function eq(a,b){return JSON.stringify(a)===JSON.stringify(b);}
function returned(a){return [2*a,2*a+4,9,2,9,10];}
function reached9(a){let R=returned(a);for(let t=2;t<9;t++){const c=cap(t,R);R=t===6?[...c.next,...c.port]:c.next;}return R;}
function maximal(t,R){let c=cap(t,R), b=[...c.next,...c.port],j=0,p=0;
 while(b[0]===9){j++;b.shift();}
 while(b.length>3&&eq(b.slice(-3),V[(t+1)%6])){p++;b=b.slice(0,-3);}
 return {row:b,j,p,...c};
}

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
