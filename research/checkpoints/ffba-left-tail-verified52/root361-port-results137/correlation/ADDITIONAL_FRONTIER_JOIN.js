function(tables,parentSource,orbit,maxPairs=5,firstFrom=1,firstTo=18,cacheLimit=2048,queryIndices=null) {
const parentFn=(0,eval)("("+parentSource+")"),P=tables.image481;
const caches=[new Map(),new Map(),new Map()],parentsCache=new Map();let peakParents=0,peakSignatures=[0,0,0];
function boundedSet(m,k,v){if(m.size>=cacheLimit&&!m.has(k))m.delete(m.keys().next().value);m.set(k,v);}
function base(w){let s=0,g=0,i=0,m=0,r=0,f=0;for(const a of w.slice(0,-1)){const x=a.charCodeAt(0)-97;s=tables.safe3.table[s][x];g=tables.guard30.table[g][x];i=P.table[i][x];m=(m+x)%9;r=(10*r+x)%11;if(f===0&&x!==9)f=x<9?1:2;}return [s,g,i,m,r,f,w.charCodeAt(w.length-1)-65].join("/");}
function parents(w){if(parentsCache.has(w))return parentsCache.get(w);const p=parentFn(w,P);boundedSet(parentsCache,w,p);peakParents=Math.max(peakParents,parentsCache.size);return p;}
function sig(w,d){const cache=caches[d];if(cache.has(w))return cache.get(w);let k=base(w);if(d){const set=new Set();for(const p of parents(w)){const delta=w.length-p.length;if(delta<0||delta>1)throw Error("invalid original pair-count change");set.add(delta+":"+sig(p,d-1));}k+="|["+[...set].sort().join(";")+"]";}boundedSet(cache,w,k);peakSignatures[d]=Math.max(peakSignatures[d],cache.size);return k;}
function next(w){const p=[...w.slice(0,-1)].map(x=>x.charCodeAt(0)-97),slot=w.charCodeAt(w.length-1)-65,raw=p.concat(slot?[2*(slot-1)]:[],p.slice().reverse()),ds=[];let c=0;for(const x of raw){ds.push((x+c)%10);c=Math.floor((x+c)/10);}if(c)ds.push(c);const out=[];for(let j=0;j<Math.floor(ds.length/2);j++)out.push(ds[j]+ds[ds.length-1-j]);return out.map(x=>String.fromCharCode(97+x)).join("")+String.fromCharCode(65+(ds.length%2?ds[Math.floor(ds.length/2)]+1:0));}
function bad(w){const p=[...w.slice(0,-1)].map(x=>x.charCodeAt(0)-97),s=w.charCodeAt(w.length-1)-65;return s<=5&&p.every(x=>x<=9)||p[0]===11&&s<=1&&p.every(x=>x===0||x===11);}
const records=orbit.map(r=>({...r,count:r.input.length-1,coarse:base(r.input),signature:sig(r.input,2),coarseCandidates:0,exactInputs:[],exactCount:0,badInputs:[],outgoing:[]}));
const coarse=new Map(),keys=new Map();
for(let i=0;i<records.length;i++){const r=records[i],c=r.count+"/"+r.coarse;if(!coarse.has(c))coarse.set(c,[]);coarse.get(c).push(i);keys.set(r.count+"/"+r.signature,i);}
let scanned=0,totalCoarse=0,totalMatched=0;
function inspect(w){scanned++;const cand=coarse.get((w.length-1)+"/"+base(w));if(!cand)return;totalCoarse++;const s=sig(w,2);
for(const i of cand){const r=records[i];r.coarseCandidates++;if(s!==r.signature)continue;r.exactCount++;totalMatched++;if(r.exactInputs.length<100)r.exactInputs.push(w);if(bad(w))r.badInputs.push(w);const out=next(w),count=out.length-1,to=count<=maxPairs?keys.get(count+"/"+sig(out,2)):null;r.outgoing.push({input:w,output:out,growth:count>maxPairs,target:to===undefined?"UNCLASSIFIED":to});}}
if(maxPairs<3||firstFrom<1||firstTo>18||firstFrom>firstTo)throw Error("invalid exact residue-join scope");
const pairBuckets=Array.from({length:9},()=>Array.from({length:11},()=>[]));
for(let a=0;a<=18;a++)for(let b=0;b<=18;b++)pairBuckets[(a+b)%9][(10*a+b)%11].push([a,b]);
const targets=[...new Map(records.filter((_,i)=>queryIndices===null||queryIndices.includes(i)).map(r=>[r.coarse,r.coarse.split("/").map(Number)])).values()];
let prefixesScanned=0,residueCandidates=0;
function advance(v,x){return [tables.safe3.table[v[0]][x],tables.guard30.table[v[1]][x],P.table[v[2]][x],(v[3]+x)%9,(10*v[4]+x)%11,v[5]===0?(x===9?0:(x<9?1:2)):v[5]];}
function visit(prefix,v,left){
if(left){for(let x=0;x<=18;x++)visit(prefix+String.fromCharCode(97+x),advance(v,x),left-1);return;}
prefixesScanned++;
for(const t of targets){
const bucket=pairBuckets[(t[3]-v[3]+9)%9][(t[4]-v[4]+11)%11];
for(const [a,b]of bucket){residueCandidates++;const u=advance(advance(v,a),b);if(u.some((x,i)=>x!==t[i]))continue;inspect(prefix+String.fromCharCode(97+a,97+b,65+t[6]));}
}}
for(let first=firstFrom;first<=firstTo;first++)visit(String.fromCharCode(97+first),advance([0,0,0,0,0,0],first),maxPairs-3);
const defects=records.flatMap((r,i)=>[...r.badInputs.map(w=>({kind:"BAD",record:i,word:w})),...r.outgoing.filter(e=>e.target==="UNCLASSIFIED").map(e=>({kind:"OPEN_EDGE",record:i,...e}))]);
return {status:defects.length?"OPEN":"CLOSED_SAFE_UNTIL_PAIR_COUNT_EXCEEDS_BOUND",maxPairs,firstFrom,firstTo,queryIndices,prefixesScanned,residueCandidates,coveredAdmissibleWords:(firstTo-firstFrom+1)*19**(maxPairs-1)*11,scanned,totalCoarse,totalMatched,cacheLimit,peakParents,peakSignatures,records,defects,qualification:"Exact unguarded coarse-class enumeration via all prefixes and exhaustive final-two residue buckets. The 99 buckets use (a+b)%9 and (10*a+b)%11, with 100%11=1. All final DFA coordinates and centers are then checked. Lower counts are covered separately. Observations are exact depth-two predecessor signatures. No all-time CountEscape or all-width finite-DFA table is claimed."};
}