export function analyze(core, rows) {
const W=JSON.parse(core.match(/def phaseWords[^]*? := (\[[^]*?\n\])/)[1]);
const cell=(t,s)=>W[t%114][s%3], word=(t,s)=>[0,1,2].map(j=>cell(t,s+j));
const hl=rows.slice(0,16).map(r=>JSON.parse(r.match(/highLeft0 := (\[[^\]]*\])/)[1]).length);
const moves=rows.slice(0,16).map(r=>Number(r.match(/move := (\d+)/)[1]));
const digits=(a,c)=>{const out=[];for(const x of a){out.push((x+c)%10);c=Math.floor((x+c)/10);}return out;};
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const key=a=>a.join(",");
const depth=t=>2-moves.slice(0,t).reduce((a,b)=>a+b,0);
const words=n=>n===0?[[]]:n===1?Array.from({length:19},(_,x)=>[x]):Array.from({length:361},(_,v)=>[Math.floor(v/19),v%19]);
const transition=(s,t,a,b)=>{const p=[...word(t,s),...a];
const low=digits(p,Math.floor(cell(t,s+2)/10)), high=digits([...p].reverse(),b).reverse();
const pad=hl[t]?[(cell(t,s+2)+Math.floor(cell(t,s+3)/10))%10]:[];
const seq=[...pad,...high], out=low.map((x,j)=>x+seq[j]);
const bulk=[...(moves[t]?[cell(t+1,s+2)]:[]),...word(t+1,s)];
if(!eq(out.slice(0,bulk.length),bulk))return null;
return out.slice(bulk.length);};
const cuts=[];let tests=0;
for(let s=0;s<3;s++){const allowed=Array(17),transitions=Array(16);allowed[16]=[[]];
for(let t=15;t>=0;t--){const target=new Set(allowed[t+1].map(key)),keep=[],edges=[];
for(const a of words(depth(t))){let valid=false;for(let b=0;b<2;b++){tests++;const q=transition(s,t,a,b);if(q!==null&&target.has(key(q))){valid=true;edges.push({source:a,carry:b,target:q});}}if(valid)keep.push(a);}
allowed[t]=keep;transitions[t]=edges;}
cuts.push({cut:s,allowed,transitions});}
return {mode:"LOCAL_PREFIX_OVERAPPROXIMATION_NO_NATIVE_CAP_QUERY",depths:Array.from({length:17},(_,t)=>depth(t)),prefix_case_count:tests,cuts};
}
