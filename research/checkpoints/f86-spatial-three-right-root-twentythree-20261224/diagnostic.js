export function analyze(core, rows, old) {
const W=JSON.parse(core.match(/def phaseWords[^]*? := (\[[^]*?\n\])/)[1]);
const cell=(t,s)=>W[t%114][s%3], word=(t,s)=>[0,1,2].map(j=>cell(t,s+j));
const hl=rows.slice(0,23).map(r=>JSON.parse(r.match(/highLeft0 := (\[[^\]]*\])/)[1]).length);
const moves=rows.slice(0,23).map(r=>Number(r.match(/move := (\d+)/)[1]));
const digits=(a,c)=>{const out=[];for(const x of a){out.push((x+c)%10);c=Math.floor((x+c)/10);}return out;};
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b), key=a=>a.join(",");
const depth=t=>3-moves.slice(0,t).reduce((a,b)=>a+b,0);
const inputWords=(s,t)=>t<16?old.cuts[s].allowed[t].flatMap(a=>Array.from({length:19},(_,x)=>[...a,x])):Array.from({length:19},(_,x)=>[x]);
const transition=(s,t,a,b)=>{const p=[...word(t,s),...a];
const low=digits(p,Math.floor(cell(t,s+2)/10)), high=digits([...p].reverse(),b).reverse();
const pad=hl[t]?[(cell(t,s+2)+Math.floor(cell(t,s+3)/10))%10]:[];
const seq=[...pad,...high], out=low.map((x,j)=>x+seq[j]);
const bulk=[...(moves[t]?[cell(t+1,s+2)]:[]),...word(t+1,s)];
if(!eq(out.slice(0,bulk.length),bulk))return null;
return out.slice(bulk.length);};
const cuts=[];let tests=0;
for(let s=0;s<3;s++){const allowed=Array(24),transitions=Array(23),inputCounts=Array(23);allowed[23]=[[]];
for(let t=22;t>=0;t--){const target=new Set(allowed[t+1].map(key)),keep=[],edges=[],inputs=inputWords(s,t);inputCounts[t]=inputs.length;
if(inputs.some(a=>a.length!==depth(t)))throw Error("depth mismatch");
for(const a of inputs){let valid=false;for(let b=0;b<2;b++){tests++;const q=transition(s,t,a,b);if(q!==null&&target.has(key(q))){valid=true;edges.push({source:a,carry:b,target:q});}}if(valid)keep.push(a);}
allowed[t]=keep;transitions[t]=edges;}
cuts.push({cut:s,allowed,transitions,inputCounts});}
return {mode:"CONDITIONAL_LOCAL_PREFIX_EXTENSION_USING_FROZEN16_TABLES_NO_NATIVE_CAP_QUERY",precondition:"Every actual row prefix has the sixteen-edge necessary domain where applicable; its existing Lean gate is pending.",depths:Array.from({length:24},(_,t)=>depth(t)),prefix_case_count:tests,cuts};
}
