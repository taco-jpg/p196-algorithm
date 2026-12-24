'use strict';
const fs=require('fs'),path=require('path'),crypto=require('crypto'),assert=require('assert/strict');
const sha=p=>crypto.createHash('sha256').update(fs.readFileSync(p)).digest('hex');
assert.equal(sha(path.join(__dirname,'path_runtime.js')),'39fce0e74922d65f660d695333424941d79dcb120ba4cafdba7f3829c0b1ed41');
assert.equal(sha(path.join(__dirname,'path_filter.js')),'9043580769b893f69ead278d48ffee27641d1a5264c4d9620f00a03611e6044d');
const pathRuntime=require('./path_runtime.js');
'use strict';
module.exports = (function(){
 const PERIOD=228;
 const vals=m=>{const a=[];for(let x=0;x<19;x++)if(m&(1<<x))a.push(x);return a;};
 const count=m=>{let n=0;while(m){m&=m-1;n++;}return n;};
 const copy=o=>JSON.parse(JSON.stringify(o));
 function word(data,t,s){let w=data.rows[t%76];return [0,1,2,3].map(j=>w[(s+j)%4]);}
 function frame(data,t,s){const f=copy(data.frames[t%76]),w=word(data,t,s),v=word(data,t+1,s);
  const low=w.map((x,j)=>(x+Math.floor(w[(j+3)%4]/10))%10);
  const high=w.map((x,j)=>(x+Math.floor(w[(j+1)%4]/10))%10);
  f.highIn=Math.floor(w[0]/10);f.lowHead0=[low[0]];f.lowHead1=[low[0]];
  f.highRight0=f.highRight0.map(()=>high[0]);f.highRight1=f.highRight0.slice();
  f.suffix0=true;f.suffix1=true;f.targetRight=f.targetRight.map(()=>v[0]);return f;
 }
 function normalize(q,c){const d=[];for(const x of q){d.push((x+c)%10);c=Math.floor((x+c)/10);}return[d,c];}
 function capStep(data,cap,t,s){if(cap.some(x=>!Number.isInteger(x)||x<0||x>18))return null;
  const f=frame(data,t,s),q=cap.concat(word(data,t,s));
  const [dl,lo]=normalize(q,f.lowIn),[dhrev,hi]=normalize(q.slice().reverse(),f.highIn);
  if(!f["prefix"+hi]||!f["suffix"+lo])return null;
  const a=dl.concat(f["lowHead"+lo]),b=f["highLeft"+hi].concat(dhrev.reverse(),f["highRight"+lo]);
  if(a.length!==b.length)throw Error("window alignment");
  const out=a.map((x,i)=>x+b[i]),l=f.targetLeft,r=f.targetRight;
  if(l.some((x,i)=>out[i]!==x)||r.some((x,i)=>out[out.length-r.length+i]!==x))return null;
  const z=out.slice(l.length,out.length-r.length),w=word(data,t+1,s);
  if(w.some((x,i)=>z[z.length-4+i]!==x))return null;
  return z.slice(0,z.length-4);
 }
 function validate(data,rows,s){if(rows.length!==228)throw Error("row count");
  for(let t=0;t<228;t++){const z=capStep(data,rows[t],t,s);
   if(!z||JSON.stringify(z)!==JSON.stringify(rows[(t+1)%228]))throw Error("bad actual edge "+t);}
  return true;
 }
 function build(data,width,rotation){
  const c={version:1,width,rotation,data,dom:[],adj:[],cons:[],rels:[],alive:[],trail:[],q:[],extended:[],
   stats:{visits:0,reductions:0,decisions:0,conflicts:0},stack:[],descend:true,status:"UNKNOWN",failure:null};
  const variable=xs=>{const i=c.dom.length;c.dom.push(xs.reduce((a,x)=>a|(1<<x),0));c.adj.push([]);return i;};
  const map=new Map();
  const relation=(name,rows)=>{if(map.has(name))return map.get(name);const id=c.rels.length;
   const masks=rows[0].map(()=>Array(19).fill(0n));
   rows.forEach((row,i)=>row.forEach((x,k)=>{masks[k][x]|=1n<<BigInt(i);}));
   c.rels.push({name,rows,masks,full:(1n<<BigInt(rows.length))-1n});map.set(name,id);return id;};
  const add=(rid,vs,t,kind)=>{const i=c.cons.length;c.cons.push([rid,vs,t,kind]);c.alive.push(c.rels[rid].full);
   for(const v of new Set(vs))c.adj[v].push(i);};
  const norms=[];for(let q=0;q<19;q++)for(let i=0;i<2;i++)norms.push([q,i,(q+i)%10,Math.floor((q+i)/10)]);
  const sums=[];for(let a=0;a<10;a++)for(let b=0;b<10;b++)sums.push([a,b,a+b]);
  const norm=relation("norm",norms),sum=relation("sum",sums),all=Array.from({length:19},(_,i)=>i);
  for(let t=0;t<228;t++)c.q.push(Array.from({length:width},()=>variable(all)));
  for(let t=0;t<228;t++)c.extended.push(c.q[t].concat(word(data,t,rotation).map(x=>variable([x]))));
  const n=width+4;
  for(let t=0;t<228;t++){const f=frame(data,t,rotation),q=c.extended[t];
   const low=[variable([f.lowIn])].concat(Array.from({length:n},()=>variable([0,1])));
   const high=Array.from({length:n},()=>variable([0,1])).concat([variable([f.highIn])]);
   for(let bit=0;bit<2;bit++){if(!f["prefix"+bit])c.dom[high[0]]&=~(1<<bit);if(!f["suffix"+bit])c.dom[low[n]]&=~(1<<bit);}
   const dl=[],dh=[];
   for(let j=0;j<n;j++){let a=variable(Array.from({length:10},(_,i)=>i)),b=variable(Array.from({length:10},(_,i)=>i));dl.push(a);dh.push(b);
    add(norm,[q[j],low[j],a,low[j+1]],t,"actual_low");add(norm,[q[j],high[j+1],b,high[j]],t,"actual_high");}
   const pad=(name,carry)=>f[name+"0"].map((a,i)=>{const b=f[name+"1"][i],v=variable([a,b]);
    add(relation("pad_"+a+"_"+b,[[0,a],[1,b]]),[carry,v],t,name);return v;});
   const a=dl.concat(pad("lowHead",low[n])),b=pad("highLeft",high[0]).concat(dh,pad("highRight",low[n]));
   const target=f.targetLeft.map(x=>variable([x])).concat(c.extended[(t+1)%228],f.targetRight.map(x=>variable([x])));
   if(a.length!==b.length||a.length!==target.length||a.length!==n+1)throw Error("constraint alignment");
   a.forEach((x,i)=>add(sum,[x,b[i],target[i]],t,"complete_window"));
  }
  return c;
 }
 function propagate(c,initial,cache){return pathRuntime.propagate(c,initial,cache);}
 function undo(c,mark){while(c.trail.length>mark){const[k,i,x]=c.trail.pop();if(k==="a")c.alive[i]=x;else c.dom[i]=x;}}
 function initialize(c){const cache=new Map();c.initialOK=propagate(c,c.cons.map((_,i)=>i),cache);c.trail=[];
  const scores=c.q.map((row,t)=>({t,score:row.reduce((n,v)=>n+Math.log2(count(c.dom[v])||1),0),sizes:row.map(v=>count(c.dom[v]))})).sort((a,b)=>a.score-b.score||a.t-b.t);
  c.seedPhase=scores[0].t;c.initialScores=scores.slice(0,8);if(!c.initialOK)c.status="EXHAUSTED_COMPUTATIONAL_ONLY";
  return c;
 }
 function advance(c,milliseconds=15000,maxDecisions=50000){
  if(c.status!=="UNKNOWN")return{status:c.status,stats:c.stats};
  const start=Date.now(),base=c.stats.decisions,cache=new Map();let candidate=null;
  while(Date.now()-start<milliseconds&&c.stats.decisions-base<maxDecisions){
   if(c.descend){let best=null;for(let j=0;j<c.width;j++){const v=c.q[c.seedPhase][j],size=count(c.dom[v]);
     if(size>1&&(!best||size<best.size||(size===best.size&&j<best.j)))best={v,j,size};}
    if(!best){const rows=c.q.map(row=>row.map(v=>{if(count(c.dom[v])!==1)throw Error("nondeterministic residual");return vals(c.dom[v])[0];}));
     validate(c.data,rows,c.rotation);candidate=rows;c.candidate=rows;c.status="CANDIDATE";break;}
    c.stack.push({v:best.v,j:best.j,options:vals(c.dom[best.v]),next:0,mark:c.trail.length});c.descend=false;
   }
   if(c.stack.length===0){c.status="EXHAUSTED_COMPUTATIONAL_ONLY";break;}
   const f=c.stack[c.stack.length-1];undo(c,f.mark);
   if(f.next===f.options.length){c.stack.pop();continue;}
   const x=f.options[f.next++];if((c.dom[f.v]&(1<<x))===0){c.descend=false;continue;}c.trail.push(["d",f.v,c.dom[f.v]]);c.dom[f.v]=1<<x;c.stats.decisions++;
   c.descend=propagate(c,c.adj[f.v],cache);
  }
  c.elapsedMs=(c.elapsedMs||0)+(Date.now()-start);
  return{status:c.status,stats:c.stats,elapsedMs:c.elapsedMs,depth:c.stack.length,seedPhase:c.seedPhase,candidate:!!candidate,lastFailure:c.failure};
 }
 const encodeState=c=>JSON.stringify(c,(_,v)=>typeof v==="bigint"?{$bigint:v.toString()}:v);
 const decodeState=s=>JSON.parse(s,(_,v)=>v&&typeof v==="object"&&Object.hasOwn(v,"$bigint")?BigInt(v.$bigint):v);
 return {build,initialize,advance,validate,capStep,frame,word,encodeState,decodeState,propagate,undo};
})();



const base=module.exports;
function build(){
 const file=path.join(__dirname,'../../headed_left13/templates/fresh.json');
 assert.equal(sha(file),'598bd0356dca20f7195e1204040ed3157c01160ca1939375293733f4d65d0690');const c=base.decodeState(fs.readFileSync(file,'utf8'));
 c.pathLeft13={"kind":"redundant_exact_even_row_path","mapping_sha256":"df57ae6eafa5f70196301d7796b540fe04df07d1522c617027170a99bcde4b66","Lean_foundation_manifest_sha256":"e6604f38ef83dc80bdf2428134886dd5445285ef3b079f51e26aa1d8d97ca2c0","pure_native_filter_sha256":"8d8568a72689d50cc41789fa0e6e910aade7a044cc887433839e6ad92fc8cd63","reference_filter_sha256":"9043580769b893f69ead278d48ffee27641d1a5264c4d9620f00a03611e6044d","reference_scheduler_sha256":"39fce0e74922d65f660d695333424941d79dcb120ba4cafdba7f3829c0b1ed41","native_scheduler_sha256":"196d85ce6d0fac9b24b819549aab99c21f0e96867b8760013a443565ff37ce64","mapping_header_sha256":"67e52fa2072f8c84a23d2d9b994ee96d2e65cb9ea9728d1d18647a709d72e814","row_count":114,"row_width":17,"state_count":40,"cell_columns":9,"ordinary_constraints_retained":14279,"ordinary_relations_retained":27,"ordinary_variables_retained":20547,"new_variables":0,"new_ordinary_constraints":0,"new_ordinary_relations":0,"requires_full_initial_path_propagation":true,"initialized_at_construction":false,"event_policy":"drain ordinary FIFO; then one dirty even row; domain writes schedule ordinary neighbors and owning row","failure_namespace":"ordinary nc+rowIndex denotes a necessary_even_row_path, not an ordinary table ID","persistent_path_supports":false};
 c.pathLeft13.generator_sha256=sha(__filename);pathRuntime.attach(c);return c;
}
function validate(data,rows,rotation){return require('../../headed_left13/head_model.js').validate(data,rows,rotation);}
module.exports={...base,build,validate,pathRuntime};
