import fs from 'node:fs';
const [framesPath,wordsPath,jobPath,outPath]=process.argv.slice(2);
const frames=JSON.parse(fs.readFileSync(framesPath,'utf8'));
const words=JSON.parse(fs.readFileSync(wordsPath,'utf8'));
function word(t,c){return [0,1,2].map(i=>words[t%114][(c+i)%3]);}
function frame(t,c){
  const f=frames[t%76],w=word(t,c),v=word(t+1,c);
  const low=(w[0]+Math.floor(w[2]/10))%10;
  const high=(w[0]+Math.floor(w[1]/10))%10;
  return {...f,highIn:Math.floor(w[0]/10),lowHead0:[low],lowHead1:[low],
    highRight0:Array(f.highRight0.length).fill(high),
    highRight1:Array(f.highRight0.length).fill(high),
    suffix0:true,suffix1:true,targetRight:Array(f.targetRight.length).fill(v[0])};
}
function norm(q,c){
  const ds=[];for(const a of q){const x=a+c;ds.push(x%10);c=Math.floor(x/10);}
  return [ds,c];
}
function same(a,b){return a.length===b.length&&a.every((v,i)=>v===b[i]);}
function step(cap,t,cut){
  const w=word(t,cut),v=word(t+1,cut),f=frame(t,cut),q=cap.concat(w);
  if(q.some(a=>!Number.isInteger(a)||a<0||a>18))return null;
  const [lo,lc]=norm(q,f.lowIn),[high,hc]=norm(q.slice().reverse(),f.highIn);
  if(![0,1].includes(lc)||![0,1].includes(hc))throw Error('carry outside binary domain');
  const lhs=lo.concat(f['lowHead'+lc]);
  const rhs=f['highLeft'+hc].concat(high.reverse(),f['highRight'+lc]);
  if(lhs.length!==rhs.length)throw Error('unexpected window shape');
  const out=lhs.map((a,i)=>a+rhs[i]);
  const dropped=out.slice(f.targetLeft.length);
  const middle=dropped.slice(0,Math.max(0,dropped.length-f.targetRight.length));
  const z=middle.slice(0,Math.max(0,middle.length-v.length));
  return f['prefix'+hc]&&f['suffix'+lc]&&same(out,f.targetLeft.concat(z,v,f.targetRight))?z:null;
}
function decode(index,cut){
  if(!Number.isSafeInteger(index)||index<0||index>=3*19**6)throw Error('root index');
  const q=Array(8).fill(0);q[0]=[8,17,18][Math.floor(index/19**6)];q[7]=word(0,cut)[2];
  index%=19**6;for(let i=6;i>=1;i--){q[i]=index%19;index=Math.floor(index/19);}
  if(index)throw Error('middle index');return q;
}
function trace(index,cut){
  const root=decode(index,cut),rows=[root];let q=root;
  for(let t=0;t<684;t++){const z=step(q,t,cut);if(z===null)return {root_index:index,rows,rejected_edge:t,returns_root:false};rows.push(z);q=z;}
  return {root_index:index,rows,rejected_edge:null,returns_root:same(q,root)};
}
const job=JSON.parse(fs.readFileSync(jobPath,'utf8'));
let result;
if(job.mode==='checks')result=job.cases.map(c=>step(c.root,c.phase,c.cut));
else if(job.mode==='traces')result=job.indices.map(i=>trace(i,job.cut));
else throw Error('reference job mode');
fs.writeFileSync(outPath,JSON.stringify(result)+'\n',{flag:'wx'});
