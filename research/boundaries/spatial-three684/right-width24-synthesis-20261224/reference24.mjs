import fs from 'node:fs';
const [framesPath,wordsPath,jobPath,outPath]=process.argv.slice(2);
const frames=JSON.parse(fs.readFileSync(framesPath,'utf8'));
const words=JSON.parse(fs.readFileSync(wordsPath,'utf8'));
const HEADS=[[5,6,7,9,14,15,16],[3,4,5,6,7,8,9,12,13,14,15,16,17,18],[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18]];
const THIRDS=[1,3,5,10,12,14],PENULTS=[1,10];
function word(t,c){return [0,1,2].map(i=>words[t%114][(c+i)%3]);}
function frame(t,c){
  const f=frames[t%76],w=word(t,c),v=word(t+1,c);
  const highA=(w[2]+Math.floor(w[0]/10))%10;
  return {...f,lowIn:Math.floor(w[2]/10),
    highLeft0:Array(f.highLeft0.length).fill(highA),
    highLeft1:Array(f.highLeft0.length).fill(highA),
    prefix0:true,prefix1:true,targetLeft:Array(f.targetLeft.length).fill(v[2])};
}
function norm(q,c){
  const ds=[];for(const a of q){const x=a+c;ds.push(x%10);c=Math.floor(x/10);}
  return [ds,c];
}
function same(a,b){return a.length===b.length&&a.every((v,i)=>v===b[i]);}
function step(cap,t,cut){
  if(!Number.isInteger(t)||t<0||t>=684||![0,1,2].includes(cut)||cap.length!==24)throw Error('reference domain');
  const w=word(t,cut),v=word(t+1,cut),f=frame(t,cut),q=w.concat(cap);
  if(q.some(a=>!Number.isInteger(a)||a<0||a>18))return null;
  const [lo,lc]=norm(q,f.lowIn),[high,hc]=norm(q.slice().reverse(),f.highIn);
  if(![0,1].includes(lc)||![0,1].includes(hc))throw Error('carry outside binary domain');
  const lhs=lo.concat(f['lowHead'+lc]);
  const rhs=f['highLeft'+hc].concat(high.reverse(),f['highRight'+lc]);
  if(lhs.length!==rhs.length)throw Error('unexpected window shape');
  const out=lhs.map((a,i)=>a+rhs[i]);
  const dropped=out.slice(f.targetLeft.length);
  const middle=dropped.slice(0,Math.max(0,dropped.length-f.targetRight.length));
  const z=middle.slice(v.length);
  return f['prefix'+hc]&&f['suffix'+lc]&&same(out,f.targetLeft.concat(v,z,f.targetRight))?z:null;
}
const job=JSON.parse(fs.readFileSync(jobPath,'utf8'));
if(job.mode!=='checks')throw Error('reference mode');
const result=job.cases.map(c=>step(c.root,c.phase,c.cut));
fs.writeFileSync(outPath,JSON.stringify(result)+'\n',{flag:'wx'});
