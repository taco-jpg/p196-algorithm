const fs=require('fs'),p=require('path'),crypto=require('crypto');
const R=__dirname,read=x=>JSON.parse(fs.readFileSync(p.join(R,x),'utf8'));
const F=read('forward_domains.json'),prior=read('preliminary_table_control.json');
const result={status:'PASS_TABLE_ONLY_CONTROL',formalStatus:'Lean actual-cap consumer pending',ordinaryPropagation:false,solver:false,cases:{}};
fs.mkdirSync(p.join(R,'results'),{recursive:true});
for(const name of ['root','cursor']){
 const before=read('inputs/current-'+name+'-profile-masks.json'),A=[...before],changes=[],tables=[];
 for(const b of [0,80,160])for(let s=45;s<=53;s++){
  const D=F[s],t=b+s,ids=D[0].map((_,i)=>23*t+i);
  const active=D.filter(q=>q.every((x,i)=>(A[ids[i]]&(1<<x))!==0));
  if(!active.length)throw Error('empty table '+t);
  const masks=ids.map((_,i)=>active.reduce((m,q)=>m|(1<<q[i]),0));tables.push({t,active:active.length});
  ids.forEach((v,i)=>{const old=A[v],after=old&masks[i];if(old!==after){const removed=Array.from({length:19},(_,x)=>x).filter(x=>(old&(1<<x))&&!(after&(1<<x)));changes.push({t,i,before:old,after,removed});A[v]=after;}});
 }
 if(JSON.stringify(changes)!==JSON.stringify(prior[name].changes)||JSON.stringify(tables)!==JSON.stringify(prior[name].tables))throw Error('replay mismatch');
 fs.writeFileSync(p.join(R,'results',name+'-after-domains.json'),JSON.stringify(A)+'\n');
 fs.writeFileSync(p.join(R,'results',name+'-changes.json'),JSON.stringify(changes,null,2)+'\n');
 result.cases[name]={removedValues:changes.reduce((n,x)=>n+x.removed.length,0),changedVariables:changes.length,newSingletons:A.filter((x,i)=>x!==before[i]&&x!==0&&(x&(x-1))===0).length,contradiction:A.includes(0)};
}
result.sourceSHA256=crypto.createHash('sha256').update(fs.readFileSync(__filename)).digest('hex');
fs.writeFileSync(p.join(R,'results/table-control.json'),JSON.stringify(result,null,2)+'\n');
console.log(JSON.stringify(result));
