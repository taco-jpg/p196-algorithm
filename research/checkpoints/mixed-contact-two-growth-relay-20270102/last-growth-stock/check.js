
function contact(s,w,head=false){let [l,h,z]=s,R=[];for(let q=head?1:0;q<=18;q++)for(let a=0;a<=1;a++)if(Math.floor((q+a)/10)===l && z+(q+h)%10===w)R.push({q,s:[a,Math.floor((q+h)/10),(q+a)%10]});return R}
function inverseF(s,w){let [l,h]=s,R=[];for(let q=0;q<=18;q++)for(let a=0;a<=1;a++)if(Math.floor((q+a)/10)===l && (q+a)%10+(q+h)%10===w)R.push({q,s:[a,Math.floor((q+h)/10)]});return R}
function stateKey(s){return s.flat().join(',')}
function advance(s,w,t,mode='mid'){
let out=[];
for(let cn of contact(s[0],w,mode==='end')){
 let paths=[{qs:[cn.q],s:[cn.s]}]
 for(let j=1;j<=t;j++){
  paths=paths.flatMap(p=>inverseF(s[j],p.qs.at(-1)).map(f=>({qs:[...p.qs,f.q],s:[...p.s,f.s]})))
 }
 for(let p of paths){
  let a=p.qs.at(-1)
  if(mode==='end'){
   if(cn.s.join(',')==='0,1,7'&&p.s.slice(1).every(x=>x.join(',')==='0,0')&&s[t+1][0]===0&&s[t+1][1]===1&&a===1+s[t+1][2]&&p.qs.every(q=>q>0))out.push({s:[...p.s,s[t+1]],qs:p.qs});
  }else for(let gg of contact(s[t+1],a,mode==='penult'))out.push({s:[...p.s,gg.s],qs:[...p.qs,gg.q]});
 }
}
return out;
}
function solve(t){
 let init=[[0,1,8],[1,1,9]],S=new Map();
 for(let c of init)for(let g of init){let s=[c,...Array.from({length:t},()=>[1,1]),g];S.set(stateKey(s),s)}
 const adv=(S,w,mode)=>{let T=new Map;for(let s of S.values())for(let p of advance(s,w,t,mode))T.set(stateKey(p.s),p.s);return T};
 const term=S=>adv(adv(S,2,'penult'),10,'end').size;
 let seen=new Map(),stats=[],r=0,cycle;
 for(;r<10000;r++){
  let sig=[...S.keys()].sort().join('|');if(seen.has(sig)){cycle=[seen.get(sig),r];break}seen.set(sig,r);stats.push({r,n:S.size,accept:term(S)});S=adv(S,9,'mid');
 }
 return {t,cycle,stats}
}

function witness(t,r){
 let init=[[0,1,8],[1,1,9]],S=new Map;
 for(let c of init)for(let g of init){let s=[c,...Array.from({length:t},()=>[1,1]),g];S.set(stateKey(s),{s,path:[]})}
 for(let j=0;j<r+2;j++){
  let w=j<r?9:j===r?2:10,mode=j<r?'mid':j===r?'penult':'end',T=new Map;
  for(let p of S.values())for(let e of advance(p.s,w,t,mode)){let k=stateKey(e.s);if(!T.has(k))T.set(k,{s:e.s,path:[...p.path,{s:p.s,qs:e.qs}]})}
  S=T
 }
 if(!S.size)return null;
 let p=[...S.values()][0],qOld=[18,...p.path.slice(0,-1).map(x=>x.qs.at(-1))].reverse(),realize=q=>BigInt(q.map(x=>Math.min(x,9)).join('')+[...q].reverse().map(x=>x-Math.min(x,9)).join('')),fold=n=>{let s=n.toString(),h=Math.floor(s.length/2);return s.slice(0,h).split('').map((d,i)=>Number(d)+Number(s.at(-1-i)))},n=realize(qOld),rows=[n.toString()],qs=[qOld]
 for(let i=0;i<4;i++){n+=BigInt(n.toString().split('').reverse().join(''));rows.push(n.toString());qs.push(fold(n))}
 let cycles=[];for(let i=0;i<r;i++)for(let j=i+1;j<=r;j++)if(stateKey(p.path[i].s)===stateKey(p.path[j].s)&&22%(j-i)===0)cycles.push([i,j]);
 return {t,r,qOld,rows,qs,cycles}
}

function req(x,msg){if(!x)throw Error(msg)}
let report=[1,2,3,4].map(solve)
for(let t of [2,3,4]){
 let r=report[t-1];req(r.stats.every(x=>x.accept===0),'terminal must reject');req(r.stats.at(-1).n===0,'empty tail');
}
let a=report[0];req(a.cycle[0]===134&&a.cycle[1]===136,'exact period');
for(let [r,z] of [[9,0],[31,0],[53,0],[75,1],[97,1],[119,1],[135,1]])req(a.stats[r].accept===z,'selected r'+r);
let p=witness(1,75),rs=p.rows;req(rs.length===5,'witness rows');
req(rs.every((x,i)=>x!==x.split('').reverse().join('')),'all five nonpal');
req(rs.map(x=>x.length).join(',')==='154,155,155,156,156','true widths');
req(rs.at(-1)==='902'+'9'.repeat(150)+'308','literal return');
req(p.qOld.at(-1)===18&&p.qOld.at(-2)<18,'exact stock2');
console.log(JSON.stringify({cycles:report.map(x=>[x.t,x.cycle,x.stats.at(-1).n]),selected:[9,31,53,75,97,119,135].map(r=>[r,a.stats[r].accept]),source:p.rows[0],widths:rs.map(x=>x.length),foldedSource:p.qOld},null,2));

function gopt(s,w,head){let[l,h,z]=s,R=[];if(w<z||w-z>9)return R;let b=(w-z+10-h)%10;for(let j=0;j<2;j++){let q=b+10*j;for(let a=0;a<2;a++)if(q<=18&&(!head||q>0)&&Math.floor((q+a)/10)===l&&z+(q+h)%10===w)R.push({q,s:[a,Math.floor((q+h)/10),(q+a)%10]})}return R}
function fopt(s,w,head){let[l,h]=s,R=[],a=(w+h)%2;for(let u=0;u<2;u++){let q=Math.floor(Math.max(0,w+10*(l+u)-a-h)/2);if(q<=18&&(!head||q>0)&&Math.floor((q+a)/10)===l&&Math.floor((q+h)/10)===u&&(q+a)%10+(q+h)%10===w)R.push({q,s:[a,u]})}return R}
let eq=(x,y)=>JSON.stringify(x.map(JSON.stringify).sort())===JSON.stringify(y.map(JSON.stringify).sort()),count=0;
for(let l=0;l<2;l++)for(let h=0;h<2;h++)for(let w=0;w<19;w++)for(let head of [false,true]){
 req(eq(fopt([l,h],w,head),inverseF([l,h],w).filter(x=>!head||x.q>0)),'F optim equivalence');count++;
 for(let z=0;z<10;z++){req(eq(gopt([l,h,z],w,head),contact([l,h,z],w,head)),'G optim equivalence');count++}
}
console.log('PASS '+count+' exhaustive local optimized-vs-direct edge comparisons');
