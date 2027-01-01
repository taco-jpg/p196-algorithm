function one(n,r,witness=false){
 let d=n.toString().split('').map(Number).reverse(),L=d.length,k=Math.ceil(L/r),lo=Array(r).fill(0),hi=Array(r).fill(0),tot=Array(r).fill(0),M=10n**BigInt(r)-1n;
 for(let i=0;i<Math.ceil(L/2);i++){let j=L-1-i,u=i%r,v=j%r,q=i===j?d[i]:d[i]+d[j];if(u===v){tot[u]+=q;lo[u]+=q;hi[u]+=q;}else{tot[u]+=q;tot[v]+=q;lo[u]+=Math.max(0,q-9);hi[u]+=Math.min(9,q-(i===0?1:0));lo[v]+=Math.max(i===0?1:0,q-9);hi[v]+=Math.min(9,q)}}
 const factors=[];for(let j=0;j<r;j++){let v=(L-1-j)%r;if(v<j)continue;let vars=[...new Set([j,(j+r-1)%r,v,(v+r-1)%r])],rows=[];
  let o={};function rec(i){if(i<vars.length){for(let c=0;c<=k;c++){o[vars[i]]=c;rec(i+1)}return}
   let a=10*o[j]-o[(j+r-1)%r],b=10*o[v]-o[(v+r-1)%r];if(a<lo[j]||a>hi[j]||b<lo[v]||b>hi[v]||(v===j?a!==tot[j]:a+b!==tot[j]))return;
   rows.push(vars.map(x=>o[x]))
  }rec(0);if(!rows.length)return null;factors.push({j,v,vars,rows})
 }
 let remaining=new Set(factors.map((_,i)=>i)),counts=Array(r).fill(0);for(let f of factors)for(let x of f.vars)counts[x]++;
 let frontier=[],states=new Map([['',witness?[]:null]]),maxFront=0,maxStates=1;
 while(remaining.size){let best=-1,score=Infinity;for(let j of remaining){let f=factors[j],next=[...new Set([...frontier,...f.vars])].filter(x=>counts[x]-(f.vars.includes(x)?1:0)>0),shared=f.vars.filter(x=>frontier.includes(x)).length,s=100*next.length-10*shared+f.rows.length/10000;if(s<score){best=j;score=s}}
  let f=factors[best],next=[...new Set([...frontier,...f.vars])].filter(x=>counts[x]-(f.vars.includes(x)?1:0)>0).sort((a,b)=>a-b),T=new Map(),oldIndex=new Map(frontier.map((v,i)=>[v,i])),newIndex=new Map(f.vars.map((v,i)=>[v,i])),over=f.vars.filter(v=>oldIndex.has(v)),index=new Map;
  for(let row of f.rows){let key=over.map(v=>row[newIndex.get(v)]).join(',');if(!index.has(key))index.set(key,[]);index.get(key).push(row)}
  for(let [key,path] of states){let old=key===''?[]:key.split(',').map(Number),k=over.map(v=>old[oldIndex.get(v)]).join(',');for(let row of index.get(k)??[]){let key2=next.map(v=>oldIndex.has(v)?old[oldIndex.get(v)]:row[newIndex.get(v)]).join(',');if(!T.has(key2))T.set(key2,witness?[...path,{vars:f.vars,row}]:null)}}
  if(!T.size)return null;states=T;frontier=next;remaining.delete(best);for(let v of f.vars)counts[v]--;maxFront=Math.max(maxFront,frontier.length);maxStates=Math.max(maxStates,states.size);
 }
 if(!witness)return {maxFront,maxStates};
 let C=Array(r);for(let {vars,row}of states.get(''))for(let i=0;i<vars.length;i++)C[vars[i]]=row[i];let t=C.map((x,i)=>10*x-C[(i+r-1)%r]),digit=Array(L).fill(0),rem=t.map((x,j)=>x-lo[j]);
 for(let i=0;i<Math.ceil(L/2);i++){let j=L-1-i,u=i%r,v=j%r,q=i===j?d[i]:d[i]+d[j];if(i===j){digit[i]=q;continue}if(u===v){digit[i]=Math.max(0,q-9);digit[j]=q-digit[i];continue}
 // allocate one residue side consistently: whichever smaller, baseline low min
 let a=Math.min(u,v),b=Math.max(u,v),minA=a===u?Math.max(0,q-9):Math.max(i===0?1:0,q-9),maxA=a===u?Math.min(9,q-(i===0?1:0)):Math.min(9,q),extra=Math.min(rem[a],maxA-minA);rem[a]-=extra;let va=minA+extra;if(a===u){digit[i]=va;digit[j]=q-va}else{digit[j]=va;digit[i]=q-va;}
 }
 let m=BigInt(digit.reverse().join(''));if(m.toString().length!==L||m%M!==0n||m+BigInt(m.toString().split('').reverse().join(''))!==n+BigInt(n.toString().split('').reverse().join('')))throw new Error('witness failure');return {maxFront,maxStates,C,m:String(m),cap:String(m/M)}
}

// Independent literal macro verification, no arbitrary-clock simulation assumptions.
function F(n){return n+BigInt(n.toString().split('').reverse().join(''))}
function run(m){
 const P=10n**BigInt(m),Q=100n*P-1n;let n=(15n*P-4n)*(10n*P-1n);
 let witness=[];
 for(let t=0;t<=12;t++){
  if(t===7&&n!==(176n*P-66n)*Q)throw Error("N7");
  if(t===8&&n!==83600n*P*P+35464n*P-363n)throw Error("N8");
  if(t===9&&n!==157300n*P*P-28083n*P+275n)throw Error("N9");
  if(t===10&&n!==729300n*P*P+691097n*P-6974n)throw Error("N10");
  if(t>=7&&t<=9){let C=[740n*P+410n,903n*P+34n,1310n*P+7105n][t-7],z=C*Q;
   if(F(n)!==F(z)||n.toString().length!==z.toString().length||n.toString()===n.toString().split('').reverse().join('')||z.toString()===z.toString().split('').reverse().join(''))throw Error("alias "+m+" "+t);
   witness.push({t,r:m+2,C:String(C),actual:String(n),alias:String(z),next:String(F(n))});
  }
  n=F(n)
 }
 return witness
}
if(typeof module!=="undefined")module.exports={one,run};
