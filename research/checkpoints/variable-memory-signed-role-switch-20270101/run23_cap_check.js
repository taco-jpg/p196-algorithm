function check(log){
 const ok=(x,m)=>{if(!x)throw Error(m)};
 const S=[];for(let p=0;p<=18;p++)for(let a=0;a<=1;a++)for(let b=0;b<=1;b++)if(a===0?p<=9:p>=9)S.push([p,a,b]);
 const key=x=>x.join(","), uniq=x=>[...new Map(x.map(y=>[key(y),y])).values()],same=(a,b)=>a.length===b.length&&a.every(x=>b.some(y=>key(x)===key(y)));
 const table=new Map();
 for(const [p,a,b] of S)for(let v=0;v<=18;v++){let out=[];for(const d of [0,1])for(let r=0;r<=18;r++){const c=Math.floor((r+a)/10);if(Math.floor((p+d)/10)===b&&r+a+p+d===v+10*(b+c))out.push([r,c,d])}table.set(key([p,a,b,v]),out)}
 const run=(st,w)=>w.reduce((s,v)=>uniq(s.flatMap(x=>table.get(key([...x,v]))||[])),st);
 const start=run([[9,0,1]],[8,12,6,10,10,9,6]);
 const carry=(w,c)=>w.map(x=>c=Math.floor((x+c)/10));
 function gate(a,b){
  const aa=[9,6,...a,10,12],bb=[3,0,...b,2,3];
  const A=carry(aa,1),B=carry(bb,0),Ar=carry(aa.slice().reverse(),1).reverse(),Br=carry(bb.slice().reverse(),0).reverse();
  for(let j=0;j<7;j++)for(const [c,d,ci,di] of [[A[j],B[j+1],j?A[j-1]:1,B[j]],[Ar[j],Br[j+1],Ar[j+1],j+2<8?Br[j+2]:0]]){
   const x=aa[j]+bb[j+1];if(x>18||c+d>1||Math.floor((x+ci+di)/10)!==c+d)return false;
  }
  return true;
 }
 const split=(a,b,e,f)=>{
  const aa=[6,...a,10],bb=[0,...b,2],ee=[0,0,e,0,f,0];
  for(let j=1;j<=5;j++){const v=[aa[j],aa[j-1]+bb[j],bb[j-1]],t=9+10*ee[j]-ee[j-1];if(v.reduce((s,x)=>s+Math.max(0,x-9),0)>t||v.reduce((s,x)=>s+Math.min(9,x),0)<t)return false}return true;
 };
 const counts=[0,0,0,0],fail={};
 for(let e=0;e<=1;e++)for(let f=0;f<=1;f++){
  const P=[12,6+9*e,12,6+9*f];
  for(let x=0;x<=P[0];x++)for(let y=0;y<=P[1];y++)for(let z=0;z<=P[2];z++)for(let w=0;w<=P[3];w++){
   const a=[x,y,z,w],b=P.map((p,i)=>p-a[i]),st=run(start,a);if(!st.length)continue;counts[0]++;
   if(!gate(a,b))continue;counts[1]++;if(!split(a,b,e,f))continue;counts[2]++;
   const en=run(st,[10,12,10,14]),hi=run(en,[10,2,10,14,10,14]);if(!hi.length)continue;counts[3]++;
   ok(same(hi,en),"high exact fixed point");const cen=run(hi,[10,3,2]),lo=run(cen,[1,2,1,2,4,2]);
   ok(same(lo,cen),"low exact fixed point");let end=run(lo,[1,2,3,2]),i=0;
   for(const v of b.slice().reverse()){i++;end=run(end,[v]);if(!end.length)break}
   ok(!end.length,"all positive pump counts excluded");const id=[e,f,i].join(",");fail[id]=(fail[id]||0)+1;
  }
 }
 ok(counts.join()==="21176,354,255,25","local gate counts "+counts);
 ok(JSON.stringify(Object.entries(fail).sort())===JSON.stringify(Object.entries({"0,0,3":10,"0,1,1":3,"0,1,2":7,"0,1,3":3,"0,1,4":1,"1,0,4":1}).sort()),"cap failure counts");
 log("PASS exact finite local cap transition certificate; counts "+counts+"; failures "+JSON.stringify(fail));
}
check(console.log);
