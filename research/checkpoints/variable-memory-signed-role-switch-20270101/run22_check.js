function check(log){
 const ok=(x,m)=>{if(!x)throw Error(m)},same=(a,b)=>a.length===b.length&&a.every(x=>b.some(y=>x.join()===y.join()));
 const S=[];for(let p=0;p<=18;p++)for(let a=0;a<=1;a++)for(let b=0;b<=1;b++)if(a===0?p<=9:p>=9)S.push([p,a,b]);
 const E=t=>S.filter(([p,a,b])=>p-10*a+b===t);
 function G(st,v){let out=[];for(const [p,a,b] of st)for(const d of [0,1])for(let r=0;r<=18;r++){const c=Math.floor((r+a)/10);if(Math.floor((p+d)/10)===b&&r+a+p+d===v+10*(b+c))out.push([r,c,d])}return [...new Map(out.map(x=>[x.join(","),x])).values()]}
 const run=(s,w)=>w.reduce(G,s);
 const hi=[10,2,10,14,10,14],lo=[1,2,1,2,4,2];
 ok(same(run(E(9),hi),E(9)),"high pump");ok(same(run(E(0),lo),E(0)),"low pump");
 ok(same(run([[9,0,1]],[8,12,6,10,10,9,6,10,8,12,6]),E(3)),"prefix");
 ok(same(run(E(3),[10,12,10,14]),E(9)),"entry");
 ok(same(run(E(9),[10,3,2]),E(0)),"complementary center");
 ok(same(run(E(0),[1,2,3,2]),E(0)),"exit");
 ok(!run(S,[0,0,7,2]).length,"universal cap");
 log("PASS 7 exact local port identities/exclusions");
 const val=a=>a.reduceRight((z,d)=>10n*z+BigInt(d),0n),pow=k=>10n**BigInt(k),rev=n=>BigInt([...String(n)].reverse().join("")),T=n=>n+rev(n);
 const carry=q=>{let c=0;return q.map(x=>c=Math.floor((x+c)/10))},digits=n=>[...String(n)].reverse().map(Number);
 for(const k of [1,3]){
  const m=2+3*k,h=13+2*m,s=2*h+4,u=s+1,L=3*s-2,R=pow(s),M=pow(u)+1n;
  const defects=[3,7,11,h,s-7,s-11,s-15];
  for(let l=0;l<k;l++){const j=17+6*l;defects.push(j,s-4-j)}
  const e=Array.from({length:s},(_,j)=>Number(j%2===1&&j<=s-5&&!defects.includes(j)));
  const a=Array(s-3).fill(0),ed={1:8,2:12,3:6,6:9,7:6,9:8,10:12,11:6,13:12,15:14};
  for(let l=0;l<k;l++){ed[17+6*l]=2;ed[19+6*l]=14;ed[21+6*l]=14}
  for(let j=0;j<h;j++){a[j]=ed[j]??10;a[s-4-j]=9+9*e[j]+3*(-1)**j-a[j]}a[h]=3;
  const p=[...a,6,12,6,...a.slice().reverse()],q=Array(L).fill(0);p.forEach((x,i)=>{q[i]+=x;q[i+u]+=x});
  ok(q.every((x,i)=>x>=0&&x<=18&&x===q[L-1-i]),"raw");
  const C=carry(q),D=carry(p);ok(C.join()===q.map((_,i)=>(D[i]||0)+(D[i-u]||0)).join(),"positive gate");
  const t=e.map((x,j)=>9+10*x-e[(j+s-1)%s]),d=Array(L).fill(0);
  for(let j=0;j<s;j++){const b=(L-1-j)%s;if(j>b)continue;const ix=[];for(let i=j;i<L;i+=s)ix.push(i);const lo=ix.map(i=>Math.max(0,q[i]-9)),hi=ix.map(i=>Math.min(9,q[i]));let left=t[j]-lo.reduce((z,x)=>z+x,0);ok(left>=0,"lo "+j);ix.forEach((i,k)=>{const dd=lo[k]+Math.min(left,hi[k]-lo[k]);left-=dd-lo[k];d[i]=dd;d[L-1-i]=q[i]-dd});ok(left===0,"hi "+j)}
  const dm=d.slice();for(const [i,k] of [[4,-1],[s+4,1],[L-5,1],[L-5-s,-1]])dm[i]+=k;
  const Y=val(q),P=val(p),Z=T(Y),V=T(Z);ok(Y===M*P&&Z===M*T(P)&&String(Y).length===L+1,"literal retention/growth");
  for(const ds of [d,dm]){
   const n=val(ds),H=n/(R-1n);ok(ds.every((x,i)=>x>=0&&x<=9&&x+ds[L-1-i]===q[i]),"split");
   ok(n%(R-1n)===0n&&T(n)===Y&&String(n).length===L&&P>H&&T(P)>P,"original step");
   const w=Array(L).fill(0);digits(H).forEach((x,i)=>{w[i]-=x;w[i+s]+=x});const c=carry(w),F=val(c.slice().reverse())/10n;
   ok(c.join()===Array.from({length:L},(_,i)=>i<s?-1:i<2*s?-e[i-s]:0).join()&&Y===(R-1n)*(H-rev(H))-99n*F,"recentered carry");
   ok([n,Y,Z,V].every(x=>x!==rev(x)),"safe");
  }
  ok(((val(dm)-val(d))/(R-1n))%9n===2n,"mod9");
  const st=run([[9,0,1]],q.slice(1,s-4-11));ok(same(st,E(0)),"full stock crossed");
  ok(q.slice(s-4-11,s-4-7).join()==="0,0,7,2","cap location");ok(!run(st,[0,0,7,2]).length,"cap fails");
  log("PASS s="+s+" k="+k+" both exact aliases, all stock crossed, fixed cap excludes G");
 }
}

check(console.log);
