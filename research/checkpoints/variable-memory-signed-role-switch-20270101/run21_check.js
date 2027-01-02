function check(log){
 const ok=(x,m)=>{if(!x)throw Error(m)},E=t=>[[t,0,0],[t-1,0,1],[t+9,1,1],[t+10,1,0]].filter(([p,a,b])=>p>=0&&p<=18&&(a===0?p<=9:p>=9)),sub=(s,t)=>s.every(x=>t.some(y=>x.join()===y.join()));
 function G(st,v){let out=[];for(const [p,a,b] of st)for(const d of [0,1])for(let r=0;r<=18;r++){const c=Math.floor((r+a)/10);if(Math.floor((p+d)/10)===b&&r+a+p+d===v+10*(b+c))out.push([r,c,d])}return [...new Map(out.map(x=>[x.join(","),x])).values()]}
 const run=(s,w)=>w.reduce(G,s);
 ok(sub(run([[9,0,1]],[8,12,6,10,10,9,6,10,8,12,6]),E(3)),"prefix");
 let n=0;
 for(let t=1;t<=10;t++)for(let A=10;A<=11;A++){
  let c=run(E(t),[A,3,12-A]);ok(!c.length||(9-t>=0&&9-t<=2&&sub(c,E(9-t))),"center");n++;
  for(let B=10;B<=14;B++){let o=run(E(t),[A,B]);ok(!o.length||(t+B-A>=1&&t+B-A<=10&&sub(o,E(t+B-A))),"high");n++}
 }
 for(let t=-1;t<=2;t++)for(let A=10;A<=11;A++)for(let B=10;B<=14;B++){let o=run(E(t),[15-B,12-A]);ok(!o.length||(t+B-A-3>=-1&&t+B-A-3<=2&&sub(o,E(t+B-A-3))),"low");n++}
 ok(!run(E(0),[0,0,7,2]).length,"exception m=2 suffix");
 log("PASS "+n+" local transfer inclusions, prefix and exceptional suffix");
 const val=a=>a.reduceRight((z,d)=>10n*z+BigInt(d),0n),pow=k=>10n**BigInt(k),rev=n=>BigInt([...String(n)].reverse().join("")),T=n=>n+rev(n);
 const carry=q=>{let c=0;return q.map(x=>c=Math.floor((x+c)/10))},digits=n=>[...String(n)].reverse().map(Number);
 for(const s of [34,42]){
  const h=(s-4)/2,u=s+1,L=3*s-2,R=pow(s),M=pow(u)+1n;
  const e=Array.from({length:s},(_,j)=>Number(j%2===1&&j<=s-5&&![3,7,11,h,s-7,s-11,s-15].includes(j)));
  const a=Array(s-3).fill(0),ed={1:8,2:12,3:6,6:9,7:6,9:8,10:12,11:6,13:14};
  for(let j=0;j<h;j++){a[j]=ed[j]??10;a[s-4-j]=9+9*e[j]+3*(-1)**j-a[j]}a[h]=3;
  const p=[...a,6,12,6,...a.slice().reverse()],q=Array(L).fill(0);p.forEach((x,i)=>{q[i]+=x;q[i+u]+=x});
  ok(q.every((x,i)=>x>=0&&x<=18&&x===q[L-1-i]),"raw");
  const C=carry(q),D=carry(p);ok(C.join()===q.map((_,i)=>(D[i]||0)+(D[i-u]||0)).join(),"positive gate");
  const t=e.map((x,j)=>9+10*x-e[(j+s-1)%s]),d=Array(L).fill(0);
  for(let j=0;j<s;j++){const b=(L-1-j)%s;if(j>b)continue;const ix=[];for(let i=j;i<L;i+=s)ix.push(i);const lo=ix.map(i=>Math.max(0,q[i]-9)),hi=ix.map(i=>Math.min(9,q[i]));let left=t[j]-lo.reduce((z,x)=>z+x,0);ok(left>=0,"lo");ix.forEach((i,k)=>{const dd=lo[k]+Math.min(left,hi[k]-lo[k]);left-=dd-lo[k];d[i]=dd;d[L-1-i]=q[i]-dd});ok(left===0,"hi")}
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
  let st=run([[9,0,1]],q.slice(1,h+2));ok(st.length>0,"complementary center crossed");
  let i=h+2;while(st.length&&i<L/2)st=G(st,q[i++]);ok(!st.length,"actual growing inverse rejected");
  log("PASS s="+s+" both actual aliases, complementary center crossed, rejected at "+(i-1));
 }
}
check(console.log);
