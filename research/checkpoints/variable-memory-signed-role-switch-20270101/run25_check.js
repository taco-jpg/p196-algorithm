function run25(log){
const ok=(x,m)=>{if(!x)throw Error(m)},key=x=>x.join(","),same=(a,b)=>a.length===b.length&&a.every(x=>b.some(y=>key(x)===key(y)));
const S=[];for(let p=0;p<=18;p++)for(let a=0;a<=1;a++)for(let b=0;b<=1;b++)if(a===0?p<=9:p>=9)S.push([p,a,b]);
const G=(st,v)=>[...new Map(st.flatMap(([p,a,b])=>[0,1].flatMap(d=>Array.from({length:19},(_,r)=>{let c=Math.floor((r+a)/10);return Math.floor((p+d)/10)===b&&r+a+p+d===v+10*(b+c)?[r,c,d]:null}).filter(Boolean))).map(x=>[key(x),x])).values()],run=(st,w)=>w.reduce(G,st);
const start=[[9,0,1]],hi=[12,10,10,1],lo=[3,4,3,2],Hport=[[9,1,0]],Lport=[[2,0,0],[12,1,0],[1,0,1],[11,1,1]];
const O=[15,14,13,3],trueEnd=st=>st.filter(([r,c,d])=>r%2===0&&c===d);
ok(same(S.filter(s=>run([s],O).length),Hport),"unique overlap pump inlet");
ok(same(run(Hport,O),Hport),"exact overlap pump");
ok(same(S.filter(s=>run([s],hi).length),Hport),"unique high pump inlet");
const compatible=[];
for(let A=0;A<=14;A++){
 const M=run(Hport,[A,2,14-A]),E=trueEnd(run(Hport,[15,14,13,15-A,A+2]));
 if(M.length&&E.length)compatible.push(A);
 if(A===12){ok(same(M,Lport),"center12 preserves low port");ok(same(E,[[4,0,0]]),"true center12 closes");}
}
ok(compatible.join()==="12","unique dual center closure");
for(let x=6;x<=8;x++){
 const b2=8-x,y=14-b2;
 ok(same(run(start,[x,y,4]),Hport),"saturated entrance");
 ok(!run(Lport,[0,b2,13-x,4]).length,"fixed low cap");
 ok(y+9>18,"e3 spike exceeds raw capacity");
}
log("PASS exact third overlap pump; unique dual center A=12; saturated fixed entry caps still fail");
const val=a=>a.reduceRight((z,d)=>10n*z+BigInt(d),0n),rev=n=>BigInt([...String(n)].reverse().join("")),T=n=>n+rev(n),carry=q=>{let c=0;return q.map(x=>c=Math.floor((x+c)/10))},digits=n=>[...String(n)].reverse().map(Number);
for(const k of [1,2]){
 const h=5+4*k,s=2*h+4,u=s+1,L=3*s-2,R=10n**BigInt(s),M=10n**BigInt(u)+1n;
 const A=[10,6,12,4,...Array.from({length:k},()=>hi).flat(),12],a=Array(s-3).fill(0),e=Array(s).fill(0);
 for(let j=0;j<h;j++){a[j]=A[j];e[j]=e[s-4-j]=Number(j%2===1&&(j===1||j>=5&&j%4===1));a[s-4-j]=9+9*e[j]+5*(-1)**j-a[j]}a[h]=2;
 const p=[...a,4,14,4,...a.slice().reverse()],q=Array(L).fill(0);p.forEach((x,i)=>{q[i]+=x;q[i+u]+=x});
 ok(q.every((x,i)=>x>=0&&x<=18&&x===q[L-1-i]),"raw");
 const C=carry(q),D=carry(p);ok(C.join()===q.map((_,i)=>(D[i]||0)+(D[i-u]||0)).join(),"binary retention");
 const t=e.map((x,j)=>9+10*x-e[(j+s-1)%s]),d=Array(L).fill(0);
 for(let j=0;j<s;j++){const b=(L-1-j)%s;if(j>b)continue;const ix=[];for(let i=j;i<L;i+=s)ix.push(i);const low=ix.map(i=>Math.max(0,q[i]-9)),high=ix.map(i=>Math.min(9,q[i]));let left=t[j]-low.reduce((z,x)=>z+x,0);ok(left>=0,"split lo "+j);ix.forEach((i,k)=>{const dd=low[k]+Math.min(left,high[k]-low[k]);left-=dd-low[k];d[i]=dd;d[L-1-i]=q[i]-dd});ok(left===0,"split hi "+j)}
 const dm=d.slice();for(const [i,k] of [[4,-1],[s+4,1],[L-5,1],[L-5-s,-1]])dm[i]+=k;
 const Y=val(q),P=val(p),Z=T(Y),V=T(Z);ok(Y===M*P&&Z===M*T(P)&&String(Y).length===L+1,"retention/growth");
 for(const ds of [d,dm]){
 const n=val(ds),H=n/(R-1n);ok(ds.every((x,i)=>x>=0&&x<=9&&x+ds[L-1-i]===q[i]),"physical split");
 ok(n%(R-1n)===0n&&T(n)===Y&&String(n).length===L&&P>H&&T(P)>P,"actual rank and quotient growth");
 const w=Array(L).fill(0);digits(H).forEach((x,i)=>{w[i]-=x;w[i+s]+=x});const c=carry(w),F=val(c.slice().reverse())/10n;
 ok(c.join()===Array.from({length:L},(_,i)=>i<s?-1:i<2*s?-e[i-s]:0).join(),"physical signed mask");
 ok(Y===(R-1n)*(H-rev(H))-99n*F,"recentered transfer");
 ok([n,Y,Z,V].every(x=>x!==rev(x)),"four safe rows");
 }
 ok(((val(dm)-val(d))/(R-1n))%9n===2n,"changed mod9");
 ok(!run(start,q.slice(1,s-3)).length,"full exterior cap rejects G");
 const half=q.slice(0,L/2),end=[15,14,13,3];ok(half.slice(-5).join()===[15,14,13,3,14].join(),"actual true-center overlap tail");ok(same(trueEnd(run(Hport,half.slice(-5))),[[4,0,0]]),"actual center suffix closes conditionally");
 log("PASS s="+s+" k="+k+" both actual aliases, exact signed transfer and retention; no G ancestry");
}
}
run25(console.log);
