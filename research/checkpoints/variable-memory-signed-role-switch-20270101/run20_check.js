function check(log) {
 const ok=(x,m)=>{if(!x)throw Error(m)}, eq=(x,y,m)=>ok(x===y,m+" "+x+" != "+y);
 const val=a=>a.reduceRight((z,d)=>10n*z+BigInt(d),0n), pow=k=>10n**BigInt(k), rev=n=>BigInt([...String(n)].reverse().join("")), T=n=>n+rev(n);
 const carry=q=>{let c=0;return q.map(x=>c=Math.floor((x+c)/10))};
 const digits=n=>[...String(n)].reverse().map(Number);
 const key=st=>[...new Set(st.map(x=>x.join(",")))].sort().join(";");
 function G(st,v){let out=[];for(const [p,a,b] of st)for(const d of [0,1])for(let r=0;r<=18;r++){const c=Math.floor((r+a)/10);if(Math.floor((p+d)/10)===b&&r+a+p+d===v+10*(b+c))out.push([r,c,d])}return [...new Map(out.map(x=>[x.join(","),x])).values()]}
 const S=[[9,0,1]], A=[[3,0,0],[2,0,1],[12,1,1],[13,1,0]], B=[[6,0,1],[17,1,0],[7,0,0],[16,1,1]];
 eq(key(G(S,9)),key(S),"9 forced fixed port");
 for(let v=10;v<=18;v++)eq(G(S,v).length,0,"high first deviation");
 let st=S;for(const v of [8,12,6,10,10,9,6,10,8,12,6])st=G(st,v);
 eq(key(st),key(A),"redesigned prefix");
 eq(key(G(A,10)),key(B),"A to B");eq(key(G(B,10)),key(A),"B to A");eq(G(B,3).length,0,"all10 folded center gate");
 let alt=A;for(const v of [11,10,11,10,11,3])alt=G(alt,v);
 eq(key(alt),key([[3,0,1],[13,1,1]]),"three stock changes reach center");
 eq(G(alt,1).length,0,"complement port rejects");
 log("PASS exact local inverse transitions, no seed search");
 for(const [s,stock] of [[34,false],[42,true]]){
  const h=(s-4)/2,u=s+1,L=3*s-2,R=pow(s),M=pow(u)+1n;
  const e=Array.from({length:s},(_,j)=>Number(j%2===1&&j<=s-5&&![3,7,11,h,s-7,s-11,s-15].includes(j)));
  const a=Array(s-3).fill(0), edits={1:8,2:12,3:6,6:9,7:6,9:8,10:12,11:6};
  for(let j=0;j<h;j++){a[j]=stock&&[h-5,h-3,h-1].includes(j)?11:(edits[j]??10);a[s-4-j]=9+9*e[j]+3*(-1)**j-a[j]}
  a[h]=3;const p=[...a,6,12,6,...a.slice().reverse()],q=Array(L).fill(0);
  p.forEach((x,i)=>{q[i]+=x;q[i+u]+=x});
  ok(q.every((x,i)=>x>=0&&x<=18&&x===q[L-1-i]),"true raw tape");
  const C=carry(q),D=carry(p);
  eq(C.join(),q.map((_,i)=>(D[i]||0)+(D[i-u]||0)).join(),"positive terminal gate");
  const t=e.map((x,j)=>9+10*x-e[(j+s-1)%s]),d=Array(L).fill(0);
  for(let j=0;j<s;j++){
   const b=(L-1-j)%s;if(j>b)continue;
   const ix=[];for(let i=j;i<L;i+=s)ix.push(i);
   const lo=ix.map(i=>Math.max(0,q[i]-9)),hi=ix.map(i=>Math.min(9,q[i]));
   let left=t[j]-lo.reduce((z,x)=>z+x,0);ok(left>=0,"lower capacity");
   ix.forEach((i,k)=>{const dd=lo[k]+Math.min(left,hi[k]-lo[k]);left-=dd-lo[k];d[i]=dd;d[L-1-i]=q[i]-dd});eq(left,0,"upper capacity");
  }
  const dm=d.slice();for(const [i,k] of [[4,-1],[s+4,1],[L-5,1],[L-5-s,-1]])dm[i]+=k;
  const Y=val(q),P=val(p),Z=T(Y),V=T(Z);
  eq(Y,M*P,"literal plus rank");eq(Z,M*T(P),"retention");eq(String(Y).length,L+1,"true grown width");
  for(const ds of [d,dm]){
   ok(ds.every((x,i)=>x>=0&&x<=9&&x+ds[L-1-i]===q[i]),"digit split");
   eq(Array.from({length:s},(_,j)=>ds.reduce((z,x,i)=>z+(i%s===j?x:0),0)).join(),t.join(),"minus terminal closure");
   const n=val(ds),H=n/(R-1n);eq(n%(R-1n),0n,"minus factor");eq(T(n),Y,"actual switch");
   eq(String(n).length,L,"source width");ok(P>H&&T(P)>P,"quotient growth");
   const w=Array(L).fill(0);digits(H).forEach((x,i)=>{w[i]-=x;w[i+s]+=x});const c=carry(w),E=val(c.slice().reverse())/10n;
   eq(c.join(),Array.from({length:L},(_,i)=>i<s?-1:i<2*s?-e[i-s]:0).join(),"physical overlap borrows");
   eq(T(n),(R-1n)*(H-rev(H))-99n*E,"recentered minus");
   ok([n,Y,Z,V].every(x=>x!==rev(x)),"four safe rows");
  }
  eq(((val(dm)-val(d))/(R-1n))%9n,2n,"mod9 aliases");
  st=S;let stop=0;for(let i=1;i<L/2;i++){st=G(st,q[i]);if(!st.length){stop=i;break}}
  eq(stop,stock?h+1:h,"exact inverse prefix rejection");
  log(`PASS s=${s}, stock=${stock}, spikes=${e.reduce((a,b)=>a+b,0)}, inverse first rejected at ${stop}; true integer factor bridge and both aliases`);
 }
}
check(console.log);
