/* Exact representative BigInt checks; no search or Lean execution. */
function main(log){
 const eq=(x,y,m)=>{if(x!==y)throw Error(m+": "+x+" != "+y)}, ok=(x,m)=>{if(!x)throw Error(m)};
 const val=a=>a.reduceRight((z,d)=>10n*z+BigInt(d),0n), digits=n=>[...String(n)].reverse().map(Number), rev=n=>BigInt([...String(n)].reverse().join("")), T=n=>n+rev(n);
 const pow=k=>10n**BigInt(k);
 function carries(q){let c=0;return q.map(x=>c=Math.floor((x+c)/10))}
 function normalize(H,s,sign,L){const a=digits(H),w=Array(L).fill(0);a.forEach((x,i)=>{w[i]+=sign*x;w[i+s]+=x});const c=carries(w);return {c,E:val([...c].reverse())/10n}}
 const pref=(n,k)=>String(n).slice(0,k), suf=(n,k)=>String(n).slice(-k);
 for(const s of [22,26,42,82])for(const pattern of [0,1,2]){
 const h=(s-4)/2,L=3*s-2,u=s+1,R=pow(s),M=pow(u)+1n;
 const e=Array.from({length:s},(_,j)=>Number(j%2===1&&j<=s-5&&![3,7,h,s-7,s-11].includes(j)));
 const a=Array(s-3).fill(0);
 for(let j=0;j<h;j++){a[j]=10;a[s-4-j]=9+9*e[j]+3*(-1)**j-10}
 for(const [j,x] of [[1,8],[2,12],[3,6],[6,9],[7,6]]){a[j]=x;a[s-4-j]=9+9*e[j]+3*(-1)**j-x}
 a[h]=3;
 for(let j=10;j<h;j+=2)if(pattern===1||(pattern===2&&j%4===0)){a[j]=11;a[s-4-j]=1}
 const p=[...a,6,12,6,...a.slice().reverse()],q=Array(L).fill(0);
 p.forEach((x,i)=>{q[i]+=x;q[i+u]+=x});
 ok(q.every((x,i)=>x>=0&&x<=18&&x===q[L-1-i]),"raw");
 const C=carries(q),B=carries(p);
 eq(C.join(),Array.from({length:L},(_,i)=>(B[i]||0)+(B[i-u]||0)).join(),"positive carry gate");
 const t=e.map((x,j)=>9+10*x-e[(j+s-1)%s]),d=Array(L).fill(0);
 for(let j=0;j<s;j++){
 const b=(L-1-j)%s;if(j>b)continue;
 const ix=[];for(let i=j;i<L;i+=s)ix.push(i);
 const lo=ix.map(i=>Math.max(0,q[i]-9)),hi=ix.map(i=>Math.min(9,q[i]));
 let left=t[j]-lo.reduce((x,y)=>x+y,0);
 ok(left>=0,"lower interval");
 ix.forEach((i,k)=>{const dd=lo[k]+Math.min(left,hi[k]-lo[k]);left-=dd-lo[k];d[i]=dd;d[L-1-i]=q[i]-dd});
 eq(left,0,"upper interval");
 }
 eq(d.slice(-1)[0],1,"leading");
 const dm=d.slice();for(const [i,k] of [[4,-1],[s+4,1],[L-5,1],[L-5-s,-1]])dm[i]+=k;
 const Y=val(q),P=val(p),Z=T(Y),V=T(Z);
 eq(Y,M*P,"literal switch");eq(Z,M*T(P),"retention");eq(Z%M,0n,"retains");ok(V%M!==0n,"next loses");
 eq(pref(Y,6),"109271","Y prefix");eq(pref(Z,6),"201972","Z prefix");eq(suf(Z,6),"280191","Z suffix");eq(pref(V,3),"393","V prefix");eq(suf(V,6),"559293","V suffix");
 for(const ds of [d,dm]){
 ok(ds.every((x,i)=>x>=0&&x<=9&&x+ds[L-1-i]===q[i]),"actual digit split");
 eq(Array.from({length:s},(_,j)=>ds.reduce((z,x,i)=>z+(i%s===j?x:0),0)).join(),t.join(),"terminal integration");
 const n=val(ds),H=n/(R-1n);
 eq(n%(R-1n),0n,"minus factor");eq(T(n),Y,"actual switch");ok(P>H,"quotient growth");
 eq(String(n).length,L,"width");eq(String(H).length,2*s-2,"quotient width");
 const {c,E}=normalize(H,s,-1,L);
 eq(c.join(),Array.from({length:L},(_,i)=>i<s?-1:i<2*s?-e[i-s]:0).join(),"physical borrows");
 eq(T(n),(R-1n)*(H-rev(H))-99n*E,"recentered minus");
 ok([n,Y,Z,V].every(x=>x!==rev(x)),"four safe rows");
 }
 eq(((val(dm)-val(d))/(R-1n))%9n,2n,"changed mod9");
 eq(String(Y).length,L+1,"growth width");
 const {c,E}=normalize(P,u,1,L+1);
 ok(c.every(x=>x===0),"carry-free target");
 eq(T(Y),M*(P+rev(P))-99n*E,"recentered plus");
 const J=T(P),jd=digits(J);eq(jd[0]+jd[u],10,"next overlap");
 log(`s=${s},pattern=${pattern},spikes=${e.reduce((x,y)=>x+y,0)} PASS`);
 }
}
main(console.log);
