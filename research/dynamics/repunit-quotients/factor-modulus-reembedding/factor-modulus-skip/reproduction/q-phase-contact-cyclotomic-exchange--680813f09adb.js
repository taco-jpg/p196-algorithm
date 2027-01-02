const x=10n,R=n=>BigInt([...String(n)].reverse().join("")),f=n=>n+R(n);function assert(c,m){if(!c)throw Error(m)};let cases=0,blocks=0,pairs=0;
function run(u,jb,oldBlocks,d,W){let X=x**BigInt(u),rho=X*X-X+1n,nOld=oldBlocks.length,n=nOld+2,Mq=(n+1)*u-1,Ml=(n-1)*u-1,S=BigInt([...oldBlocks].map(q=>q.repeat(u)).join("")),Sp=rho*S,U=(X-1n)/9n,Z=Sp/U,K=11n*(2n*X-1n);
let str=String(Sp).padStart(n*u,"0");assert(str===[...str].reverse().join("")&&!str.match(/[^01]/),"mask");let z=[];for(let i=0;i<n;i++){let b=str.slice((n-1-i)*u,(n-i)*u);assert(b==="0".repeat(u)||b==="1".repeat(u),"block");z.push(Number(b[0]))}
assert(z.slice(0,jb).every(v=>!v)&&z[jb]===1,"outer");
let C=BigInt("1"+String(d+2)+W+String(d))+1n,T=C-X,RL=R(T),Phi=10n*X-R(C-1n);assert(10n*C+Phi===K,"K");
let CLdeg=3*u+1,p=Array(CLdeg+1).fill(0);p[CLdeg]=1;p[3*u]=2;p[2*u+1]=-3;p[2*u]=-3;p[u+1]=3;p[u]=3;p[1]=-2;p[0]=-1;let V=Array(CLdeg).fill(4);V[CLdeg-1]=1;for(let i=0;i<CLdeg-1;i++){let k=CLdeg-2-i;if(i===k){assert(!p[i+1],"center");continue}if(i<k)V[k]=V[i]-p[i+1]}let VL=BigInt([...V].reverse().join("")),CL=VL+1n;assert(10n*CL+10n**BigInt(CLdeg)-R(VL)===rho*K,"CL");
let AL=x**BigInt(2*u+2)+1n,BL=AL+99n,qs=100n*(x**BigInt(Mq)-1n)+90n*C*Sp,ql=AL*x**BigInt(Ml)-BL+90n*CL*S,F=11n*X**BigInt(n+1)-11n*X**BigInt(n-jb+1)-99n+9n*K*Sp;
assert(f(qs)===F&&f(ql)===F,"literal exchange");assert(String(qs).length===(n+1)*u+2&&String(ql).length===String(qs).length&&String(F).length===String(qs).length,"width");
for(let N of [qs,ql,F])assert(N!==R(N),"safe");
let sig=i=>(z[i-1]??0)-(z[i]??0),bet=i=>i<0?0:(i<jb?1:(z[i]??0)),Kr=X/10n;
let val=0n,rev=1n;
for(let i=0;i<=n;i++){let q=T*BigInt(sig(i))+BigInt(sig(i-1))-(i===0?10n:0n),dd=q-BigInt(bet(i-1))+X*BigInt(bet(i));assert(dd>=0n&&dd<X,"digit");
let rr=RL*BigInt(sig(i))+(X-1n)*BigInt(bet(i))+Kr*BigInt(sig(i-1)-bet(i-1)+bet(i))-(i===0?X:0n);
assert(rr===BigInt([...String(dd).padStart(u,"0")].reverse().join("")),"block reverse");
val+=dd*X**BigInt(i);rev+=10n*rr*X**BigInt(n-i);blocks++;if(sig(i)&&sig(i-1))pairs++;}
assert(val+X**BigInt(n+1)===qs/10n&&rev===R(qs),"true top and lower block reverse");
cases++;}
for(let u=4;u<=10;u++)for(let jb=4;jb<=7;jb++)for(let g of [4,5,6]){let half="0".repeat(jb)+"1".repeat(4)+"0".repeat(g)+"1".repeat(6);for(let d of [1,3,7]){let w="5".repeat(u-2);run(u,jb,half+[...half].reverse().join(""),d,w)}}
console.log({status:"PASS",cases,blocks,adjacentTransitionPairs:pairs});