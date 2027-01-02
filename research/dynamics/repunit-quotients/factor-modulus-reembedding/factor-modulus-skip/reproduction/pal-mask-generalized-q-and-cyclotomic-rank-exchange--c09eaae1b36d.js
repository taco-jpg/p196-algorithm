const x=10n,R=n=>BigInt([...String(n)].reverse().join("")),f=n=>n+R(n);function assert(c,m){if(!c)throw Error(m)};let qcases=0,cyccases=0,rows=0;
for(let a=2;a<=15;a++)for(let j of [a+3,a+7])for(let h of [a+4,a+6]){let half="0".repeat(j)+"1".repeat(h)+"0".repeat(a+3)+"1".repeat(a+4),s=half+[...half].reverse().join(""),M=s.length+1,S=BigInt(s),A=BigInt("2".repeat(a)),C=x**BigInt(a)-1n,N=A*(x**BigInt(M)-1n)+9n*C*S,H=11n*x**BigInt(M+a-1)-11n*x**BigInt(M+a-1-j),N2=H+9n*(2n*x**BigInt(a)+9n)*S,N3=H+99n*(2n*x**BigInt(a)-1n)*S-99n;
assert(f(N)===N2&&f(N2)===N3,"Q forward");
assert(String(N).length===M+a&&String(N2).length===M+a+1&&String(N3).length===M+a+1,"Q widths");
for(let q of [N,N2,N3]){assert(q!==R(q),"Q safety");rows++}
for(let d0 of [0,3,7]){let l=a-2,half2=Array.from({length:Math.floor(l/2)},(_,i)=>String((i+d0)%10)).join(""),W=half2+(l%2?"8":"")+[...half2].reverse().join(""),Cp=BigInt("1"+String(d0+2)+W+String(d0))+1n,Mp=M+a-2,Q=100n*(x**BigInt(Mp)-1n)+90n*Cp*S;assert(f(Q)===N3&&Q!==R(Q)&&String(Q).length===M+a+1,"Q alias");qcases++;rows++}}
for(let u=4;u<=12;u++)for(let j of [3*u+1,4*u+3])for(let h of [4*u,6*u]){let rho=x**BigInt(2*u)-x**BigInt(u)+1n,c=3*u,z=Array(c).fill(0);z[0]=1;z[c-1]=-1;z[2*u-1]=z[2*u]=1;z[u-1]=z[u]=-1;let d=Array(c).fill(4);for(let i=0;i<c/2;i++){let k=c-1-i;if(i===k){assert(z[i]===0,"center");continue}d[k]=4+z[i]}let C=BigInt([...d].reverse().join(""))+1n;assert(C+x**BigInt(c)-R(C-1n)===11n*x**BigInt(u-1)*rho,"rho cap");
let half="0".repeat(j)+"1".repeat(h)+"0".repeat(4*u)+"1".repeat(4*u),s=half+[...half].reverse().join(""),S=BigInt(s),M=s.length+1,Sp=rho*S,sp=String(Sp).padStart(M+2*u-1,"0");
assert(!sp.match(/[^01]/)&&sp===[...sp].reverse().join(""),"rho mask");
assert(sp.match(/(0+|1+)/g).every(r=>r.length>=u),"rho runs");
let A=BigInt("2".repeat(3*u-1)),Ap=BigInt("3".repeat(u-1)),Cp=BigInt("4".repeat(u)),N=A*(x**BigInt(M)-1n)+9n*C*S,Np=Ap*(x**BigInt(M+2*u)-1n)+9n*Cp*Sp,F=f(N);
assert(F===f(Np)&&String(N).length===M+3*u-1&&String(Np).length===String(N).length,"rho exact");
for(let q of [N,Np,F]){assert(q!==R(q),"rho safe");rows++}cyccases++}
console.log({status:"PASS",qcases,cyccases,rows});