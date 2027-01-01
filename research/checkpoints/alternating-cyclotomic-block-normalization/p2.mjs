const Q=100,p=2,R=[1,10,100,1000,10000],N=4*1000000,id=(h,A,U,W)=>h*1000000+A*10000+U*100+W,dec=i=>[Math.floor(i/1000000),Math.floor(i/10000)%100,Math.floor(i/100)%100,i%100],r2=x=>10*(x%10)+Math.floor(x/10),rev=(n,w=0)=>Number(String(n).padStart(w,"0").split("").reverse().join("")),S=U=>(99-U)*100+U,ck=(x,s)=>{if(!x)throw Error(s)};
const edges=new Uint32Array(N), color=new Uint8Array(N);let counts={states:0,valid:0,flat:0,growth:0,absorb:0,bodyDegenerate:0,WOverflow:0,alignmentFail:0};
for(let h=0;h<4;h++)for(let U=0;U<100;U++){let T=R[h],x=S(U)%T,k=Math.floor((U+T*(r2(U)+1))/101),V=U+T*(r2(U)+1)-101*k;
for(let A=10;A<100;A++)for(let W=0;W<100;W++){counts.states++;if(V>=100){counts.bodyDegenerate++;continue}let H=A*T+x,H1=H+T*(r2(W)+1)-k,W1=W+rev(H,2+h)-100*k;
if(W1<0||W1>=100){counts.WOverflow++;continue}let g=H1>=100*T?1:0,T1=T*(g?10:1),h1=h+g;
ck(H1>=10*T1&&H1<100*T1,"head width");if(H1%T1!==S(V)%T1){counts.alignmentFail++;continue}
let A1=Math.floor(H1/T1);counts.valid++;if(g)counts.growth++;else counts.flat++;
if(h1===4){h1=0;counts.absorb++}
let from=id(h,A,U,W),to=id(h1,A1,V,W1);edges[from]=to+1;
}}
let cycles=[],longest=0,done=0;
for(let h=0;h<4;h++)for(let A=10;A<100;A++)for(let U=0;U<100;U++)for(let W=0;W<100;W++){let v=id(h,A,U,W);if(color[v])continue;let path=[];while(color[v]===0&&edges[v]){color[v]=1;path.push(v);v=edges[v]-1}
if(color[v]===1){let k=path.indexOf(v);ck(k>=0,"local DFS");cycles.push(path.slice(k).map(dec))}
if(!edges[v])color[v]=2;for(const x of path)color[x]=2;longest=Math.max(longest,path.length);done+=path.length;
}
function num(h,A,U,W,j){let H=BigInt(A*R[h]+S(U)%R[h]),n=H;for(let i=1;i<j;i++)n=n*100n+BigInt(i===j-1?W:i%2?99-U:U);return n}
const rb=n=>BigInt(String(n).split("").reverse().join(""));
let verified=[];for(const cy of cycles){let n=num(...cy[0],7),j=7,g=0,abs=0,safe=true;let hist=[];for(let i=0;i<cy.length;i++){let q=cy[i],q1=cy[(i+1)%cy.length];ck(n===num(...q,j),"cycle lift");safe&&=n!==rb(n);let nn=n+rb(n);if(String(nn).length>String(n).length){g++;if(q[0]===3){j+=2;abs++}}ck(nn===num(...q1,j),"step lift");hist.push([q,String(n)]);n=nn}verified.push({len:cy.length,g,abs,safe,first:cy[0],hist})}
console.log(JSON.stringify({counts,cycles:cycles.length,longest,done,verified}));
