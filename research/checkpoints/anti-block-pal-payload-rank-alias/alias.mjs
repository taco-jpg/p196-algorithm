const ck=(x,s)=>{if(!x)throw Error(s)},fold=n=>{let w=String(n).split("").map(Number),m=w.length>>1;return [w.slice(0,m).map((x,i)=>x+w[w.length-1-i]),w.length%2?2*w[m]:-1]},rev=n=>BigInt(String(n).split("").reverse().join(""));
function make(H,d,p,seed){let h=String(H).length,k=p-h;ck(k>=1,"upper");let half=Array.from({length:Math.ceil(k/2)},(_,i)=>(seed+3*i)%10).join(""),A=half+[...half.slice(0,Math.floor(k/2))].reverse().join(""),D=A+d,B=10n**BigInt(p);return BigInt(H)*B*B+(B-1n-BigInt(D))*B+BigInt(D)}
let seed=137,rand=n=>((seed=Math.imul(seed,1664525)+1013904223>>>0)%n),constant=0,variable=0,invalid=0;
function trial(H,d,x,p,flag){let k=H.length,u=[...d].reverse().map(Number),v=[x,...u,9-x],Q=[...H].map((z,j)=>Number(z)+u[j]-v[j]);Q.push(9-u[k-1],x);
 if(Q[0]<1||Q.some(z=>z<0||z>9)){invalid++;return}
 let Hold=Q.join(""),dold=[...v].reverse().join(""),n=make(Hold,dold,p,rand(10)),m=make(H,d,p+1,rand(10));ck(String(n).length===String(m).length,"width");ck(JSON.stringify(fold(n))===JSON.stringify(fold(m)),"raw alias");ck(n+rev(n)===m+rev(m),"actual alias");if(flag)constant++;else variable++}
for(let k=1;k<=20;k++)for(let a=0;a<10;a++)for(let z=0;z<5;z++){let H=String(1+rand(9))+Array.from({length:k-1},()=>rand(10)).join("");trial(H,String(a).repeat(k),a,k+3+rand(8),true)}
for(let j=0;j<6000;j++){let k=1+rand(20),d=Array.from({length:k},()=>rand(6)+2).join(""),H=String(1+rand(9))+Array.from({length:k-1},()=>rand(10)).join("");trial(H,d,rand(10),k+3+rand(8),false)}
console.log(JSON.stringify({constant,variable,invalid}));