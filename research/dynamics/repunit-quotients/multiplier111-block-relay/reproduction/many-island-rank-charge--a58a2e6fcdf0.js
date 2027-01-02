// Exact physical rank-period charge for the multiplier-111 block relay.
const A=(x,m)=>{if(!x)throw Error(JSON.stringify(m))};
const coeff=(c,r)=>2321*c-495+891*r;
const k=(c,r)=>Math.floor((coeff(c,r)-1)/999),z=(c,r)=>coeff(c,r)-999*k(c,r);
const ds=u=>String(u).padStart(3,'0').split('').reverse().map(Number),e=u=>Math.floor(ds(u).reduce((a,b)=>a+b,0)/9);
function gate(u,v,h){let x=ds(u),y=ds(v),g=[];for(let i=0;i<3;i++){let q=y[i]+(i?y[i-1]:x[2])+(i>1?y[i-2]:x[i+1])+h;h=Math.floor(q/10);g.push(h)}return [+g.join(''),h]}
function trans(c,r,c1,r1){
 let u=z(c,r),w=z(c1,r1),delta=k(c,r)-k(c1,r1),v=w+delta;
 A(Math.abs(delta)<=3&&v>=0&&v<1000,'true normalized boundary');
 A(coeff(c1,r1)+k(c,r)===1000*k(c1,r1)+v,'actual quotient');
 let [x,h]=gate(u,v,e(u)),[y,h1]=gate(v,w,h);
 A(h1===e(w)&&gate(w,w,h1)[0]===111*h1,'true physical settle / pump');
 return [x,y,v,u,w];
}
let rows=[],sum=0;
for(let r=1;r<=37;r++){
 for(let c of [6,7])for(let t of [r,r-1]){
  A(z(c,t)>=11&&z(c,t)<=989,'boundary margin');
  A(z(c,t+37)===z(c,t)&&k(c,t+37)===k(c,t)+33,'rank period');
 }
 let l=trans(6,r,7,r-1),h=trans(7,r-1,6,r-1),s=l[0]+l[1]+h[0]+h[1];
 A(JSON.stringify(l)===JSON.stringify(trans(6,r+37,7,r+36))&&JSON.stringify(h)===JSON.stringify(trans(7,r+36,6,r+36)),'periodic true carry groups');
 sum+=s;rows.push({r,l,h,s});
}
A(sum===19906&&sum%37===0&&rows[0].s===656&&(11+rows[0].s)%37===1,'charge');
A(gate(592,342,1)[0]===111&&gate(342,336,1)[0]===111,'true lower boundary');
A(gate(444,605,1)[0]===111,'true upper boundary');
const B=1000n,P=n=>B**BigInt(n),U=n=>(P(n)-1n)/999n,R=n=>BigInt(String(n).split('').reverse().join('')),T=n=>n+R(n);
function make(d,type){
 let a=Array.from({length:d+1},(_,i)=>2+(Math.min(i,d-i)+type)%3),b=Array.from({length:d},(_,i)=>2+(Math.min(i,d-1-i)+type)%2),w=[9];
 for(let j=0;j<d;j++)w.push(...Array(a[j]).fill(6),...Array(b[j]).fill(7));
 w.push(...Array(a[d]).fill(6),9);return w;
}
for(let k0 of [0,1,2])for(let typ of [0,1]){
 let d=1+37*k0,w=make(d,typ),m=w.length,C=w.reduce((s,x)=>s*B+BigInt(x),0n),J=[];
 for(let i=1;i<m;i++)if(w[i-1]===7&&w[i]===6)J.push(m-i);
 A(J.length===d,'rank count');
 let K3=2321n*C-495n*U(m)+198n*(P(m-1)+1n)+891n*(J.reduce((s,j)=>s+U(j),0n)-1n)+33n*BigInt(k0);
 let n=111n*(100n*C+9n*U(m));
 for(let t=0;t<3;t++){A(n!==R(n),'literal safe prior');n=T(n)}
 A(n===111n*K3&&n!==R(n),'exact K3 and safe');
 A(T(n)%111n===12n,'literal fourth residue');
}
console.log(JSON.stringify({status:'PASS',sum,base:rows[0].s,rows,physicalTests:6,scope:'d=1+37k all symmetric 6/7 runs>=2'}));
