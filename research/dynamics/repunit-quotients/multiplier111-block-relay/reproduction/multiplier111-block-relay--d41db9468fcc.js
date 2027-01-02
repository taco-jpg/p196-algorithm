// Exact arithmetic receipt accompanying the 111-block relay note.
// Exhausts the arbitrary-tape pair gates and checks the finite RLE carry loops.
const B=1000n, p=n=>B**BigInt(n), U=n=>(p(n)-1n)/999n;
const A=(x,m)=>{if(!x)throw Error(JSON.stringify(m))};
const R=x=>BigInt(String(x).split('').reverse().join(''));
const T=x=>x+R(x), safe=x=>x!==R(x);
const cat=x=>x===9?1:2;
const ds=x=>String(x).padStart(3,'0').split('').reverse().map(Number);
function conv(d){let c=[0],out=[];for(let i=0;i<d.length+2;i++){let s=(d[i]||0)+(d[i-1]||0)+(d[i-2]||0)+c[i];out.push(s%10);c.push(Math.floor(s/10))}return {c,out}}
function gate(u,v,e){let x=ds(u),y=ds(v),h=e,g=[];for(let i=0;i<3;i++){let q= y[i]+(i?y[i-1]:x[2])+(i>1?y[i-2]:x[i+1])+h;h=Math.floor(q/10);g.push(h)}return g}
for(let a=5;a<=9;a++)for(let b=5;b<=9;b++){
 A(gate(100*a+9,100*b+9,1).join('')==='111',['K0 pair',a,b]);
 A(gate(891+11*a,891+11*b,cat(a)).join('')===String(cat(b)).repeat(3),['K1 pair',a,b]);
}
for(let u of [909,990]){
 let q=conv(ds(u));A(q.c.slice(1).join('')==='00111',['initial/terminal group',u,q.c]);
}
let checks=0;
function Cword(w){return w.reduce((s,x)=>s*B+BigInt(x),0n)}
function checkTwo(w){
 let m=w.length,c=Cword(w),e=Cword(w.map(cat)),k0=100n*c+9n*U(m),k1=11n*c+891n*U(m),k2=1210n*c-99n*U(m);
 let n0=111n*k0,n1=1110n*k1,n2=111n*k2;
 let q0=conv(String(k0).split('').reverse().map(Number)).c,q1=conv(String(k1).split('').reverse().map(Number)).c;
 A(BigInt(q0.slice(1).join(''))===111n*U(m),'K0 actual carry');
 A(BigInt(q1.slice(1).join(''))===111n*(100n*e-99n*U(m)),'K1 actual carry');
 A(T(n0)===n1&&T(n1)===n2&&[n0,n1,n2].every(safe),'literal two');
 checks++;
 return {c,k2,n2};
}
for(let len=0;len<=3;len++){let end=5**len;for(let w=0;w<end;w++){let h=[],v=w;for(let i=0;i<len;i++){h.push(5+v%5);v=Math.floor(v/5)}checkTwo([9,...h,...h.slice().reverse(),9]);for(let z=5;z<=9;z++)checkTwo([9,...h,z,...h.slice().reverse(),9])}}
function groups(c,m){return Array.from({length:m},(_,i)=>c.slice(3*i+1,3*i+4).join(''))}
for(let a=1;a<=4;a++)for(let b=1;b<=4;b++){
 let w=[9,...Array(a).fill(6),...Array(b).fill(7),...Array(a).fill(6),9],m=w.length,{c,k2,n2}=checkTwo(w);
 let q2=conv(String(k2).split('').reverse().map(Number)).c;
 let gs=['011','111'];for(let i=2;i<m-1;i++)gs.push(String(111*(w[i-1]-5)-Number(w[i-1]===7&&w[i]===6)));gs.push(String(111*(w[m-2]-5)+Number(w[m-2]===6)));
 A(groups(q2,m).join(',')===gs.join(',')&&q2.slice(3*m+1).join('')==='1000','K2 carry groups');
 let D=c-905n*U(m)+p(m)-3n*p(m-1)-4n-9n*B*U(a);
 A(BigInt(q2.slice(1,-1).join(''))===111n*D,'K2 quotient carry exact');
 A(R(k2)===1210n*c+8910n*U(m)-99n*(p(m-1)+1n),'K2 reversal');
 let k3=2321n*c-495n*U(m)+198n*(p(m-1)+1n)+891n*B*U(a),n3=111n*k3;
 let word='20605'+'444'.repeat(a-1)+'446'+'767'.repeat(b-1)+'766'+'336'.repeat(a-1)+'342592';
 A(String(k3)===word&&T(n2)===n3&&safe(n3),'K3');
 let q3=conv(String(k3).split('').reverse().map(Number)).c;
 let g3=['011','111',...Array(a-1).fill('111'),'112',...Array(b-1).fill('222'),'211',...Array(a-1).fill('111'),'111'];
 A(groups(q3,m).join(',')===g3.join(',')&&q3.slice(3*m+1).join('')==='0000','K3 carry groups');
 A(T(n3)%111n===12n,'fourth residue');
}
// These three group gates make repetition exact: input block and preceding block,
// entering carry, and all three emitted carries are independently checked.
for(let [u,e] of [[336,1],[444,1],[767,2]])A(gate(u,u,e).join('')===String(e).repeat(3),'repeat K3');
console.log('PASS',checks,'literal tapes, 25+25 arbitrary-tape pair gates, 16 exact one-island cases, repeat groups; no perpetual claim');
