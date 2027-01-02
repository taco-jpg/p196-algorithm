// Exact nonuniform block-pal payload F,G relay and pure-XOR reset counterexamples.
const A=(x,m)=>{if(!x)throw Error(JSON.stringify(m))};
const R=n=>BigInt(String(n).split('').reverse().join('')),T=n=>n+R(n),D=x=>String(x).split('').reverse().map(Number);
function literal(u,p){return BigInt(u.flatMap(x=>[1+5*x,0,p]).concat([1]).reverse().join(''))}
function check(u,p){
 let v=u.map((x,i)=>x^(u[i-1]||0)).concat(u.at(-1)),w=u.map((x,i)=>x*(u[i-1]||0)).concat(0),o=v.map((x,i)=>x+w[i]);
 let n=literal(u,p),n1=T(n),n2=T(n1);
 let x1=u.flatMap((_,i)=>[2+5*v[i],p+w[i],p]).concat([2+5*v.at(-1)]);
 let x2=u.flatMap((_,i)=>[4,2*p+o[i],2*p+w[i+1]]).concat([4,1]);
 A(D(n1).join('')===x1.join('')&&D(n2).join('')===x2.join(''),'actual FG formula');
 A(n!==R(n)&&n1!==R(n1)&&n2!==R(n2),'safe FG');
 return {n,v};
}
// Each block literal is an arbitrary independent palindromic binary payload.
// The two constituent carries are forced: first F c1=AND,c2=c3=0; then G c1=XOR,c2=c3=0.
// Boundary u0=u_last=1 and adjacent11 ensure actual first three states nonpal.
let checks=0;
for(let n=1;n<=7;n++)for(let m=0;m<2**n;m++){
 let h=Array.from({length:n},(_,i)=>(m>>i)&1),u=[1,1,...h,...h.slice().reverse(),1,1];
 for(let p=0;p<=4;p++){check(u,p);checks++}
}
let u=[...Array(24).fill(1),...Array(24).fill(0),...Array(24).fill(1)],rows=[];
const expected=[['010100001','606','809'],['01010001','271','575'],['01010001','716','444'],['01010001','585','889'],['0101001','515','829']];
for(let p=0;p<=4;p++){
 let {n,v}=check(u,p),L=String(n).length,cal='',pal=[];
 while(String(n).length<L+3){
   A(cal.length<expected[p][0].length,'exact prescribed finite stopping event');
   let t=T(n);cal+=+(String(t).length>String(n).length);n=t;
   if(n===R(n))pal.push(cal.length);
 }
 let bs=String(n).split('').reverse().join('').match(/.{1,3}/g),a=12,b=36;
 A(v[a]===0&&v[b]===0&&bs[a]!==bs[b],'pure XOR same-symbol obstruction');
 A([cal,bs[a],bs[b]].join(',')===expected[p].join(','),'exact counterexample replay');
 rows.push({p,cal,pal,a:bs[a],b:bs[b]});
}
console.log(JSON.stringify({status:'PASS',checks,rows,scope:'initial pal binary code, p=0..4, pure XOR reset at first3-growth event only'}));
