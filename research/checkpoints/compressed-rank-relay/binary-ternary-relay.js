const p=n=>10n**BigInt(n), U=n=>(p(n)-1n)/9n, R=n=>BigInt(String(n).split('').reverse().join('')), f=n=>n+R(n);
const z=n=>'0'.repeat(n), ones=n=>'1'.repeat(n), twos=n=>'2'.repeat(n);
const eq=(x,y,msg)=>{if(x!==y)throw Error(msg+' '+x+' != '+y)};
let cases=0,clocks=0,columns=0;
for(const a of [6,7,8,9,12,20,35])for(const b of [6,7,8,9,10,16,27,40]){
  let m=2*a+b,H=p(m-1),X=p(a-2),M=p(b)-1n;
  let W=BigInt('1'+z(a)+ones(b)+z(a-1)), W1=BigInt('1'+z(a-2)+'10'+ones(b-2)+'01'+z(a-2)+'1');
  let E=BigInt('2'+z(a-3)+'121'+twos(b-3)+'101'+z(a-2)+'2');
  let n0=99n*H+110n*X*M,n1=99n*(H+1n)+10010n*X*M,n2=198n*(H+1n)+20009n*X*M,np=198n*(H+1n)+120010n*X*M,n3=1089n*(H+1n)+219989n*X*M;
  eq(n0,99n*W,'binary');eq(n1,99n*W1,'pal binary');eq(np,99n*E,'ternary');
  eq(R(n0),99n+9900n*X*M,'R0');eq(R(n1),99n*(H+1n)+9999n*X*M,'R1');eq(R(n2),891n*(H+1n)+199980n*X*M,'R2');eq(R(np),891n*(H+1n)+99979n*X*M,'Rp');
  eq(f(n0),n1,'f0');eq(f(n1),n2,'f1');eq(f(n2),n3,'f2');eq(f(np),n3,'fp');
  const ns=[n0,n1,n2,np,n3],ws=[m+1,m+1,m+2,m+2,m+3];
  ns.forEach((n,i)=>{eq(String(n).length,ws[i],'width');if(n===R(n))throw Error('pal');});
  const fold=n=>{let s=String(n),q=[];for(let i=0;i<s.length;i++)q.push(+s[i]+ +s[s.length-1-i]);return q;};
  let q=fold(n2),qp=fold(np);q.forEach((v,i)=>eq(v,qp[i],'same fold'));columns+=q.length;
  cases++;clocks+=4;
}
text({status:'PASS',cases,clocks,columns});
