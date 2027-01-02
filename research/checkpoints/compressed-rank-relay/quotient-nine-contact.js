const rev=n=>BigInt(String(n).split('').reverse().join(''));
const assert=(b,msg)=>{if(!b)throw Error(msg)};
let cases=0,clocks=0,cols=0;
for(let h of [5,6,7,8,9,12,16,25,40,64]){
  const X=10n**BigInt(h),A=[270n,430n,750n,1500n,5500n,11000n,11000n],B=[-70n,-30n,50n,-10n,990n,880n,9680n],C=[61n,23n,-53n,4n,-55n,0n,11n];
  const a=[160n,320n,750n,4000n,5500n,0n,11000n],b=[40n,80n,-60n,1000n,-110n,8800n,8690n],c=[-38n,-76n,57n,-59n,55n,11n,11n];
  const ns=A.map((v,i)=>v*X*X+B[i]*X+C[i]),ws=[2*h+3,2*h+3,2*h+3,2*h+4,2*h+4,2*h+5,2*h+5];
  for(let i=0;i<7;i++){assert(ns[i]!==rev(ns[i]),'pal '+h+','+i); assert(String(ns[i]).length===ws[i],'width');assert(rev(ns[i])===a[i]*X*X+b[i]*X+c[i],'reverse');if(i<6){assert(ns[i]+rev(ns[i])===ns[i+1],'step');clocks++;}cols+=ws[i];}
  const P=BigInt('1'+'0'.repeat(h)+'88'+'0'.repeat(h)+'1'),p=10n*P;
  assert(P===1000n*X*X+880n*X+1n,'P value');assert(P===rev(P),'P pal');assert(p!==rev(p)&&rev(p)===P&&p+rev(p)===ns[6],'pal1 alias');assert(String(p).length===ws[6],'alias width');clocks++;cases++;
}
text({status:'PASS',cases,clocks,cols});
