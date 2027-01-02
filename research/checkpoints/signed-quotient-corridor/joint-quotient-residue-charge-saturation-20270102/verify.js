function audit() {
  const mod=(x,m)=>((x%m)+m)%m;
  const gcd=(a,b)=>b?gcd(b,a%b):a;
  const pow=(a,e,m)=>{let x=1%m;while(e){if(e%2)x=x*a%m;a=a*a%m;e=Math.floor(e/2)}return x};
  const reverse=n=>BigInt(n.toString().split("").reverse().join(""));
  function charge(n) {
    const a=(n/11n).toString().split("").reverse().map(Number);
    let c=0,C=0;
    for(let i=0;i<=a.length;i++){c=Math.floor(((a[i]||0)+(a[i-1]||0)+c)/10);C+=c}
    return C;
  }
  function make(m,k,h,J,p,anchors,Lextra) {
    const M=11*m;
    let d=1;while(pow(10,d,M)!==1)d++;
    const s=Math.ceil((M-1)/9),i0=d*Math.ceil((J+2)/d);
    const last=i0+(s-1)*d+1;
    const L=2*(last+2*p+3)+2+Lextra;
    const a=Array(L).fill(0);a[L-1]=1;
    if(anchors)for(let j=0;j<p;j++){const i=last+2+2*j;a[i]=5;a[L-1-i]=5}
    let x=11*k,y=11*h;
    for(let i=0;i<L;i++)if(a[i]){x=mod(x-a[i]*pow(10,i,M),M);y=mod(y-a[i]*pow(10,L-1-i,M),M)}
    const w=pow(10,L-1,M),v=pow(10,L-2,M);
    let beta=-1,alpha=-1;
    for(let b=0;b<M;b++){let z=mod(x-10*b,M);if(mod(w*z+v*b-y,M)===0){alpha=z;beta=b;break}}
    if(beta<0)throw Error("incompatible");
    for(let j=0;j<s;j++){a[i0+j*d]=Math.min(9,alpha);alpha-=a[i0+j*d];a[i0+j*d+1]=Math.min(9,beta);beta-=a[i0+j*d+1]}
    if(alpha||beta)throw Error("capacity");
    const n=BigInt(a.slice().reverse().join("")),r=reverse(n),next=n+r;
    let c=0,D=0;
    for(let i=0;i<L;i++){c=Math.floor((a[i]+a[L-1-i]+c)/10);D+=c}
    const expected=anchors?2*p:0;
    if(n%11n||r%11n||n/11n%BigInt(m)!==BigInt(k)||r/11n%BigInt(m)!==BigInt(h)||next.toString().length!==L||D!==expected||charge(n)<J||charge(next)<J||n===r||((next===reverse(next))===anchors))throw Error("audit failed");
    return {n,next,L,D,C:charge(n),Cp:charge(next)};
  }
  let count=0,pairs=0,maxL=0;
  for(let m=1;m<=31;m++)if(gcd(m,10)===1)for(let k=0;k<m;k++)for(let h=0;h<m;h++)if(mod(k-h,gcd(m,9))===0){
    const J=1+(k+3*h)%13,p=1+(k+h)%7,extra=(k+h)%3;
    const x=make(m,k,h,J,p,false,extra),y=make(m,k,h,J,p,true,extra);
    if(x.L!==y.L||x.next===y.next||x.D%p!==y.D%p)throw Error("pair");
    pairs++;count+=2;maxL=Math.max(maxL,x.L);
  }
  for(let j=0;j<60;j++){const m=[37,63,101,121,143,199][j%6],k=(j*17+7)%m,h=mod(k+gcd(m,9)*(j+2),m);const J=30+j%20,p=11+j%7;
    const x=make(m,k,h,J,p,false,j%2),y=make(m,k,h,J,p,true,j%2);
    if(x.L!==y.L||x.D%p!==y.D%p)throw Error("larger pair");pairs++;count+=2;maxL=Math.max(maxL,x.L);
  }
  return {pairs,transitions:count,maxL};
}
console.log(JSON.stringify(audit()));
