'use strict';
const rev=n=>BigInt(String(n).split('').reverse().join(''));
const step=n=>n+rev(n);
const pal=n=>n===rev(n);
const assert=(c,m)=>{if(!c)throw Error(m)};
const repeat=(s,n)=>s.repeat(n);
const masks=['11','111','11011','1110111','110011','1011101','1101001011','100111001','101101101','111100001111','1'+'0'.repeat(20)+'11'+'0'.repeat(20)+'1', '11'+'0'.repeat(31)+'11111'+'0'.repeat(31)+'11'];
const caps={5:[1881n,1881n],6:[8613n,3168n],7:[6435n,5346n],9:[2079n,9702n]};
let cases=0,edges=0,maxWidth=0,centers=[0,0],lengths=[];
for(const w of masks){
 assert(w===w.split('').reverse().join('')&&w[0]==='1'&&w.includes('11'),'mask');
 const bits=[...w].reverse().map(Number),m=bits.length-1;
 for(const p of [6,7,9,17]){
  const T=10n**BigInt(p),W=bits.reduce((x,b,j)=>x+BigInt(b)*T**BigInt(j),0n);
  const a=Array(m+2).fill(0);for(let j=1;j<=m;j++)a[j]=bits[j-1]*bits[j];
  const A=a.reduce((x,b,j)=>x+BigInt(b)*T**BigInt(j),0n);
  for(const k of [5,6,7,9]){
   const C=1089n*BigInt(k),D=1089n*BigInt(10-k),n=C*T*W,y=step(n),z=step(y),v=step(z);
   const width=p*(m+1)+4;
   assert(y===(C*T+D)*W,'first');
   assert(rev(y)===y-99099n*(A/10n),'exact reverse first');
   assert(z===2n*y-99099n*(A/10n),'second');
   const qdigits=Array(width).fill(0);
   const put=(v,j)=>{for(const [i,c] of [...String(v)].reverse().entries()){qdigits[j+i]+=Number(c);}};
   for(let j=0;j<=m+1;j++){
    const low=bits[j]||0,high=bits[j-1]||0;
    if(low&&high){put(880n,p*j);qdigits[p*j-1]++;qdigits[p*j+4]++;}
    else if(low||high)put(caps[k][high?1:0],p*j);
   }
   assert(qdigits.every(x=>x>=0&&x<=9),'pal digits');
   assert(qdigits[width-1]===Math.floor(Number(caps[k][1])/1000),'true pal width');
   assert(qdigits.every((x,i)=>x===qdigits[width-1-i]),'pal digit reflection');
   const P=BigInt(qdigits.slice().reverse().join(''));
   assert(v===11n*P&&step(10n*P)===v,'common original next');
   assert([n,y,z,v,10n*P].every(x=>x>0n&&!pal(x)),'whole safe');
   assert([n,y].every(x=>String(x).length===width)&&String(z).length===width+1&&String(10n*P).length===width+1,'true widths');
   // Independent raw-coefficient and actual center check on original n2.
   const d=[...String(z)].reverse().map(Number);
   for(let i=0;i<d.length;i++)assert(d[i]+d[d.length-1-i]===(qdigits[i]||0)+(qdigits[i-1]||0),'full raw/center');
   centers[d.length%2]++;cases++;edges+=4;maxWidth=Math.max(maxWidth,String(v).length);
  }
 }
}
console.log(JSON.stringify({status:'PASS',cases,actualEdges:edges,maxWidth,evenOddCenters:centers}));
