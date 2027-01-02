'use strict';
const pow = n => 10n ** BigInt(n);
const rev = n => BigInt(String(n).split('').reverse().join(''));
const padrev = (n,w) => BigInt(String(n).padStart(w,'0').split('').reverse().join(''));
function need(c,m){if(!c)throw Error(m)}
let rows=0, widthrows=0, safe=0, words=0, canonical=0, reblocks=0;
function pal(g,t){if(g===0)return 0n;let h='';for(let i=0;i<Math.ceil(g/2);i++)h+=((i*3+t)%10);return BigInt(h+h.slice(0,Math.floor(g/2)).split('').reverse().join(''))}
for(let j=1;j<=7;j++)for(let r=1;r<=5;r++){
 const e=2*j*r,L=pow(j),R=pow(e),k=(R-1n)/(L+1n),a=L*k,b=a+1n,u=a-1n,eps=11n*R/(10n*L);
 need(a+k+1n===R,'cap balance');
 need(padrev(a,e)===k && padrev(k,e)===a,'cap reversal');
 need(padrev(u,e)+eps===R+k,'borrow cap reversal');
 for(let g=0;g<=9;g++){
  const m=e+g,P=pow(m),U=pow(g),z=2n*k-eps;
  const y=(L*P-1n)*(2n*k*P-z);
  for(const d of [1n,U,pal(g,1)+1n,pal(g,7)+1n]){
   need(0n<d&&d<=U&&padrev(d-1n,g)===d-1n,'pal payload');
   const n=(P-1n)*(a*P+b-d*R);
   const w=k+R*(d-1n)+P+R*P*(U-d)+P*P*u;
   const back=padrev(u,e)+R*(U-d)+P*pow(e-1)+R*P*(d-1n)+P*P*a;
   need(n===w&&rev(n)===back,'literal normalized word');words++;
   need(n+rev(n)===y,'rank birth');rows++;
   need(String(n).length===2*m+e&&String(y).length===2*m+e+1,'true physical widths');widthrows++;
   need(n!==rev(n)&&y!==rev(y),'nonpal');safe+=2;
   if(d===1n){need(n===k*(P-1n)*(L*P-1n),'canonical K');canonical++;}
  }
  if(j===2){
   const S=L*P,R1=R/1000n,a1=(2n*k+2n)/100n,U1=S/R1,d1=U1/50n+9n;
   need(y===(S-1n)*(a1*S+a1-d1*R1),'reblock1');
   const x=a1-1n+R1-padrev(a1-1n,e-3),R2=10n*R1,U2=S/R2;
   const a2=x+1n,b2=a2+R1,d2=22n*U2/100n-1n,yy=(S-1n)*(a2*S+b2-d2*R2);
   need(y+rev(y)===yy&&yy!==rev(yy),'contact reblock'); reblocks++;
  }
 }
}
console.log(JSON.stringify({rows,widthrows,safe,words,canonical,reblocks}));
