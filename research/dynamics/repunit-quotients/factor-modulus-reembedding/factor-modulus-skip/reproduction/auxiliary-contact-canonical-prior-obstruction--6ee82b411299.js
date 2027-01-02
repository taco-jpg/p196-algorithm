'use strict';
const assert=require('node:assert/strict'),pow=n=>10n**BigInt(n),R=n=>BigInt(n.toString().split('').reverse().join('')),Phi=n=>pow(n.toString().length)+n-R(n);
const cap=":4667<9@@=02:A70B65B4B>9>@95:6571<:A8028@66?579>0=<",q=[...cap].map(x=>x.charCodeAt(0)-48).concat(Array(4).fill(9)),ds=q.map(x=>x-9),D0=BigInt(ds.map(x=>Math.max(x,0)).join('')+ds.map(x=>Math.max(-x,0)).reverse().join('')),aux=[D0];for(let i=0;i<12;i++)aux.push(Phi(aux[i]));
let M=aux[11]+1n,Mf=aux[12]+1n,j=String(M).length,m=ds.length*2,delta=ds.concat(ds.slice().reverse().map(x=>-x));
assert.equal(j,113);
function run(p){
 const Q=pow(p),w=p+j,T=M*(Q-1n),T0=(aux[10]+1n)*(Q-1n),P=(Mf+99n*M)*(Q-1n)-1000n*Q+100n,td=[...T.toString()].reverse().map(Number),t0=[...T0.toString()].reverse().map(Number),pd=[...P.toString()].reverse().map(Number);assert.equal(t0.length,w);
 let layer=new Set([Array(12).fill(0).join(',')]),counts=[];
 for(let i=0;i<64;i++){let hi=w-1-i,nx=new Set;
  for(let key0 of layer){let [cl,ch,kl,kh,s1,s2,t1,t2,d1,d2,pl,ph]=key0.split(',').map(Number);
   for(let kn=-4;kn<=4;kn++){
    let si=s2-d2+kl-(pd[i]||0)-10*kn;if(si< -10||si>9)continue;
    for(let hn=0;hn<=1;hn++){let diff=si+hn;if(diff< -9||diff>9)continue;let ti=-diff-cl;
     let hp,hconst;if(i===0){hp=w+1;hconst=ti;}else if(i===1){hp=w;hconst=ti;}else{hp=w+1-i;let dH=i-2<m?d2+delta[i-2]:0;hconst=ti-t2+dH;}
     let hnK=(pd[hp]||0)+10*kh-hconst;if(hnK< -4||hnK>4)continue;
     for(let b=0;b<=9;b++){let a=b+diff;if(a<0||a>9||i===0&&b===0)continue;if(+(b+hn>td[hi])!==ch)continue;let cn=+(a+cl>td[i]),lhi=td[hi]+10*ch-b-hn;if(i===0&&(a+lhi)%10!==0)continue;
      for(let pn=-3;pn<=3;pn++){
       let dp=a-t0[hi]-pl+10*pn;if(dp< -t0[hi]||dp>t0[i])continue;let phn=10*ph+dp+b-t0[i];if(phn< -3||phn>3)continue;let pb=Math.max(i===0?1:0,-dp),pa=pb+dp;if(pb>t0[hi]||pa>t0[i])continue;
       let dl=i<m?Math.max(0,-delta[i]):0,dh=i<m?Math.min(9,9-delta[i]):0;for(let dv=dl;dv<=dh;dv++)nx.add([cn,hn,kn,hnK,si,s1,ti,t1,dv,d1,pn,phn].join(','));
      }
     }
    }
   }
  }
  layer=nx;counts.push(layer.size);if(!layer.size)break;
 }
 assert.equal(counts.length,64);assert.equal(counts[63],0);return counts
}
let first=run(116);for(let p of [117,120,200])assert.deepEqual(run(p),first);
console.log(JSON.stringify({firstEmptyPair:63,counts:first,max:Math.max(...first),independentBoundarySamples:[116,117,120,200],pScope:"p>=116 from fixed boundary digits"}));
