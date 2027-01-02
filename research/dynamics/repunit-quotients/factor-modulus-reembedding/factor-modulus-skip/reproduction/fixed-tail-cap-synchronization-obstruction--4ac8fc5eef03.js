'use strict';
const assert=require('node:assert/strict'),pow=n=>10n**BigInt(n),mod=(x,m)=>((x%m)+m)%m,rev=(x,p=x.toString().length)=>p===0?0n:BigInt(x.toString().padStart(p,'0').split('').reverse().join(''));
function denExp(a,K){while(K>1n&&a%10n===0n){a/=10n;K/=10n}return K.toString().length-1}
let literal=0,modifications=0,e0=0,e1=0,mixed=0;
for(let m=1;m<=5;m++){
  let S=pow(m),tails=new Set([0n,1n,2n,9n,S/10n,S/2n,S-10n,S-2n,S-1n,...(m>=2?[11n,19n,41n,91n]:[])]);
  for(let t of tails){if(t<0n||t>=S)continue;let c=rev(t,m);
    for(let mode of ['F','Phi']){
      let M=mode==='F'?S-1n:S+1n,C=mode==='F'?c:S-c,ell=mode==='F'?m:2*m,P=pow(ell),Z=mode==='F'?C:C*(S-1n),ct=mode==='F'?t:t+1n;
      assert.equal(rev(Z,ell)*M,ct*(P-1n));
      for(let r=0;r<ell;r++)for(let k of [3,4,7]){
        let d=ell*k+r,K=pow(d);
        for(let kappa=-3n;kappa<=3n;kappa++){
          let res=mode==='F'?mod(C*K+t-kappa*S,M):mod(t-C*K-kappa*S,M);
          let possible=res===0n&&mode==='F'?[0n,M]:[res];
          for(let tp of possible){if(tp<0n||tp>=S)continue;
            let D=mode==='F'?t-tp-kappa*S:tp-t+kappa*S,v=(C*K+D)/M;
            assert.equal(v*M,C*K+D);if(v<=0n||v>=K||v%10n===0n)continue;
            let B=rev(v,d);assert.equal(B.toString().length,d);let Bp=mode==='F'?B+v+kappa:B-v+K+kappa;
            let n=B*S+t;assert.equal(rev(n),c*K+v);assert.equal(n+rev(n),Bp*S+tp);literal++;
            let v0=C===M?K-1n:C*K/M,e=v-v0,B0=rev(v0,d);
            assert.equal((M*B0+ct)%K,0n);
            // h=2 is ample for the tested |kappa|<=3, incl endpoint conventions.
            let H=P*P;assert.equal(v/H,v0/H);let dx=rev(v%H,2*ell)-rev(v0%H,2*ell);
            assert.equal(B-B0,dx*(K/H));assert.equal((M*B+ct)%(K/H),0n);if(e!==0n)modifications++;
            if(kappa===0n){assert(e===0n||e===1n);let b=(C*pow(r))%M;
              assert(b>0n);
              if(e===0n){assert.equal((M*B+ct)%K,0n);assert(mode==='F'?tp>t:tp<t);e0++;}
              else{let T=b*(P-1n)/M,z=0,U=T;while(U%10n===9n){z++;U/=10n}assert.equal(denExp(M*B+ct,K),z+1);e1++;}
            }
          }
        }
      }
    }
  }
  for(let k=-10n;k<=10n;k++){
    let a=S-1n-k*(S+1n);assert(a%2n!==0n||a/2n<0n||a/2n>=S);
    let b=(S-1n)*(1n-k);if(b%2n===0n&&b/2n>=0n&&b/2n<S){assert((k===1n&&b/2n===0n)||(k===-1n&&b/2n===S-1n));mixed++;}
  }
}
// Exact symbolic graph for E(Q-1), Q=100, period 4, diagnostic only.
const Q=100n,D0=9999n*10000n;
function state(E,r){
 E=BigInt(E);let C=Q-rev(E-1n,2),R=pow(r),ep=mod(E+C*R,Q+1n);if(ep===0n)return null;
 let a=C*R/(Q+1n),b=C*R%(Q+1n),e=(b+E-ep)/(Q+1n);assert(e===0n||e===1n);
 let T=99n*b,A=rev(T+e,4),B=rev(T,4),ar=rev(a,r);if(A<1000n)return null;
 let v=[(e*9999n-T)*10000n,(a*9999n+T)*10000n],x=[-B*10000n*R+ar*D0,(A*9999n+B)*R];
 return {E:Number(E),r,ep:Number(ep),x,v};
}
let valid=0,edges=new Map;
for(let E=1;E<=100;E++)for(let r=0;r<4;r++){
 let s=state(E,r);if(!s)continue;valid++;
 let y=s.x.map((a,i)=>a+s.v[i]),th=pow(r)*D0,g=y[1]>th||y[1]===th&&y[0]>=0n?1:0;
 let r2=(r+g)%4,next=state(s.ep,r2);if(!next)continue;
 if(y[0]===next.x[0]&&y[1]===next.x[1]*(r+g===4?10000n:1n))edges.set(E+','+r,s.ep+','+r2);
}
for(let k of edges.keys()){let seen=new Set;while(edges.has(k)){assert(!seen.has(k));seen.add(k);k=edges.get(k);}}
assert.equal(valid,352);assert.equal(edges.size,87);
console.log(JSON.stringify({literal,modifiedBlocks:modifications,e0,e1,mixedConstantMatches:mixed,Q100Valid:valid,Q100Edges:edges.size,Q100Cycles:0}));
