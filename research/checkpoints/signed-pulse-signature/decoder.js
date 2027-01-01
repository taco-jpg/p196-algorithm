/* Exact pulse signature decoding at alpha=-3/4.
   Normalized scalar-six phase0 U=q-6. All arithmetic BigInt.
   Return finite distinct translate indices iff rational value is representable.
   Necessity only for physical emitter; verify full polynomial/carry trace separately. */
const pulse=[4,4,3,2,4,8,0,-4,0,2,0,-4,0,8,4,2,3,4,4].map(BigInt);
function gcd(a,b){a=a<0n?-a:a;b=b<0n?-b:b;while(b){let c=a%b;a=b;b=c}return a}
function frac(n,d=1n){if(d===0n)throw Error("zero denominator");if(d<0n){n=-n;d=-d}let g=gcd(n,d);return[n/g,d/g]}
const plus=(x,y)=>frac(x[0]*y[1]+x[1]*y[0],x[1]*y[1]),neg=x=>[-x[0],x[1]],minus=(x,y)=>plus(x,neg(y)),mul=(x,y)=>frac(x[0]*y[0],x[1]*y[1]),div=(x,y)=>frac(x[0]*y[1],x[1]*y[0]);
function ev(p){let r=[0n,1n];for(let i=p.length-1;i>=0;i--)r=plus([BigInt(p[i]),1n],mul(r,[-3n,4n]));return r}
function v2(n){if(!n)throw Error("zero valuation");let k=0;while(n%2n===0n){n/=2n;k++}return k}
function decodeSignature(r,signed=false){r=frac(...r);let out=[],prev=Infinity;while(r[0]){let v=v2(r[0])-v2(r[1]),j=-v/2;if(!Number.isInteger(j)||j<0||j>=prev)return null;let term=frac((-3n)**BigInt(j),4n**BigInt(j)),x=div(r,term);if(x[1]%2n===0n)return null;let m=((x[0]*x[1])%4n+4n)%4n;if(m!==1n&&!(signed&&m===3n))return null;let c=m===1n?1:-1;out.push([j,c]);r=minus(r,c===1?term:neg(term));prev=j}return out.reverse()}
const uAlpha=ev(pulse);
function decodeCarryForcing(Q,signed=false){return decodeSignature(div(Q,uAlpha),signed)}
function signatureValue(E){return E.reduce((a,[j,c])=>plus(a,frac(BigInt(c)*(-3n)**BigInt(j),4n**BigInt(j))),[0n,1n])}
function verify(){if(uAlpha[0]!==28186698985n||uAlpha[1]!==17179869184n)return false;for(let i=0;i<50;i++){let E=[[i,1],[i+22,1],[i+44,1]],x=decodeCarryForcing(mul(uAlpha,signatureValue(E)));if(JSON.stringify(x)!==JSON.stringify(E))return false;E=[[i,-1],[i+22,1],[i+44,-1]];x=decodeCarryForcing(mul(uAlpha,signatureValue(E)),true);if(JSON.stringify(x)!==JSON.stringify(E))return false}return true}