// Exact BigInt regression; not a Lean proof.
function check(ok,msg){if(!ok)throw Error(msg)}

function dig(n){return [...n.toString()].reverse().map(Number)}

function num(a){return a.reduceRight((n,d)=>10n*n+BigInt(d),0n)}

function rev(n){return BigInt([...n.toString()].reverse().join(""))}

function step(n){return n+rev(n)}

function fold(a,e){let t=Array(e).fill(0);a.forEach((v,i)=>t[i%e]+=v);return t}

function mass(n){return dig(n).reduce((a,b)=>a+b,0)}

function raw(n){let d=dig(n);return d.map((v,i)=>v+d[d.length-1-i])}

function stock(n){let d=dig(n),h=Math.floor(d.length/2),s=d.length%2;if(s&&d[h]!==0)return 0;while(h>0&&d[h-1]===0&&d[d.length-h]===0){h--;s+=2}return s}

function make(e,z,payload){
  check(e>=4&&e%4===0&&payload.length===e/4,"parameters");
  const h=2*e,s=1+2*e*z,w=2*h+s;
  const b=Array.from({length:h},(_,j)=>j%2?2:j<e?4:5);
  for(let j=1,k=0;j<e;j+=4,k++){b[j]=payload[k];b[j+e]=14-payload[k]}
  const q=[...b,...Array(s).fill(0),...[...b].reverse()];
  check(fold(q,e).every(x=>x===18),"raw fold");
  const d=Array(w).fill(-1);
  for(let j=0;j<e;j++){
    let k=(e-j)%e;if(j>k)continue;
    const inds=[];for(let i=j;i<w;i+=e)inds.push(i);
    if(j===k){for(const i of inds){let l=w-1-i;if(i>l)continue;if(i===l){check(q[i]%2===0,"true center");d[i]=q[i]/2}else{d[i]=Math.floor(q[i]/2);d[l]=q[i]-d[i]}}}
    else{let slack=9-inds.reduce((a,i)=>a+Math.max(0,q[i]-9),0);for(const i of inds){const lo=Math.max(0,q[i]-9),x=Math.min(slack,Math.min(9,q[i])-lo);slack-=x;d[i]=lo+x;d[w-1-i]=q[i]-d[i]}check(slack===0,"split")}
  }
  check(d.every(x=>x>=0&&x<=9)&&d[w-1]>0,"true width");
  check(fold(d,e).every(x=>x===9),"N fold");
  const N=num(d),Y=step(N),Z=step(Y),U=step(Z),R=10n**BigInt(e)-1n;
  check(raw(N).join(",")===q.join(",")&&Y===num(q),"literal carry");
  for(const n of [N,Y,Z,U])check(n>0n&&n!==rev(n)&&n%R===0n,"safe and rank");
  for(const n of [N,Y,Z])check(rev(n)%R===0n&&n.toString().length===w&&stock(n)===s,"retention, width, stock");
  check(U.toString().length===w+1&&stock(U)===s-1,"actual G");
  check(fold(dig(Y),e).every((v,j)=>v===(j%2?8:19)),"Y fold");
  check(fold(dig(Z),e).every(v=>v===18),"Z fold");
  check(mass(N)===9*e&&mass(Y)===27*e/2&&mass(Z)===18*e,"mass gain");
  check(fold(dig(Z),2*e)[0]%2===0,"fixed column parity");
  check(Z%(10n**BigInt(2*e)-1n)!==0n,"no immediate doubling");
  check(fold(raw(Z),2*e)[0]!==18,"no same-width rank doubling alias");
  return [N,Y,Z,U]
}

function main(){
  let cases=0,unique=0;
  for(let e=4;e<=120;e+=4)for(let z=0;z<=3;z++)for(let k=0;k<5;k++){
    make(e,z,Array.from({length:e/4},(_,j)=>10+2*((j*j+3*k*j+k+z)%3)));cases++;
  }
  for(let e=4;e<=24;e+=4){let seenY=new Set(),seenZ=new Set(),n=3**(e/4);
    for(let k=0;k<n;k++){let p=Array.from({length:e/4},(_,j)=>10+2*(Math.floor(k/3**j)%3));let a=make(e,0,p);seenY.add(a[1].toString());seenZ.add(a[2].toString())}
    check(seenY.size===n&&seenZ.size===n,"payload noncoalescence");unique+=n;
  }
  return {cases,unique,example:make(4,0,[12]).map(String)}
}
console.log(main());
