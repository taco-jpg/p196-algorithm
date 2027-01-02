"use strict";
// Opposite 9 / 18 interface, unrestricted binary growth and actual next port.
// Coefficients are in units-first order; run node mixed.js [maxWidth].
function search(W=5) {
  const P=[1], O=[0,1]; for(let n=1;n<=W;n++){P[n]=19*P[n-1];O[n+1]=O[n]+P[n]}
  const N=O[W+1], e0=new Int32Array(N),e1=new Int32Array(N),alive=new Uint8Array(N);
  const cnt={W,enumerated:0,valid:0,guardEdges:0,within:0,overWidth:0,empty:0,controls:0,peel:[],survivors:0};
  function norm(a,c){const d=[];for(const q of a){const z=q+c;d.push(z%10);c=z>=10?1:0}return [d,c]}
  function port(a){if(!a.length||a[0]===9||a.at(-1)===18)return -1;const p=a[0]<9?1:0;
    return norm(a,p)[1]===1&&norm(a.slice().reverse(),1)[1]===1-p?p:-1}
  function edge(a,p,g){const [d]=norm(a,p),[h]=norm(a.slice().reverse(),1);h.reverse();
    if(g){d.push(9);h.unshift(9*p)}
    const z=d.map((x,i)=>x+h[i]);let l=0,r=0;
    while(l<z.length&&z[l]===9)l++;
    while(r<z.length-l&&z[z.length-1-r]===18)r++;
    return {a:z.slice(l,z.length-r),l,r}
  }
  function encode(a){let k=0;for(const q of a)k=19*k+q;return O[a.length]+k}
  function decode(k,n){let v=k-O[n],a=new Array(n);for(let i=n-1;i>=0;i--){a[i]=v%19;v=Math.floor(v/19)}return a}
  const repeat=(q,n)=>Array(n).fill(q);
  function control(a,p,g,out){
    const H=[g?12:3,p?12:3], k=9,m=13;
    const q=[...H,...repeat(9,k),...a,...repeat(18,m),...a.slice().reverse(),...repeat(9,k),...H.slice().reverse()];
    const [D,c]=norm(q,0);if(c)D.push(c);if(c!==g)throw Error("growth");
    const M=BigInt(D.slice().reverse().join(""));
    const R=BigInt(D.join("")); if(M===R)throw Error("palindrome");
    const [dl]=norm(H,0),[dh]=norm(H.slice().reverse(),1-p);dh.reverse();
    if(g){dl.push(9*(1-p));dh.unshift(1)}
    const raw=dl.map((x,i)=>x+dh[i]);while(raw.at(-1)===9)raw.pop();
    const kp=k+H.length-raw.length+out.l,mp=m-g+2*out.r;
    const Q=[...raw,...repeat(9,kp),...out.a,...repeat(18,mp),...out.a.slice().reverse(),...repeat(9,kp),...raw.slice().reverse()];
    const actual=D.map((x,i)=>x+D[D.length-1-i]);
    if(Q.join(",")!==actual.join(","))throw Error("physical coefficient mismatch");
    const [digits,carry]=norm(Q,0);if(carry)digits.push(carry);
    if(BigInt(digits.slice().reverse().join(""))!==M+R)throw Error("integer mismatch");
    if(Q.length%2&&Q[(Q.length-1)/2]%2)throw Error("center");
    cnt.controls++;
  }
  for(let n=1;n<=W;n++)for(let j=0;j<P[n];j++){
    const id=O[n]+j,a=decode(id,n);cnt.enumerated++;
    const p=port(a);if(p<0)continue;alive[id]=1;cnt.valid++;
    for(let g=0;g<=1;g++){
      const x=edge(a,p,g);cnt.guardEdges++;
      if(cnt.controls<12000 && (j%13===0) && x.a.length)control(a,p,g,x);
      if(!x.a.length){cnt.empty++;continue}
      if(x.a.length>W){cnt.overWidth++;continue}
      if(port(x.a)<0)continue;
      (g?e1:e0)[id]=encode(x.a);cnt.within++;
    }
  }
  // Iterative greatest-fixed-point pruning, exact for this bounded state graph.
  for(;;){let removed=0;
    for(let id=1;id<N;id++)if(alive[id]&&!alive[e0[id]]&&!alive[e1[id]]){alive[id]=0;removed++}
    cnt.peel.push(removed);if(!removed)break
  }
  const samples=[];
  for(let n=1;n<=W;n++)for(let id=O[n];id<O[n+1];id++)if(alive[id]){
    cnt.survivors++;
    if(samples.length<8){let u=id;const seen=new Map(),path=[];
      while(!seen.has(u)){seen.set(u,path.length);let t=1;while(u>=O[t+1])t++;
        const a=decode(u,t),p=port(a),g=alive[e0[u]]?0:1;
        const x=edge(a,p,g);path.push({a,p,g,l:x.l,r:x.r});u=(g?e1:e0)[u];
      }
      const cyc=path.slice(seen.get(u));samples.push({cycle:cyc,centerGain:cyc.reduce((s,x)=>s+2*x.r-x.g,0),outerGain:cyc.reduce((s,x)=>s+x.l,0)});
    }
  }
  return {...cnt,samples};
}
if(typeof process!=="undefined"&&process.argv) console.log(JSON.stringify(search(Number(process.argv[2]||5)),null,2));
