"use strict";
function run() {
  let rng=0x1962027;function rand(n){rng^=rng<<13;rng^=rng>>>17;rng^=rng<<5;return (rng>>>0)%n}
  function add(out,v,a,b=0){if(a===0&&b===0)return;if(a<1||b<0)throw Error("nonpositive affine segment");let z=out[out.length-1];if(z&&z[0]===v){z[1]+=a;z[2]+=b}else out.push([v,a,b])}
  function norm(Q){let D=[],c=0;for(let [q,a,b] of Q){let u=(q+c>=10)?1:0;add(D,(q+c)%10,1);if(a>1||b){add(D,(q+u)%10,a-1,b)}c=u}if(c)add(D,1,1);return D}
  function cmp(a,b,c,d){let x=a-c,y=b-d;if(x===0&&y===0)return 0;if(x>0&&y>=0)return 1;if(x<0&&y<=0)return -1;throw Error("unstable alignment")}
  function next(Q){let D=norm(Q),R=[],i=0,j=D.length-1,A=D[i][1],B=D[i][2],C=D[j][1],E=D[j][2],pal=true;while(i<D.length&&j>=0){let k=cmp(A,B,C,E),a=k<=0?A:C,b=k<=0?B:E;add(R,D[i][0]+D[j][0],a,b);if(D[i][0]!==D[j][0])pal=false;A-=a;B-=b;C-=a;E-=b;if(A===0&&B===0){i++;if(i<D.length){A=D[i][1];B=D[i][2]}}if(C===0&&E===0){j--;if(j>=0){C=D[j][1];E=D[j][2]}}}if(i!==D.length||j!==-1)throw Error("bad total");return {R,D,pal}}
  function expand(Q,k=0){return Q.map(([q,a,b])=>Array(a+b*k).fill(q)).flat()}
  function val(D){return BigInt(expand(D).reverse().join(""))}
  function key(Q){return Q.map(z=>String.fromCharCode(65+z[0])).join("")}
  function same(A,B){return JSON.stringify(A)===JSON.stringify(B)}
  function check(A,B,T){let v=B.map((z,i)=>z[1]-A[i][1]);if(v.some(x=>x<0)||!v.some(x=>x>0))return null;
    for(let shift of [0,1,2,4]){let Q=A.map((z,i)=>[z[0],z[1]+shift*v[i],v[i]]),start=Q.map(z=>z.slice());try{for(let t=0;t<T;t++){let s=next(Q);if(s.pal)throw Error("palindrome");Q=s.R}if(same(Q,start.map(([q,a,b])=>[q,a+b,b])))return {start,T,seed:val(norm(start)).toString()}}catch{}}
    return false}
  let stats={trials:0,steps:0,positiveRays:0,rayReject:0,controls:0,runLimit:0,palHits:0,horizon:0},witness=null,examples=[];
  const domain=[0,1,4,5,8,9,9,9,10,11,14,18];
  outer:for(let trial=0;trial<40000;trial++){let Q=[],half=[],w=1+rand(8),mode=trial%5;
    for(let i=0;i<w;i++){let q=mode===0?rand(19):domain[rand(domain.length)];if(i===0&&q===0)q=1+rand(18);let a=mode===1?1+rand(4):mode===2?1+rand(60):mode===3?(rand(4)?1:20+rand(80)):1+rand(16);add(half,q,a)}
    for(let z of half)add(Q,...z);if(rand(2))add(Q,2*rand(10),1+2*rand(10));for(let z of half.slice().reverse())add(Q,...z);
    stats.trials++;let seen=new Map();
    for(let t=0;t<160;t++){if(Q.length>160){stats.runLimit++;break}
      let s=next(Q);stats.steps++;
      if(stats.steps%151===0){let n=val(s.D),rev=BigInt(n.toString().split("").reverse().join(""));let m=val(norm(s.R));if(n+rev!==m||s.pal!==(n===rev))throw Error("integer disagreement");stats.controls++}
      if(s.pal){stats.palHits++;break}
      let K=key(Q),old=seen.get(K);if(old){for(let o of old){let r=check(o.Q,Q,t-o.t);if(r!==null){stats.positiveRays++;if(r){witness=r;break outer}stats.rayReject++;if(examples.length<8)examples.push({A:o.Q,B:Q,T:t-o.t})}}if(old.length<12)old.push({Q,t})}else seen.set(K,[{Q,t}]);
      Q=s.R;if(t===159)stats.horizon++;
    }
  }
  return {stats,witness,examples}
}
console.log(JSON.stringify(run(),null,2));
