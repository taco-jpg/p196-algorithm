"use strict";
function run() {
 let seed=0x196a2f;function rnd(n){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return (seed>>>0)%n}
 const mod=(a,p)=>(a%p+p)%p, gcd=(a,b)=>b?gcd(b,a%b):a;
 function minPeriod(w){for(let p=1;p<=w.length;p++)if(w.length%p===0&&w.every((v,i)=>v===w[i%p]))return w.slice(0,p)}
 function seg(w,a,b=0){if(!a&&!b)return null;if(a<1||b<0)throw Error("empty boundary");w=minPeriod(w);if(b%w.length)throw Error("phase drift");if(!b&&a<w.length)w=w.slice(0,a);return {w,a,b}}
 function push(out,w,a,b=0){let s=seg(w,a,b);if(s)out.push(s)}
 function rev(s){return {w:s.w.map((_,j)=>s.w[mod(s.a-1-j,s.w.length)]),a:s.a,b:s.b}}
 function digitNorm(Q){let D=[],c=0;function one(w,len,c){let d=[];for(let i=0;i<len;i++){let q=w[i%w.length]+c;d.push(q%10);c=q>=10?1:0}return [d,c]}
  for(let {w,a,b} of Q){let p=w.length;if(!b&&a<=p){let [d,u]=one(w,a,c);push(D,d,a);c=u;continue}
   if(a<p)throw Error("short first tile");let [d,u]=one(w,p,c);push(D,d,p);let [e,v]=one(w,p,u);if(v!==u)throw Error("carry not stable");let x=a-p;if(x||b)push(D,e,x,b);c=one(w,x%p,u)[1]
  }if(c)push(D,[1],1);return D}
 function compare(A,B){let a=A.a-B.a,b=A.b-B.b;if(!a&&!b)return 0;if(a>0&&b>=0)return 1;if(a<0&&b<=0)return -1;throw Error("crossing affine cuts")}
 function zip(X,Y,fn){let i=0,j=0,A={...X[0]},B={...Y[0]},R=[],mismatch=false;
  while(i<X.length&&j<Y.length){let s=compare(A,B),a=s<=0?A.a:B.a,b=s<=0?A.b:B.b,p=A.w.length*B.w.length/gcd(A.w.length,B.w.length);if(p>360)throw Error("period cap");
   let w=Array.from({length:p},(_,k)=>fn(A.w[k%A.w.length],B.w[k%B.w.length]));if(w.slice(0,Math.min(p,a)).some(v=>v!==0))mismatch=true;push(R,w,a,b);
   function tail(S){let x=S.a-a,y=S.b-b;if(!x&&!y)return null;if(b%S.w.length)throw Error("moving phase");return {w:S.w.map((_,k)=>S.w[(k+a)%S.w.length]),a:x,b:y}}
   let u=tail(A),v=tail(B);if(u)A=u;else{++i;if(i<X.length)A={...X[i]}}if(v)B=v;else{++j;if(j<Y.length)B={...Y[j]}}
  }if(i!==X.length||j!==Y.length)throw Error("unequal widths");return {R,mismatch}}
 function expand(Q,k=0){let R=[];for(let {w,a,b} of Q)for(let i=0;i<a+b*k;i++)R.push(w[i%w.length]);return R}
 function numeric(Q){return BigInt(expand(Q).reverse().join(""))}
 function finite(Q){let D=[],c=0;for(let q of Q){let u=q+c;D.push(u%10);c=u>=10?1:0}if(c)D.push(1);let pal=true,R=D.map((d,i)=>{let e=D[D.length-1-i];if(d!==e)pal=false;return d+e});return {D,R,pal}}
 function parse(Q){let h=Math.floor(Q.length/2),H=Q.slice(0,h),A=[],K=[],i=0;
  while(i<h){let best=null;for(let p=1;p<=6&&i+3*p<=h;p++){let j=i+p;while(j<h&&H[j]===H[i+(j-i)%p])j++;let a=Math.floor((j-i)/p)*p;if(a>=3*p&&(!best||a-p>best.a-best.p))best={a,p}}
   if(best){let {a,p}=best,w=H.slice(i,i+p);A.push({w,a,b:0});K.push("P"+w.join(".")+";");i+=a}
   else{A.push({w:[H[i]],a:1,b:0});K.push("L"+H[i]+";");i++}
  }let C=Q.length%2?[Q[h]]:[];return {A,C,key:K.join("")+"|"+C.join("")}}
 function family(P,v,shift){let H=P.A.map((s,i)=>seg(s.w,s.a+shift*v[i],v[i]));return H.concat(P.C.length?[seg(P.C,1)]:[],H.slice().reverse().map(rev))}
 function verify(P,Q,T){let v=P.A.map((s,i)=>Q.A[i].a-s.a);if(v.some(x=>x<0)||!v.some(x=>x>0))return null;
  for(let shift of [0,1,2,4,8])try{let S=family(P,v,shift),A=S;
   for(let t=0;t<T;t++){let D=digitNorm(A),E=D.slice().reverse().map(rev);if(!zip(D,E,(a,b)=>a-b).mismatch)throw Error("palindrome");A=zip(D,E,(a,b)=>a+b).R}
   let target=family(P,v,shift+1);if(!zip(A,target,(a,b)=>a-b).mismatch){
    // Equality must also hold in every newly exposed residue of an affine overlap.
    // zip returns a mismatch in its output word even if the base prefix hides it.
    let Z=zip(A,target,(a,b)=>a-b).R;if(Z.every(s=>s.w.every(x=>x===0)))return {S,T,seed:numeric(digitNorm(S)).toString()}
   }
  }catch{}return false}
 let stats={trials:0,steps:0,rays:0,rejected:0,controls:0,affineControls:0,palHits:0,widthLimit:0,horizon:0},witness=null,examples=[];
 // Direct affine controls with arbitrary periodic blocks; some cuts legitimately fail the conservative phase/alignment checker.
 for(let k=0;k<4000;k++){let H=[];for(let i=0,n=1+rnd(5);i<n;i++){let p=1+rnd(6),w=Array.from({length:p},()=>rnd(19));if(i===0&&w[0]===0)w[0]=1;H.push(seg(w,p*(2+rnd(4)),p*rnd(4)))}
  let A=H.concat(rnd(2)?[seg([2*rnd(10)],1)]:[],H.slice().reverse().map(rev));try{let D=digitNorm(A),R=zip(D,D.slice().reverse().map(rev),(a,b)=>a+b).R;for(let t of [0,1,3,8]){let s=finite(expand(A,t));if(s.D.join(",")!==expand(D,t).join(",")||s.R.join(",")!==expand(R,t).join(","))throw new TypeError("AFFINE DISAGREEMENT");stats.affineControls++}}catch(e){if(e instanceof TypeError)throw e}}
 const pool=[0,1,4,5,8,9,9,9,10,11,14,18];
 outer:for(let trial=0;trial<20000;trial++){let H=[],n=1+rnd(5);for(let i=0;i<n;i++){let p=1+rnd(6),w=Array.from({length:p},()=>trial%3===0?rnd(19):pool[rnd(pool.length)]);if(i===0&&w[0]===0)w[0]=1;let a=1+rnd(12);if(trial%5===0)a=3+rnd(24);for(let j=0;j<a;j++)H.push(...w)}
  let Q=H.concat(rnd(2)?[2*rnd(10)]:[],H.slice().reverse()),seen=new Map();stats.trials++;
  for(let t=0;t<120;t++){if(Q.length>420){stats.widthLimit++;break}let s=finite(Q);stats.steps++;
   if(stats.steps%227===0){let N=BigInt(s.D.slice().reverse().join("")),M=BigInt(s.D.join(""));let D=finite(s.R).D;if(N+M!==BigInt(D.slice().reverse().join(""))||s.pal!==(N===M))throw Error("integer disagreement");stats.controls++}
   if(s.pal){stats.palHits++;break}let P=parse(Q),old=seen.get(P.key);
   if(old){for(let o of old){let r=verify(o.P,P,t-o.t);if(r!==null){stats.rays++;if(r){witness=r;break outer}stats.rejected++;if(examples.length<6)examples.push({from:o.P,to:P,T:t-o.t})}}if(old.length<8)old.push({P,t})}else seen.set(P.key,[{P,t}]);Q=s.R;if(t===119)stats.horizon++;
  }
 }return {stats,witness,examples}
}
console.log(JSON.stringify(run(),null,2));
