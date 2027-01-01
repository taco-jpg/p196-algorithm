/* Standalone exact integer and folded-contact diagnostics; no Lean claims. Node.js. */
function main(){
 function eq(a,b){return a.length===b.length&&a.every((x,i)=>x===b[i])}
 function step(q,c){let digits=[],carry=0;for(let x of q.concat(c===null?[]:[2*c],q.slice().reverse())){let s=x+carry;digits.push(s%10);carry=Math.floor(s/10)}if(carry)digits.push(carry);let k=Math.floor(digits.length/2),r=[],safe=false;for(let i=0;i<k;i++){let a=digits[i],b=digits[digits.length-1-i];r.push(a+b);if(a!==b)safe=true}return {q:r,c:digits.length%2?digits[k]:null,g:carry,safe}}
 function direct(q,c){let s=q.map(x=>Math.min(x,9)).join("")+(c===null?"":String(c))+q.slice().reverse().map(x=>x-Math.min(x,9)).join("");let t=(BigInt(s)+BigInt(s.split("").reverse().join(""))).toString();let k=Math.floor(t.length/2),r=[],safe=false;for(let i=0;i<k;i++){let a=+t[i],b=+t[t.length-1-i];r.push(a+b);if(a!==b)safe=true}return {q:r,c:t.length%2?+t[k]:null,g:t.length-s.length,safe}}
 function bulk(w,g){let L=[],H=[],l=0,h=0;for(let j=0;j<2;j++){L=[];for(let q of w){L.push((q+l)%10);l=Math.floor((q+l)/10)}for(let i=w.length-1;i>=0;i--){let q=w[i];H[i]=(q+h)%10;h=Math.floor((q+h)/10)}}let R=L.map((_,i)=>H[(i+w.length-g)%w.length]);return {w:L.map((a,i)=>a+R[i]),safe:L.some((a,i)=>a!==R[i])}}
 function isTriplet(w){let a=w.slice().sort((x,y)=>x-y);return a.length===3&&a[1]===9&&a[0]<9&&a[2]===18-a[0]}
 let W=[];for(let a=0;a<19;a++)for(let b=0;b<19;b++)for(let c=0;c<19;c++)if(isTriplet([a,b,c]))W.push([a,b,c]);
 function advance(row){let {P,w,S,c}=row;let z=step(P.concat(w,w,w,S),c),V=bulk(w,z.g);let i=P.length+3;let A=z.q.slice(0,i),B=z.q.slice(i+3);if(!eq(z.q.slice(i,i+3),V.w)||!V.safe||!z.safe||!isTriplet(V.w))throw Error("bad stock");let a=0,b=0;while(a<A.length&&A[A.length-1-a]===V.w[(2-a%3+3)%3])a++;while(b<B.length&&B[b]===V.w[b%3])b++;let shift=(3-a%3)%3,T=V.w.slice(shift).concat(V.w.slice(0,shift)),d=-2+Math.floor((a+b)/3),r=(a+b)%3;if(d< -1)throw Error("loss bound");return {P:A.slice(0,A.length-a),w:T,S:T.slice(0,r).concat(B.slice(b)),c:z.c,d,g:z.g}}
 function evaluate(row,m){return row.P.concat(Array.from({length:m},()=>row.w).flat(),row.S)}
 function compare(row,m){let z=advance(row),q=evaluate(row,m),d=direct(q,row.c);if(!eq(d.q,evaluate(z,m+z.d))||d.c!==z.c||d.g!==z.g||!d.safe)throw Error("arithmetic mismatch")}
 const centers=[null,0,1,2,3,4,5,6,7,8,9];let bulkChecks=0,integerChecks=0;for(let w of W){for(let g of [0,1]){let z=bulk(w,g);if(!isTriplet(z.w)||!z.safe)throw Error("bulk");bulkChecks++}if(w[0]>0)for(let c of centers)for(let m of [3,4,7,20]){compare({P:[],w,S:[],c},m);integerChecks++}}
 let rnd=123456789;function random(n){rnd=(Math.imul(rnd,1664525)+1013904223)>>>0;return rnd%n}
 for(let i=0;i<6000;i++){let P=Array.from({length:random(15)},()=>random(19)),S=Array.from({length:random(15)},()=>random(19)),w=W[random(W.length)],c=centers[random(centers.length)];if((P[0]??w[0])===0)P.unshift(1);compare({P,w,S,c},3+random(19));integerChecks++}
 let checks=0,returns=[],first={},paths=0,limit=200,minNeed=1e9,maxNeed=0,maxD=-1e9,d0paths=0,examples=[];
 for(let w of W)if(w[0]>0)for(let c of centers){let row={P:[],w,S:[],c},D=0,seen=new Map,need=3,firstLoss=null;paths++;for(let t=0;t<limit;t++){let key=JSON.stringify([row.P,row.w,row.S,row.c]);if(seen.has(key)){let [t0,D0]=seen.get(key);returns.push({w,c,t0,t,d:D-D0,need,row});break}seen.set(key,[t,D]);need=Math.max(need,3-D);let z=advance(row);checks++;if(t===0)first[z.d]=(first[z.d]||0)+1;D+=z.d;row=z;if(D<0&&firstLoss===null)firstLoss=t+1;}minNeed=Math.min(minNeed,need);maxNeed=Math.max(maxNeed,need);maxD=Math.max(maxD,D);if(D>=0)d0paths++;examples.push({w,c,D,need,firstLoss,cap:[row.P.length,row.S.length]})}
 examples.sort((a,b)=>b.D-a.D);
 // Exact exterior factor: phase is anchored at folded index zero, not the moving cap.
 function outer(w,P){let q=P.concat(Array.from({length:12},(_,i)=>w[(P.length+i)%3]));let z=step(q,0),v=bulk(w,z.g).w,r=z.q.slice(0,P.length+3);while(r.length&&r.at(-1)===v[(r.length-1)%3])r.pop();return {w:v,P:r,g:z.g}}
 function key(w,P){return w.join(",")+"|"+P.join(",")}
 let bound=3,edges=new Map(),exit=0;
 function rec(w,P,len){if(P.length===len){if((P[0]??w[0])===0)return;if(P.length&&P.at(-1)===w[(P.length-1)%3])return;let z=outer(w,P);edges.set(key(w,P),[key(z.w,z.P),z.g]);if(z.P.length>bound)exit++;return}for(let q=0;q<19;q++)rec(w,P.concat(q),len)}
 for(let w of W)for(let n=0;n<=bound;n++)rec(w,[],n);
 let done=new Set(),cycles=[];for(let k of edges.keys()){let seen=new Map(),path=[];while(edges.has(k)&&!done.has(k)&&!seen.has(k)){seen.set(k,path.length);path.push(k);k=edges.get(k)[0]}if(seen.has(k)){let cyc=path.slice(seen.get(k));cycles.push(cyc.map(k=>[k,edges.get(k)[1]]))}for(let p of path)done.add(p)}
 // Directly cross-check independence from terminal and exponent on all caps of length <=2.
 let outerChecks=0;
 for(let w of W)for(let n=0;n<=2;n++){for(let code=0;code<19**n;code++){let P=Array.from({length:n},(_,i)=>Math.floor(code/19**i)%19);if((P[0]??w[0])===0)continue;let z=outer(w,P);for(let c of centers){let S=[random(19),random(19)],m=9+random(16),q=P.concat(Array.from({length:m},(_,i)=>w[(P.length+i)%3]),S),d=direct(q,c);if(d.g!==z.g||!eq(d.q.slice(0,z.P.length),z.P)||!d.q.slice(z.P.length,P.length+3).every((a,i)=>a===z.w[(z.P.length+i)%3]))throw Error("outer independence");outerChecks++}}}
 return {bulkChecks,integerChecks,outerChecks,paths,clocks:checks,first,returns,minNeed,maxNeed,maxD,d0paths,examples:examples.slice(0,8),outer:{bound,states:edges.size,exit,cycles:cycles.length,cycleSizes:cycles.map(c=>c.length)}};
}
console.log(JSON.stringify(main(),null,2));
