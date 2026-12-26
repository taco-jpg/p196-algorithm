function inverseFoldedRows(q,limit=20000) {
 const key=x=>x.join(",");
 if(!q.length||q.some((v,i)=>!Number.isInteger(v)||v<0||v>18||v!==q[q.length-1-i]))throw Error("invalid target row");
 const found=[],seen=new Set();let truncated=false,examined=0;
 const forward=p=>{let c=0;const d=[];for(const x of p){const y=x+c;d.push(y%10);c=Math.floor(y/10);}if(c)d.push(c);return d.map((v,i)=>v+d[d.length-1-i]);};
 const add=(half,mid,L,growth)=>{const p=mid===null?[...half,...half.slice().reverse()]:[...half,mid,...half.slice().reverse()];if(p.length!==L||p[0]<1||L%2&&p[Math.floor(L/2)]%2)throw Error("bad admissible inverse");if(key(forward(p))!==key(q))throw Error("inverse forward mismatch");const k=key(p);if(!seen.has(k)){seen.add(k);found.push({row:p,growth});if(found.length>=limit)truncated=true;}};
 const L=q.length,m=Math.floor(L/2);
 function ng(i,a,b,half) {
  if(truncated)return;examined++;
  if(i===m){if(L%2===0){if(a===b)add(half,null,L,0);}else for(let x=0;x<=18;x+=2){if(i===0&&x===0)continue;if(Math.floor((x+a)/10)===b&&2*((x+a)%10)===q[i])add(half,x,L,0);}return;}
  for(let x=i===0?1:0;x<=18;x++)for(let y=0;y<=1;y++)if(Math.floor((x+y)/10)===b&&(x+a)%10+(x+y)%10===q[i])ng(i+1,Math.floor((x+a)/10),y,[...half,x]);
 }
 ng(0,0,0,[]);
 const G=q.length-1,gm=Math.floor(G/2);
 function grow(i,a,b,half){
  if(truncated)return;examined++;
  if(i===gm){
   if(G%2===0){if(a===b&&2*((half[half.length-1]+a)%10)===q[i])add(half,null,G,1);}
   else for(let x=0;x<=18;x+=2)if(Math.floor((x+a)/10)===b&&(x+a)%10+(half[half.length-1]+b)%10===q[i])add(half,x,G,1);
   return;
  }
  const prev=half[half.length-1];
  for(let x=0;x<=18;x++)for(let y=0;y<=1;y++)if(Math.floor((x+y)/10)===b&&(x+a)%10+(prev+b)%10===q[i])grow(i+1,Math.floor((x+a)/10),y,[...half,x]);
 }
 if(G===1){for(let x=2;x<=18;x+=2)if(Math.floor(x/10)===1&&x%10+1===q[0])add([],x,G,1);}
 else if(G>=2)for(let x=1;x<=18;x++)for(let b=0;b<=1;b++)if(Math.floor((x+b)/10)===1&&x%10+1===q[0])grow(1,Math.floor(x/10),b,[x]);
 return{rows:found,truncated,examined};
}

function searchFoldedHistory(target,depth,inverse,maxNodes=20000){const memo=new Set();let nodes=0,exhausted=0,cap=false,truncated=false;function visit(q,d){if(d===0)return[q];const key=d+"|"+q.join(",");if(memo.has(key))return null;if(++nodes>maxNodes){cap=true;return null;}const r=inverse(q);truncated ||=r.truncated;for(const p of r.rows){const tail=visit(p.row,d-1);if(tail)return[...tail,q];if(cap)return null;}memo.add(key);exhausted++;return null;}const chain=visit(target,depth);return{status:chain?"COMPUTATIONAL_WITNESS":"NO_WITNESS_WITHIN_SEARCH",depth,target,nodes,exhausted,node_cap:maxNodes,cap,truncated,chain,lean_verified:false,original196_attachment:false};}

function realizeDivisibleEleven(q,steps=18){const L=q.length;if(L%2)throw Error("even-width realizer only");let states=new Map([[0,[]]]);for(let i=0;i<L/2;i++){const next=new Map();for(const[r,path]of states)for(let lo=Math.max(0,q[i]-9);lo<=Math.min(9,q[i]);lo++){const hi=q[i]-lo;if(i===0&&hi===0)continue;const nr=((r+(i%2===0?1:-1)*(lo-hi))%11+11)%11;if(!next.has(nr))next.set(nr,[...path,{lo,hi}]);}states=next;}if(!states.has(0))throw Error("no residue-zero split");const digits=Array(L).fill(0);states.get(0).forEach((r,i)=>{digits[i]=r.lo;digits[L-1-i]=r.hi;});const seed=BigInt(digits.slice().reverse().join("")),rev=n=>BigInt(String(n).split("").reverse().join(""));const orbit=[],rows=[],growth=[];let n=seed,firstPalindrome=null;for(let t=0;t<=steps;t++){orbit.push(String(n));if(firstPalindrome===null&&n===rev(n))firstPalindrome=t;const d=Array.from(String(n),Number).reverse();rows.push(d.map((v,i)=>v+d[d.length-1-i]));const next=n+rev(n);growth.push(String(next).length-d.length);n=next;}return{seed:String(seed),digits,mod11:Number(seed%11n),mod9:Number(seed%9n),firstPalindrome,orbit,rows,growth,lean_verified:false,original196_attachment:false};}

const fixedTarget = [7,4,9,9,9,1,9,9,9,17,9,6,1,10,4,4,10,1,6,9,17,9,9,9,1,9,9,9,4,7];
const result = searchFoldedHistory(fixedTarget, 8, inverseFoldedRows);
const numerical = result.chain ? realizeDivisibleEleven(result.chain[0]) : null;
if (typeof module !== "undefined") module.exports = { inverseFoldedRows, searchFoldedHistory, realizeDivisibleEleven, result, numerical };
if (typeof console !== "undefined") console.log(JSON.stringify({result, numerical}, null, 2));
