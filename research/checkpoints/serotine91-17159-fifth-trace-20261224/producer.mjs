// Fixed-prefix continuation only; computational evidence, not a P196 decision.
const reverse=n=>BigInt(n.toString().split("").reverse().join(""));
const pairs=n=>{const d=n.toString().split("").reverse().map(Number);return d.map((a,i)=>a+d[d.length-1-i]);};
const value=d=>d.reduceRight((n,a)=>10n*n+BigInt(a),0n);
function realize(q){const L=q.length,d=Array(L).fill(0);for(let i=0;i<Math.floor(L/2);i++){d[i]=Math.min(q[i],9);d[L-1-i]=q[i]-d[i];}if(L%2)d[Math.floor(L/2)]=q[Math.floor(L/2)]/2;return d;}
function inspect(seed){const a=[seed],clock=[];let first=seed===reverse(seed)?0:-1;for(let t=1;t<=8;t++){const n=a.at(-1),v=n+reverse(n);clock.push(v.toString().length-n.toString().length);a.push(v);if(first<0&&v===reverse(v))first=t;}return {seed:String(seed),trajectory:a.map(String),clock,firstPalindrome:first,U:pairs(a[1]),Q:pairs(a[4]),residues11:a.map(n=>String(n%11n)),residues3:a.map(n=>String(n%3n))};}
const odd=[],even=[];
for(let x=0;x<=18;x++)for(let c=0;c<=18;c+=2){const q=[10,6,9,0,9,14,x,c,x,14,9,0,9,6,10],r=inspect(value(realize(q)));if(r.firstPalindrome===8&&r.clock.join("")==="10001000")odd.push({x,c,q,...r});}
for(let x=0;x<=18;x++)for(let y=0;y<=18;y++){const q=[10,6,9,0,9,14,x,y,y,x,14,9,0,9,6,10],d=realize(q),r=inspect(value(d));if(r.firstPalindrome!==8||r.clock.join("")!=="10001000"||BigInt(r.seed)%3n===0n)continue;let chosen=null;for(let d0=1;d0<=9&&!chosen;d0++)for(let d1=0;d1<=6&&!chosen;d1++){const e=[...d];e[0]=d0;e[15]=10-d0;e[1]=d1;e[14]=6-d1;const n=value(e);if(n%11n===0n&&n!==reverse(n))chosen={x,y,q,digits:e,...inspect(n)};}if(chosen)even.push(chosen);}
const selected=inspect(9300050082990931n);
if(selected.firstPalindrome!==8||selected.clock.join("")!=="10001000"||selected.residues11.some(x=>x!=="0")||selected.residues3.some(x=>x==="0")||selected.U.slice(0,5).join(",")!=="1,7,15,9,10"||selected.Q.slice(0,5).join(",")!=="11,2,7,2,7")throw Error("control mismatch");
console.log(JSON.stringify({status:"COMPUTATIONAL_ONLY_LEAN_CERTIFICATE_PENDING",oddCases:190,evenCases:361,odd,even,selected},null,2));
