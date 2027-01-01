// Two actual independent one-stock AA (FFFG twice) vs B (FFFGG once) common-future families.
// Each recorded type is (width increment, incoming mask, growth mask, coefficient k, constant c, safety-needs mask).
// A: three normalized reverse-add steps, final kP+z+Rz+e3, width+1.
// B: four normalized reverse-add steps, final kP+z+10Rz+c, width+2.
// A source needs high mirrored sum at steps0,2; B at steps0,1. Actual checkpoint n=1 K0.
// Arc equality is the complete arithmetic outer-pair peel: current raw pair sum r,
// next raw pair sum r', and child type. This verifies arbitrary tile repetition, not samples only.
function eq(a,b){return JSON.stringify(a)===JSON.stringify(b)}function ck(b,m){if(!b)throw Error(m)}
function arcs(type,r){let[g,e,a,k,c,n]=type,O=[];for(let B=0;B<16;B++){let ep=0,z=r,ok=true,nn=n,hh,tt;for(let i=0;i<(g===1?3:4);i++){if(i===0&&z>=10)nn&=~1;if(i===(g===1?2:1)&&z>=10)nn&=~2;let h=z+((B>>i)&1)-10*((a>>i)&1),l=z+((e>>i)&1);ep|=(l>=10?1:0)<<i;if(h<0||h>9){ok=false;break}hh=h;tt=l%10;z=hh+tt}if(!ok)continue;if(g===1){let D=+(z+((B>>3)&1)>=10),h=k+D,l=z+((e>>3)&1);if(h<0||h>9)continue;ep|=(l>=10?1:0)<<3;O.push([h+l%10,[1,ep,B&7,z-10*D,0,nn]])}else{let cap=10*k+hh+10*tt,con=tt+10*hh+c,ct=Math.floor(con/10),to=con%10;for(let ho=0;ho<10;ho++){let kn=cap-100*ho;if(kn< -11||kn>=100)continue;O.push([ho+to,[2,ep,B,kn,ct,nn]])}}}return O}
function terminal(type,c0){let[g,e,a,k,c,n]=type,x=c0<0?0:c0,p=c0<0?1:10,bad=n;for(let j=0;j<(g===1?3:4);j++){if(c0>=0&&x>=5){if(j===0)bad&=~1;if(j===(g===1?2:1))bad&=~2}x=(c0<0?x:2*x)+((e>>j)&1)-p*((a>>j)&1);if(x<0||x>=p)return null}if(bad)return null;let y=g===1?k*p+2*x+((e>>3)&1):k*p+11*x+c;if(y<0||y>=(g===1?10:100)*p)return null;return y}
let A=[1,8,2,0,0,3],B=[2,0,12,0,1,3],root=[A,A,B];
let cuts=[[A,A,B],
[[1,2,5,5,0,3],[1,10,5,3,0,3],[2,12,2,44,4,3]],
[[1,5,4,7,0,0],[1,5,1,2,0,0],[2,2,13,17,8,1]],
[[1,4,2,3,0,0],[1,1,2,7,0,0],[2,3,13,60,1,0]],
[[1,2,2,3,0,0],[1,10,2,4,0,0],[2,13,5,55,5,0]],
[[1,10,2,2,0,0],[1,10,2,2,0,0],[2,5,5,26,7,0]],
[[1,10,4,1,0,0],[1,2,2,4,0,0],[2,5,3,37,8,0]],
[[1,12,3,2,0,0],[1,2,5,7,0,0],[2,5,2,69,10,0]],
[[1,3,5,6,0,0],[1,2,5,9,0,0],[2,4,2,89,10,0]],
[[1,13,5,5,0,0],[1,5,5,3,0,0],[2,2,10,24,5,0]],
[[1,5,5,6,0,0],[1,5,5,6,0,0],[2,10,10,63,3,0]]];
let path=[[5,4,6,5],[13,5,12,6],[2,14,10,9],[5,13,6,12],[6,12,6,8],[6,12,5,7],[3,14,5,11],[15,4,9,16],[13,5,12,12],[12,6,12,9]],loops=[[6,12,6,6],[12,6,12,12]];
function check(a,b,z){let[x,y,m,o]=z;for(let [i,j,k]of [[0,x,m],[1,m,o],[2,y,o]])ck(arcs(a[i],j).some(([r,t])=>r===k&&eq(t,b[i])),"arc "+JSON.stringify([a,b,z,i]))}
function pair(n,w){let s=n.toString().padStart(w,"0");return[+s[0]+ +s[w-1],w===3?+s[1]:-1]}
function checkTerm(ca,cb){let[a,b,c]=cuts.at(-1),u=terminal(a,ca),z=terminal(c,cb);ck(u!==null&&z!==null,"terminal 1/B");if(ca<0){let y=terminal(b,u);ck(y!==null&&eq(pair(y,2),pair(z,2))&&pair(y,2)[0]===12,"even center");return -1}let p=pair(u,2)[0],goal=pair(z,3),hit=arcs(b,p).some(([r,t])=>r===goal[0]&&terminal(t,-1)===goal[1]);ck(hit&&goal[0]===12,"odd center");return goal[1]}
function digits(q,c){let a=q.map(x=>Math.min(9,x)),b=q.map((x,i)=>x-a[i]).reverse();return a.concat(c<0?[]:[c],b).join("")}
function raw(s){let q=[];for(let i=0;i<s.length>>1;i++)q.push(+s[i]+ +s[s.length-1-i]);return{q,c:s.length%2?+s[s.length>>1]:-1}}
function rev(n){return BigInt([...n.toString()].reverse().join(""))}
function trace(n,clock){for(let c of clock){if(rev(n)===n)throw Error("palindrome");let z=n+rev(n);ck(z.toString().length-n.toString().length===+c,"actual clock");n=z}ck(rev(n)!==n,"terminal pal");return n}
for(let i=0;i<path.length;i++)check(cuts[i],cuts[i+1],path[i]);
check(cuts[5],cuts[5],loops[0]);check(cuts[10],cuts[10],loops[1]);
let tests=0;for(let[ca,cb]of [[-1,-1],[6,3]]){let ce=checkTerm(ca,cb);for(let[u,v]of [[0,0],[1,0],[0,1],[1,1],[2,5],[10,30]]){let p=[...path.slice(0,5),...Array(u).fill(loops[0]),...path.slice(5),...Array(v).fill(loops[1])],a=p.map(z=>z[0]),b=p.map(z=>z[1]),out=p.map(z=>z[3]).concat([12]);let X=trace(BigInt("1"+digits(a,ca)+"0"),"00010001"),Y=trace(BigInt("1"+digits(b,cb)+"0"),"00011");ck(eq(raw(X.toString().slice(1,-1)),{q:out,c:ce})&&eq(raw(Y.toString().slice(1,-1)),{q:out,c:ce}),"true final");ck(X+rev(X)===Y+rev(Y),"one more actual integer equal");tests++}}
console.log(JSON.stringify({tests,transitions:13*tests,path,loops,centers:[[-1,-1],[6,3]],status:"PASS exact independent two-stock AA/B common-future family, time gain3; finite scope"}));
