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
let cases=[
{cuts:[root,
[[1,2,5,5,0,3],[1,10,6,1,0,3],[2,12,0,22,2,3]],
[[1,13,3,2,0,0],[1,6,4,7,0,1],[2,0,6,74,4,3]],
[[1,13,2,9,0,0],[1,4,5,4,0,1],[2,6,5,39,10,1]],
[[1,13,2,9,0,0],[1,12,5,8,0,1],[2,5,2,89,10,0]]],
labels:[[5,4,6,3],[13,0,8,9],[14,8,2,11],[9,13,9,13]],loop:[9,9,9,18],centers:[[2,2]],terminalPair:11,terminalCenter:2},
{cuts:[root,
[[1,2,5,5,0,3],[1,10,5,3,0,3],[2,12,2,44,4,3]],
[[1,5,4,7,0,0],[1,5,1,2,0,0],[2,2,13,17,8,1]],
[[1,4,2,3,0,0],[1,1,2,7,0,0],[2,3,13,60,1,0]],
[[1,2,2,3,0,0],[1,10,2,4,0,0],[2,13,5,55,5,0]],
[[1,10,2,2,0,0],[1,10,2,2,0,0],[2,5,5,26,7,0]]],
labels:[[5,4,6,5],[13,5,12,6],[2,14,10,9],[5,13,6,12],[6,12,6,8]],loop:[6,12,6,6],centers:[[-1,-1],[3,6]],terminalPair:6,terminalCenter:null}
];
function check(a,b,z){let[x,y,m,o]=z;for(let [i,j,k]of [[0,x,m],[1,m,o],[2,y,o]])ck(arcs(a[i],j).some(([r,t])=>r===k&&eq(t,b[i])),"arc "+JSON.stringify([a,b,z,i]))}
function pair(n,w){let s=n.toString().padStart(w,"0");return[+s[0]+ +s[w-1],w===3?+s[1]:-1]}
function checkTerm(C,ca,cb){let[a,b,c]=C.cuts.at(-1),u=terminal(a,ca),z=terminal(c,cb);ck(u!==null&&z!==null,"true terminal 1/B");if(ca<0){let y=terminal(b,u);ck(y!==null&&eq(pair(y,2),pair(z,2))&&pair(y,2)[0]===C.terminalPair,"even center");return -1}let p=pair(u,2)[0],goal=pair(z,3),hit=arcs(b,p).some(([r,t])=>r===goal[0]&&terminal(t,-1)===goal[1]);ck(hit&&goal[0]===C.terminalPair,"odd center");return goal[1]}
function digits(q,c){let a=q.map(x=>Math.min(9,x)),b=q.map((x,i)=>x-a[i]).reverse();return a.concat(c<0?[]:[c],b).join("")}
function raw(s){let q=[];for(let i=0;i<s.length>>1;i++)q.push(+s[i]+ +s[s.length-1-i]);return{q,c:s.length%2?+s[s.length>>1]:-1}}
function rev(n){return BigInt([...n.toString()].reverse().join(""))}
function trace(n,clock){for(let c of clock){if(rev(n)===n)throw Error("palindrome");let z=n+rev(n);ck(z.toString().length-n.toString().length===+c,"actual clock");n=z}ck(rev(n)!==n,"terminal pal");return n}
let tests=0,transitions=0;for(let C of cases){for(let i=0;i<C.labels.length;i++)check(C.cuts[i],C.cuts[i+1],C.labels[i]);check(C.cuts.at(-1),C.cuts.at(-1),C.loop);for(let[ca,cb]of C.centers){let ce=checkTerm(C,ca,cb);for(let k of [0,1,2,3,10,30]){let a=C.labels.map(z=>z[0]).concat(Array(k).fill(C.loop[0])),b=C.labels.map(z=>z[1]).concat(Array(k).fill(C.loop[1])),out=C.labels.map(z=>z[3]).concat(Array(k).fill(C.loop[3]),[C.terminalPair]);let A0=BigInt("1"+digits(a,ca)+"0"),B0=BigInt("1"+digits(b,cb)+"0"),X=trace(A0,"00010001"),Y=trace(B0,"00011");ck(eq(raw(X.toString().slice(1,-1)),{q:out,c:ce}),"long folded final");ck(eq(raw(Y.toString().slice(1,-1)),{q:out,c:ce}),"short folded final");ck(X+rev(X)===Y+rev(Y),"same next integer");tests++;transitions+=13}}}
console.log(JSON.stringify({tests,transitions,loopCases:cases.map(C=>({labels:C.labels,loop:C.loop,centers:C.centers,types:C.cuts.at(-1)})),status:"PASS two actual all-parameter safe finite common-future families, time gain3; no recurrence claimed"}));
