const T=[["","6003097000","60030005169969","0299939969",""],["","1570249692","157026155172975","0307842975",""],["","7362736722","736297706793726","3277263726",""],["1","3636364446","36369531458636","3555363636","3"]];
const W=10n**10n-1n,big=x=>BigInt(x||'0'),pow=n=>10n**BigInt(n),rev=x=>x.split('').reverse().join('');
function poly([p,x,c,y,s]){let a=pow(c.length+s.length),b=pow(s.length);return[-big(y)*b+W*big(s),-big(x)*a+W*big(c)*b+big(y)*b,W*big(p)*a+big(x)*a]}
function R([p,x,c,y,s]){return[rev(s),rev(y),rev(c),rev(x),rev(p)]}
function word([p,x,c,y,s],k){return p+x.repeat(k)+c+y.repeat(k)+s}
function F(n){return n+BigInt(rev(String(n)))}
function raw(n){let w=String(n),L=w.length;return{q:Array.from({length:Math.floor(L/2)},(_,i)=>Number(w[i])+Number(w[L-1-i])),c:L%2?2*Number(w[(L-1)/2]):null}}
function verify(k){let m=20*k+14,Q=10n**BigInt(m+1),A=T.map(t=>BigInt(word(t,k))),N=[(Q+1n)*A[0]];for(let t=0;t<4;t++)N.push(F(N.at(-1)));for(let t=0;t<4;t++){if(N[t]!== (Q+1n)*A[t])throw Error("factor "+t);if(t<3&&A[t]>=Q)throw Error("cap overlap");if(t<3&&F(A[t])!==A[t+1])throw Error("cap step");}if(N.some(n=>String(n)===rev(String(n))))throw Error("pal");let z=raw(N[4]);if(z.c!==18||z.q.length!==m+1||z.q.some(x=>x!==9))throw Error("target");if(N[0]%11n)throw Error("maturity");return {m,N:N.map(String),A:A.map(String)}}
function replay(){let rows=[];for(let t=0;t<3;t++){let a=poly(T[t]),b=poly(R(T[t])),c=poly(T[t+1]);if(a.some((x,i)=>x+b[i]!==c[i]))throw Error("symbolic");rows.push({t,a:a.map(String),r:b.map(String),next:c.map(String)})}let n=0;for(let k=0;k<=50;k++){verify(k);n+=4}return{rows,trueSteps:n}}
if(typeof module!=="undefined")module.exports={verify,replay,T};