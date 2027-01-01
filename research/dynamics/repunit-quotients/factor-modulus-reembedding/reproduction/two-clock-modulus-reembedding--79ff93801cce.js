const F=n=>n+BigInt(String(n).split('').reverse().join(''));
function palindrome(n){return String(n)===String(n).split('').reverse().join('')}
function verify(r){const S=10n**BigInt(r),Q=100n*S-1n,A=(199n*S+992n)*(S-1n),B=(599n*S+991n)*(S-1n),N=110n*S*Q;
 const rowsA=[A,F(A),F(F(A))],rowsB=[B,F(B),F(F(B)),F(F(F(B)))];
 if(F(A)!==F((S+2n)*Q)||F(B)!==F((5n*S+1n)*Q)||rowsA.at(-1)!==N||rowsB.at(-1)!==N)throw Error("alias "+r);
 if([...rowsA,...rowsB].some(palindrome))throw Error("pal "+r);
 if(String(A).length!==String((S+2n)*Q).length||String(B).length!==String((5n*S+1n)*Q).length||String(N).length!==String(A).length+2||String(N).length!==String(B).length+2)throw Error("width "+r);
 return {r,A:rowsA.map(String),B:rowsB.map(String)}
}
function raw(n){let w=String(n).split('').map(Number),q=[];for(let i=0;i<Math.floor(w.length/2);i++)q.push(w[i]+w[w.length-1-i]);return {q,c:w.length%2?2*w[(w.length-1)/2]:null}}
function birth(k){let q=[...Array.from({length:k},()=>[18,9]).flat(),18],a=q.map(x=>Math.max(0,x-9)),b=q.map((x,i)=>x-a[i]).reverse(),n=BigInt(a.join('')+b.join('')),z=F(n),p=raw(z);if(p.c!==18||p.q.length!==2*k+1||p.q.some(x=>x!==9)||palindrome(n))throw Error("birth "+k);return {k,n:String(n),z:String(z)}}
function replay(){let A=0,B=0;for(let r=3;r<=200;r++){verify(r);A+=5;}for(let k=1;k<=100;k++){birth(k);B++;}return {trueSteps:A,births:B}}
if(typeof module!=="undefined")module.exports={verify,birth,replay};