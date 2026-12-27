function middleO17Diagnostic(maxLength){
 const norm=(A,c)=>{const d=[];for(const a of A){d.push((a+c)%10);c=Math.floor((a+c)/10);}return {d,c};},rev=A=>[...A].reverse(),zip=(A,B)=>A.slice(0,Math.min(A.length,B.length)).map((a,i)=>a+B[i]),al=(A,l,h)=>zip(norm(A,l).d,rev(norm(rev(A),h).d));
 const f46=B=>zip([...norm(B,1).d,4+norm(B,1).c],[5+norm(rev(B),1).c,...rev(norm(rev(B),1).d)]);
 const f48=U=>zip([...norm(U,1).d,2+norm(U,1).c],[(17+norm(rev(U),0).c)%10,...rev(norm(rev(U),0).d)]);
 const counts={},examples=[],profiles=new Set();let total=0,stage=[0,0,0,0,0];
 function visit(S){total++;if(norm(S,1).c!==1||norm(rev(S),1).c!==1)return;stage[0]++;const B=al(S,1,1),L=f46(B);if(L.some(x=>x>18)||norm(L,0).c!==1||norm(rev(L),1).c!==0)return;stage[1]++;const U=al(L,0,1),R=f48(U);if(R.at(-1)!==4)return;stage[2]++;const T=R.slice(0,-1),t=T[0];if(![11,14,15].includes(t))return;stage[3]++;if(norm(T,1).c!==0)return;stage[4]++;counts[t]=(counts[t]||0)+1;profiles.add(JSON.stringify([t,S[0],norm(rev(S.slice(1)),1).c,B[0],norm(rev(B.slice(1)),1).c,L[0],norm(rev(L.slice(1)),1).c]));if(examples.length<12)examples.push({S:[...S],B,L,U,target:T,t});}
 function generate(A,n){if(!n){visit(A);return;}for(let x=0;x<=18;x++){A.push(x);generate(A,n-1);A.pop();}}
 for(let n=0;n<=maxLength;n++)generate([],n);
 return {schema:"p196-middle-o17-finite-diagnostic/v1",status:"COMPUTATIONAL_DIAGNOSTIC_ONLY_NO_THEOREM",max_length:maxLength,total,stage,counts,profiles:[...profiles].map(JSON.parse),examples,scope:"Exact phase46/48/alignment maps with explicit inherited forward/reverse ports; not full MiddleActual nor physical realization."};
}