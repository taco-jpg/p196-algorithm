// Exact integer regression for centered-stock transport and high-rank alias bound.
// Tests are not a proof of all-time safety.
function check(){
 const rev=n=>BigInt([...String(n)].reverse().join(""));
 const step=n=>n+rev(n);
 const raw=n=>{let s=[...String(n)].reverse().map(Number);return s.map((x,i)=>x+s[s.length-1-i])};
 const stock=q=>{let w=q.length,l=Math.floor((w-1)/2),r=Math.floor(w/2);while(l>=0&&q[l]===18&&q[r]===18){l--;r++}return Math.max(0,r-l-1)};
 const assert=(b,msg)=>{if(!b)throw Error(msg)};
 let counts={checked:0,stock:0,reset:0,highRank:0,nextRank:0,strictExit:0};
 function test(n){
 let q=raw(n),w=q.length,k=stock(q),y=step(n),p=raw(y),W=p.length,K=stock(p),g=W-w;
 assert(g===0||g===1,"width");
 if(k>0){counts.stock++;assert(g===1?K===k-1:(K===k||K===Math.max(0,k-2)),"stock transfer "+n);assert(W+K<=w+k,"potential");}
 if(K>=3&&k===0){counts.reset++;let a=(W-K)/2;assert(q.slice(a,w-a).length===K-g&&q.slice(a,w-a).every(x=>x===9),"reset core "+n);}
 for(let e=Math.floor(w/2)+1;e<=w;e++){let R=10n**BigInt(e)-1n;if(n%R===0n){counts.highRank++;assert(k===2*e-w,"source rank");assert(e<=Math.floor((W+K)/2)+1,"alias bound");if(K>0)assert(e===(W+K)/2||e===(W+K)/2+1,"alias choices");}
 if(y%R===0n&&k>0){counts.nextRank++;assert(e===(w+k)/2,"next rank "+n);}}
 counts.checked++;
 }
 for(let n=1n;n<=20000n;n++)test(n);
 let st=19371;const rnd=m=>{st=(Math.imul(st,1664525)+1013904223)>>>0;return st%m};
 for(let j=0;j<1500;j++){let a=1+rnd(10),b=1+rnd(25),h=String(1+rnd(9)),l="";for(let i=1;i<a;i++)h+=String(rnd(10));for(let i=0;i<a;i++)l+=String(rnd(10));let n=BigInt(h+"9".repeat(b)+l);for(let i=0;i<12;i++){test(n);n=step(n);}}
 for(let j=0;j<600;j++){let e=2+rnd(50),h=rnd(e),D=1n+BigInt(rnd(1000000))%(10n**BigInt(h));test(D*(10n**BigInt(e)-1n));}
 for(let j=0;j<200;j++){let t=2+rnd(12),l=2+rnd(20),f=2*t+l,Q=10n**BigInt(f),d=9n*BigInt(1+rnd(100));if(d>=10n**BigInt(l)||d%10n===0n)continue;let E=(Q-1n)*(Q+10n**BigInt(t)*d+1n);let n=step(E),k=stock(raw(n)),G=0;while(k>0){let y=step(n),K=stock(raw(y));G+=Number(String(y).length>String(n).length);assert(G<=2*(t-1),"stock budget");test(n);n=y;k=K;}counts.strictExit++;}
 return counts;
}
console.log(check());
