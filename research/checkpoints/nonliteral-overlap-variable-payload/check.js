const rev=n=>BigInt(String(n).split('').reverse().join('')),f=n=>n+rev(n);
const fold=n=>{let d=String(n).split('').map(Number),m=Math.floor(d.length/2);return [Array.from({length:m},(_,i)=>d[i]+d[d.length-1-i]),d.length%2?2*d[m]:null]};
const arr=(v,c)=>Array(c).fill(v),assert=(x,s)=>{if(!x)throw Error(s)};
let cases=0,clocks=0,safe=0;
for(const [u,k,C] of [[3,1,"0"],[3,1,"9"],[3,2,"696"],[4,3,"07870"],[5,2,"999"],[6,4,"1234321"],[9,2,"111"]]){
 const r=2*(u+k),R=10n**BigInt(r),S=10n*R,A=BigInt('1'.repeat(u)+C+'1'+'0'.repeat(u)),N=(R-1n)*(R+A+1n),D=BigInt('1'.repeat(u)+'0'.repeat(2*k)+'8'.repeat(u)),P=(S-1n)*(D+1n),Y=11n*P;
 let n=N;
 function step(g){assert(rev(n)!==n,'unsafe');safe++;const L=String(n).length;n=f(n);assert(String(n).length===L+g,'clock');clocks++}
 assert(JSON.stringify(fold(N))===JSON.stringify([[...arr(10,u),...arr(9,2*k),8,...arr(17,u-1)],18]),'source fold');
 step(1);step(0);assert(n===Y&&n%(R-1n)!==0n&&String(P)==='1'.repeat(u)+'0'.repeat(2*k)+'8'.repeat(u)+'9'+'8'.repeat(u)+'9'.repeat(2*k)+'1'.repeat(u),'rank quotient');
 const m=2*k-1,ds=[`1${'2'.repeat(u-1)}1${'0'.repeat(m)}9${'7'.repeat(u-1)}8`,`2${'4'.repeat(u-1)}2${'0'.repeat(m)}8${'5'.repeat(u-1)}7`,`4${'8'.repeat(u-1)}4${'0'.repeat(m)}6${'1'.repeat(u-1)}5`,`9${'7'.repeat(u-2)}68${'0'.repeat(m)}1${'2'.repeat(u-2)}31`];
 for(let i=0;i<4;i++){assert(n===(S-1n)*(BigInt(ds[i])+1n),'cap'+i);step(i===3?1:0)}
 const E=BigInt(`84${'5'.repeat(u-3)}46${'9'.repeat(m)}25${'4'.repeat(u-3)}52`);
 assert(BigInt(ds[3])-rev(BigInt(ds[3]))===E&&n===(S-1n)*(S+E+1n),'first overlap');
 step(0);
 const U=11n*S+E-10n*rev(E),B=U-1n-9n*S,V=10n*rev(B)-B;
 assert(n===(S-1n)*U&&B%100n===71n,'retained factor');
 step(1);
 assert(10n*n===190n*S*S-(10n*V+171n)*S+10n*V+80n,'borrowful exit');
 const [q,c]=fold(n);assert(rev(n)!==n&&n%(S-1n)!==0n&&n%(10n*S-1n)!==0n&&q[0]===8&&q.at(-1)===(u===3?8:7)&&c===null,'final');safe++;cases++;
}
console.log(JSON.stringify({status:'PASS',cases,clocks,safeRows:safe}));