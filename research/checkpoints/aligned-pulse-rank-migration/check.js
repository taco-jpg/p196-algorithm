// Exact BigInt replay of aligned 23-marker rank migration. Finite checks only.
const assert=(p,msg)=>{if(!p)throw Error(msg)}
const reverse=n=>BigInt(String(n).split('').reverse().join(''))
const f=n=>n+reverse(n)
const safe=n=>{assert(n>0n&&n!==reverse(n),'unsafe')}
let cases=0,clocks=0,rows=0
for(const r of [4,6,8,10,12,14,16,18,20]){
 const R=10n**BigInt(r), S=10n*R, m=24*(r+1), X=R**BigInt(r+1), Z=X/R
 let n=0n
 for(let i=0;i<=m;i++) n+=BigInt((i%2?-1:1)*(2+(i>0&&i<m&&i%(r+1)===0?2:0)))*R**BigInt(i)
 for(const h of [1,1,1,2,2,3]){
  safe(n);rows++;assert(String(n).length===m*r+h,'width')
  if(h===3)break
  n=f(n);clocks++
 }
 const K=11n*R*R+22n*R+121n, a=22n*R+231n,b=220n*R+231n,T=X**24n
 let Y=132n*T+22n,Yp=Y
 for(let l=1;l<=23;l++){
  let u=Z*X**BigInt(l-1)
  Y+=(l%2?-K:K)*u
  Yp+=(l%2?-a:b)*u
 }
 assert(Y===n,'five-clock output')
 assert(Y%(R-1n)===0n,'old rank')
 assert(Yp%(R-1n)===2079n,'old rank release')
 assert(Yp%(11n*(S-1n))===0n,'new rank')
 assert(String(Yp).length===String(Y).length,'alias width')
 safe(Yp);rows++
 assert(f(Yp)===f(Y),'same literal successor')
 safe(f(Y));rows++;clocks++;cases++
}
console.log({cases,clocks,rows})
