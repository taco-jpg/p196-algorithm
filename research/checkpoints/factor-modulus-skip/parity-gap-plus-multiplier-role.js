const f=n=>n+BigInt([...String(n)].reverse().join(""));
const safe=n=>n!==BigInt([...String(n)].reverse().join(""));
const K=(a,b)=>(10n**BigInt(a)-1n)*(10n**BigInt(b)-1n);
let overlap=0,disjoint=0;
for(let b=3;b<=30;b++)for(let t=3;t<=b;t+=2)for(let h=1;h<=t+8;h++){
 if(h<t-1&&h%2===0)continue;
 let a=b+h,c=(10n**BigInt(t)+1n)/11n,n=c*K(a,b),y=f(n),partner=h>=t-1?K(a,b+t-1):K(b+t,a-1),target=h>=t-1?11n*10n**BigInt(b+t-2)*(10n**BigInt(a)-1n):11n*10n**BigInt(a-2)*(10n**BigInt(b+t)-1n);
 if(y!==target||y!==f(partner)||!safe(n)||!safe(y)||!safe(partner)||String(n).length!==a+b+t-1||String(y).length!==a+b+t)throw Error([a,b,t]);
 if(h>=t-1)disjoint++;else overlap++;
}
console.log(JSON.stringify({overlap,disjoint,failures:0}));