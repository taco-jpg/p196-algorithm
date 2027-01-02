const rev=n=>BigInt([...String(n)].reverse().join(""));
const f=n=>n+rev(n);
const safe=n=>n!==rev(n);
const K=(a,b)=>(10n**BigInt(a)-1n)*(10n**BigInt(b)-1n);
const assert=(x,msg)=>{if(!x)throw Error(msg)};
let odd=0,even=0;for(let a=2;a<=40;a++)for(let b=2;b<=a;b++){
 if(b%2===0){const n=K(a,b)/11n,k=K(a,b-1),y=f(n);
 assert(y===f(k)&&safe(n)&&safe(k)&&safe(y),"even "+[a,b]);even++;}
 if(a%2===0&&b%2===1&&b>=3&&a>b){const n=K(a,b)/11n,k=K(a-1,b),x=f(n),s=f(k),y=f(x),d=a+b-1,k0=(b-1)/2,j=(a-b-1)/2,Z=10n**BigInt(b-1),P=10n**BigInt(a-b);
 assert(String(n)==="90".repeat(k0)+"81".repeat(j)+"8"+"09".repeat(k0)+"1","digits "+[a,b]);
 assert(10n*rev(n)===n+10n**BigInt(d)-1n,"rev "+[a,b]);
 assert(x===Z*(P*(11n*Z-1n)-1n)&&y===(11n*Z+99n)*(P*Z-1n)&&y===f(s),"odd "+[a,b]);
 assert([n,x,s,y].map(t=>String(t).length).join()===[d,d+1,d+1,d+1].join(),"width "+[a,b]);
 assert([n,x,s,y,k].every(safe),"safe "+[a,b]);odd++;}
}console.log(JSON.stringify({odd,even,failures:0}));