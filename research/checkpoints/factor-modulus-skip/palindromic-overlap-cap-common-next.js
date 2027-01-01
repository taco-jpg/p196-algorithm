const rev=n=>BigInt(n.toString().split('').reverse().join(''));
let count=0,div=0,pal=0,fail=0,ex=[];
for(let r=3;r<=11;r++){let Q=10n**BigInt(r),m=r-1,h=Math.ceil(m/2);
 for(let mask=0;mask<Math.min(10**h,1500);mask++){let a=String(mask).padStart(h,'0'),s=a+a.slice(0,Math.floor(m/2)).split('').reverse().join(''),T=BigInt(s);if(!T||10n*T+9n>=Q)continue;let j=1;while(s[m-j]==='0')j++;
 for(let u=1;u<=9;u++){let v=10n*T+BigInt(u),n=(Q-1n)*(BigInt(u)*Q+v),out=n+rev(n),want=11n*Q*Q-11n*10n**BigInt(r-j);count++;if(n===rev(n))pal++;if(out!==want)fail++;if(r%j===0){let B=10n**BigInt(j),z=(B*Q-1n)*(Q-1n)/(B-1n);div++;if(z===rev(z)||z+rev(z)!==out)fail++;if(ex.length<2)ex.push({r,u,j,n:String(n),z:String(z)});}}}
}
console.log(JSON.stringify({count,div,pal,fail,ex}));if(count!==73809||div!==41445||pal||fail)throw Error('literal sanity');
