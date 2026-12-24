// Computational control only. Run: node support_computation.js
const rows=[];
for(let x=0;x<=18;x++)for(let c=0;c<=1;c++)for(let u=0;u<10;u++){
 const h=Math.floor((x+1)/10),y=c===0?(u+10-h)%10:9+(u+1-h)%10;
 const q=[10,x,y,18*c,y,x,10],carry=[0];
 for(const z of q)carry.push(Math.floor((z+carry.at(-1))/10));
 const digits=q.map((z,i)=>(z+carry[i])%10).concat(carry[7]);
 const target=digits.map((z,i)=>z+digits[digits.length-1-i]);
 const a=(x+1)%10+Math.floor((x+c)/10),b=u+(x+c)%10;
 if(q.some(z=>z<0||z>18)||carry[5]!==c||carry[7]!==1||
    target[0]!==1||target[1]!==a||target[2]!==b)
   throw Error(JSON.stringify({x,c,u,y,q,carry,digits,target,a,b}));
 rows.push({x,c,u,y,source:q,carry,digits,target,a,b});
}
const pairs=[...new Map(rows.map(r=>[r.a+","+r.b,{a:r.a,b:r.b}])).values()];
for(let a=0;a<=18;a++)for(let b=0;b<=18;b++){
 const support=(a===0&&9<=b)||(1<=a&&a<=10&&a<=b+2&&b<=a+9);
 if(support!==pairs.some(p=>p.a===a&&p.b===b))throw Error("support mismatch");
}
console.log(JSON.stringify({rawCount:rows.length,pairCount:pairs.length,rows,pairs},null,2));
