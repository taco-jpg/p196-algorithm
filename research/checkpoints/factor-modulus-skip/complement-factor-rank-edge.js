/* Exact nonpal complement-factor rank edge, even c>=2 and
   odd c=4k+5 companion. True shorter G / wider F literal equality.
   No component equivalence inferred from factor divisibility alone. */
const assert=(x,m)=>{if(!x)throw Error(m)},R=n=>BigInt([...String(n)].reverse().join("")),f=n=>n+R(n);
const val=a=>BigInt(a.slice().reverse().join(""));
function raw(n){let s=String(n),q=[];for(let i=0;i<Math.floor(s.length/2);i++)q.push(+s[i]+ +s[s.length-1-i]);return {q,c:s.length%2?2*+s[Math.floor(s.length/2)]:null}}
let even=0,odd=0,rows=0;
function test(c,H,qs,cc){
 let r=c+1,T=10n**BigInt(r),Q=10n*T,A=10n**BigInt(c),B=A-R(H-1n),K=H*T+B;
 let x=Array(r).fill(0),y=x.slice(),z=x.slice();
 x[0]=2;z[c-1]=9;z[0]=5;y[0]=2;x[c-1]=5;y[c-1]=5;y[c]=8;
 for(let j=1;j<c-1;j++){
   let jj=c-1-j;
   if(j===jj){assert(qs[j]===0&&c%2===1,"center column");y[j]=9}
   else if(qs[j]===11){x[j]=5;z[jj]=6;y[j]=4;y[jj]=3}
 }
 for(let j=0;j<r;j++)assert(x[j]+y[j]+z[j]===(j===r-2?19:j===r-1?8:9),"block column");
 let xv=val(x),yv=val(y),zv=val(z),n=zv*T*T+yv*T+xv,m=H*T*(Q-1n),Y=K*(Q-1n);
 assert(xv+yv+zv===T-1n&&n===(T-1n)*(zv*T+zv+yv+1n),"short factor");
 assert(String(n).length===3*c+2&&String(m).length===3*c+3&&String(Y).length===3*c+3,"widths");
 let got=raw(n);assert(got.q.join(",")===qs.join(",")&&got.c===cc,"actual complete folded row");
 assert(f(n)===Y&&f(m)===Y,"literal same future");
 assert(Y%(Q-1n)===0n&&Y%(T-1n)!==0n,"actual old factor release and new retained");
 assert([n,m,Y].every(n=>n!==R(n)),"all safe");
 rows+=3;
}
for(let k=1;k<=40;k++){
 let c=2*k,H=BigInt("1".repeat(c-1)+"2"),q=[];
 for(let j=0;j<k-1;j++)q.push(11,0);q.push(11,10,8,...Array(k).fill(7));
 test(c,H,q,null);even++;
}
for(let k=0;k<30;k++){
 let u=2*k+1,c=2*u+3,H=BigInt("1".repeat(u+1)+"0"+"1".repeat(u)+"2"),q=[];
 for(let j=0;j<(u+1)/2;j++)q.push(11,0);q.push(0);for(let j=0;j<(u-1)/2;j++)q.push(11,0);q.push(11,10,8,...Array(u+1).fill(7));
 test(c,H,q,18);odd++;
}
console.log(JSON.stringify({PASS:true,even,odd,rows}));
