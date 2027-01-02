/* Exact Pal5 stride predecessor into the established inner rank
doubling family. All steps ordinary decimal reverse-and-add. */
const R=n=>BigInt([...n.toString()].reverse().join("")),
 f=n=>n+R(n),pow=n=>10n**BigInt(n);
const assert=(b,m)=>{if(!b)throw Error(m)};
function fold(n){let s=String(n),q=[];for(let i=0;i<s.length/2;i++)q.push(+s[i]+ +s[s.length-1-i]);return q}
let cases=0,rows=0;
for(let r=1;r<=6;r++)for(let g=0;g<=4;g++)for(let k=1;k<=5;k++){
 let a=2*r-1,w=3*r+g,l=w-a,s=2*w-a,m=2*k*s,h=k*s-r,v=3*r+h+g,u=2*v+m+1;
 let D="5".repeat(a)+"0".repeat(l)+"4"+"9".repeat(l-1),
 E=[...D].map(x=>9-+x).join(""),H=(D+E).repeat(k),
 P=BigInt(H+"5".repeat(a)+[...H].reverse().join("")),
 M=pow(s)*P,A=BigInt("5".repeat(a)),C=5n*pow(m-1)+5n,c=C+1n,
 N=A*(pow(u)+1n)+c*pow(w)*(pow(m)-1n),
 Y=2n*A*(pow(u)+1n)+pow(w)*(pow(2*m)-1n);
 assert(D.length===s&&E.length===s&&String(P).length===2*m+a&&P===R(P),"literal palindrome");
 assert(String(M).length===2*(m+w)&&String(N).length===2*(m+w)&&String(Y).length===2*(m+w)+1,"widths");
 assert(fold(M).join(",")===[...Array(a).fill(5),...Array(l).fill(0),4,...Array(m-2).fill(9),14].join(","),"source full folded word");
 assert(fold(N).join(",")===[...Array(a).fill(10),...Array(l).fill(0),...Array(m).fill(9)].join(","),"target full folded word");
 assert(f(M)===N&&f(N)===Y,"actual F G");
 for(let n of [M,N,Y]){assert(n!==R(n),"nonpal");rows++}
 let half="1".repeat(a)+"0".repeat(l)+"9".repeat(m),
 P1=BigInt(half+[...half].reverse().join("")),M1=10n*P1;
 assert(P1===R(P1)&&String(M1).length===String(Y).length&&f(M1)===f(Y),"Pal1 common future");
 assert(M1!==R(M1)&&f(Y)!==R(f(Y)),"safe common image");
 rows+=2;cases++;
}
console.log(JSON.stringify({PASS:true,cases,rows}));
