const x=10n,R=n=>BigInt([...String(n)].reverse().join("")),f=n=>n+R(n);const assert=(b,m)=>{if(!b)throw Error(m)};let cases=0,rows=0;
function run(s,j){let m=s.length+1,S=BigInt(s),p=m+1-j,N1=55n*(x**BigInt(m)-1n)+891n*S,N=N1;
for(let i=0;i<3;i++)N=f(N);let N4=N;
const expected=[
44n*x**BigInt(m+1)-242n*x**BigInt(p)+59796n*S-22n*x**BigInt(j)-176n,
869n*x**BigInt(m)-374n*x**BigInt(p)+118602n*S-451n*x**BigInt(j-1)-242n,
1727n*x**BigInt(m)-5291n*x**BigInt(m-j)+1391841n*S/x+176n*x**BigInt(j-1)-374n
];
for(let t=0;t<3;t++){N=f(N);assert(N===expected[t],"exact"+t);assert(String(N).length===m+(t===2?4:3),"width");assert(N!==R(N),"safe");rows++}
assert(String(N)[0]==="1"&&String(N).at(-1)==="6","F obstruction");
assert(R(expected[0])===429n*x**BigInt(m)-132n*x**BigInt(p)+58806n*S-231n*x**BigInt(j-1)-66n,"reverse5");
assert(R(expected[1])===858n*x**BigInt(m)-1551n*x**BigInt(m-j)+205821n*S/x+627n*x**BigInt(j-1)-132n,"reverse6");
cases++}
for(let j=6;j<=10;j++)for(let h=6;h<=12;h++)for(let g=6;g<=9;g++){let H="0".repeat(j)+"1".repeat(h)+"0".repeat(g);run(H+[...H].reverse().join(""),j);run(H+"1".repeat(6)+[...H].reverse().join(""),j)}
for(let i=0;i<16;i++){let j=6+i%4,H="0".repeat(j);for(let k=0;k<7;k++)H+=(k%2?"0":"1").repeat(6+((i>>k)&1));run(H+[...H].reverse().join(""),j)}
console.log({status:"PASS",cases,rows});