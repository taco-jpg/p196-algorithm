const x=10n,R=n=>BigInt([...String(n)].reverse().join("")),f=n=>n+R(n);const assert=(b,m)=>{if(!b)throw Error(m)};
let cases=0,qedges=0,tedges=0,rows=0;
function run(s,j){let m=s.length+1,S=BigInt(s),H=x**BigInt(m+1-j)*BigInt("1".repeat(j));assert(s===[...s].reverse().join(""),"pal mask");
let N1=55n*(x**BigInt(m)-1n)+891n*S,N2=99n*H+1881n*S,N3=99n*H+19701n*S-99n,N4=22n*x**BigInt(m+1)-121n*x**BigInt(m+1-j)+30393n*S-11n*x**BigInt(j)-88n;
assert(f(N1)===N2&&f(N2)===N3&&f(N3)===N4,"actual forward");
assert(R(N4)===N4-990n*S,"N4 reverse");
for(let [i,n] of [N1,N2,N3,N4].entries()){assert(n!==R(n),"safe N"+i);assert(String(n).length===m+(i===0?2:3),"width N"+i);rows++}
for(let C=121;C<=198;C+=11){let Q=10n*x**BigInt(m+1)-100n+90n*BigInt(C)*S;assert(String(Q).length===m+3&&Q!==R(Q)&&f(Q)===N3,"Q "+C);qedges++;rows++}
for(let C of [308,319]){let T=20n*x**BigInt(m+1)-90n+90n*BigInt(C)*S,d=[...String(T)].reverse().map(Number),Tp=T-9n*x**BigInt(j)-2n*x**BigInt(m+2-j);assert(d[j]===9&&d[m+2-j]===3,"pair");assert(String(Tp).length===m+3&&Tp!==R(Tp)&&f(Tp)===N4,"T "+C);tedges++;rows++}
cases++}
for(let j=3;j<=9;j++)for(let h=4;h<=10;h++)for(let g=4;g<=8;g++){let half="0".repeat(j)+"1".repeat(h)+"0".repeat(g);run(half+[...half].reverse().join(""),j);run(half+"1".repeat(4)+[...half].reverse().join(""),j)}
for(let i=0;i<16;i++){let j=3+i%4,half="0".repeat(j);for(let k=0;k<7;k++)half+=(k%2?"0":"1").repeat(4+((i>>k)&1));run(half+[...half].reverse().join(""),j)}
console.log({status:"PASS",cases,qedges,tedges,rows});