// Run28 exact local block certificate; one prior representative only.
function verify(){
const assert=(x,m)=>{if(!x)throw Error(m)};
const P=[[10,4,0],[0,4,0],[4,10,0],[3,1,0],[3,11,0],[3,10,1],[4,10,0]],U=[[4,9,1],[4,10,0],[4,0,0],[4,10,0]],V=[[4,9,1],[4,10,0],[3,1,0],[10,4,0],[9,4,1],[11,3,0],[10,3,1],[10,4,0],[9,4,1],[10,4,0],[10,3,1],[10,4,0],[10,3,1]];
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b), rev=a=>a.slice().reverse(), str=a=>a.join(""), digits=s=>Array.from(s,Number);
const norm=(a,c=0)=>{let d=[],cs=[];for(const x of a){let y=x+c;c=Math.floor(y/10);d.push(y%10);cs.push(c)}return {d:str(d),c,cs:str(cs)}};
const A=w=>w.map(x=>x[0]),B=w=>rev(w.map(x=>x[1]));
const af=[A(P),A(V).concat(7,B(V)),B(P).concat(4,14,4,rev(B(P))),rev(B(V)).concat(7,rev(A(V))),rev(A(P))], ab=[A(U),B(U),rev(B(U)),rev(A(U))];
const F=["0143334","443002110111183434443344100","11220544454402111","012443344434370111011201444","43334001"], H=["4444","1100","0110","4444"];
let c=0;
for(let i=0;i<5;i++){const z=norm(af[i],c);c=z.c;assert(z.d+(i===4?c:"")===F[i],"p fixed "+i);if(i<4){let v=norm(ab[i],c);assert(v.d===H[i]&&v.c===c,"p pump "+i)}}
let G=rev(F).map(x=>rev(Array.from(x)).join("")), J=rev(H).map(x=>rev(Array.from(x)).join(""));
for(let i=0;i<4;i++){let g=G[i].slice(-1);assert(g===J[i].slice(-1),"rotation");G[i]=G[i].slice(0,-1);G[i+1]=g+G[i+1];J[i]=g+J[i].slice(0,-1)}
const add=(a,b)=>{assert(a.length===b.length,"aligned lengths");return digits(a).map((x,i)=>x+Number(b[i]))};
const RF=["1147667","887412321122280877887678521","12332588998852332","112587678877709222112321478","87667411"],RH=["8888","1111","1111","8888"];
c=0;
for(let i=0;i<5;i++){let v=norm(add(F[i],G[i]),c);assert(v.d===RF[i]&&v.c===0,"R fixed "+i);if(i<4){let t=norm(add(H[i],J[i]),0);assert(t.d===RH[i]&&t.c===0,"R pump "+i)}}
const f=["1147667","741232112228087788767852","2332588998852332","258767887770922211232147","7667411"];
assert(eq(RF,[f[0],"88"+f[1]+"1","1"+f[2],"11"+f[3]+"8","8"+f[4]]),"R resegmentation");
const lo=[f[0]+"8","8"+f[1]+"1","1"+f[2].slice(0,6)],hi=[f[2].slice(10)+"11",f[3]+"88",f[4]];
const O=lo.map((x,i)=>add(x,hi[i]));
assert(eq(O,[[9,6,6,10,9,8,8,9],[10,12,12,8,8,10,10,9,8,9,9,2,17,2,10,9,8,9,10,10,8,8,12,12,10,9],[8,8,9,10,6,6,9]]),"overlap fixed");
assert(eq(add("8888","1111"),[9,9,9,9]),"overlap repeat");
const ca=norm(O[0],0),cb=norm(O[1],0),cc=norm(O[2],1);
assert(ca.cs==="00011000"&&ca.c===0&&cb.cs==="11100111000010110011001111"&&cb.c===1&&cc.cs==="0001000"&&cc.c===0,"overlap trace");
assert(norm([9,9,9,9],0).cs==="0000"&&norm([9,9,9,9],1).cs==="1111","opposite carry fixed points");
// One already-tested Run27 representative (k=1), not a width search.
const k=1,path=P.concat(U,V),a=A(path).concat(7,B(path)),p=a.concat(4,14,4,rev(a)),val=a=>a.reduceRight((x,d)=>x*10n+BigInt(d),0n),reverse=n=>BigInt(n.toString().split("").reverse().join("")),T=n=>n+reverse(n);
const u=45+8*k,Q=10n**BigInt(u),pn=val(p),R=T(pn),Y=(Q+1n)*pn,Z=T(Y),W=T(Z);
const r=f[0]+"8".repeat(4*k+2)+f[1]+"1".repeat(4*k+2)+f[2]+"1".repeat(4*k+2)+f[3]+"8".repeat(4*k+2)+f[4];
assert(val(digits(r))===R&&Z===(Q+1n)*R,"actual R and Z");
const C=BigInt(ca.cs+"0".repeat(4*k)+cb.cs+"1".repeat(4*k)+cc.cs),D=99n*C/10n;
assert(C%10n===0n&&D>0n&&D<Q+1n&&W===(Q+1n)*(T(R)-D)+D&&W%(Q+1n)===D,"actual defect");
assert([Y,Z,W].every(n=>n!==reverse(n)&&n.toString().length===3*u-4),"actual safety/width");
return {fixedNormalization:10,alignedFixedAndPump:9,overlap:"two exact opposed fixed carries",representative:k,defect:D.toString()};
}
console.log(JSON.stringify(verify()));
