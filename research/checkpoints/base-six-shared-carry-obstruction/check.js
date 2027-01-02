// Selected Hughes base-6 x(m), pinned Families.lean 89664a694d1fb3bd2b3186a644ab03f634e8323c
// Exact symbolic two-run certificate and shared-carry affine-lift contradiction.
const assert=(p,msg)=>{if(!p)throw new Error(msg)};
const seed=10597199767879923759424316990930862796672101123713351165673551415976972661719017382131n;
const A0='133535',Z0='003443',full=seed.toString(6),M0=full.slice(6,-6);
assert(full.length===110&&full.startsWith(A0)&&full.endsWith(Z0)&&M0.length===98,'provider numeral');
const form=(A,M,Z,h,l)=>({A,M,Z,h,l});
let F=form(A0,M0,Z0,5,0);
function literal(F,k){return F.A+String(F.h).repeat(k)+F.M+String(F.l).repeat(k)+F.Z}
function revAdd(s,B){let d=[...s].map(Number).reverse(),L=d.length,c=[0],e=[];for(let i=0;i<L;i++){let a=d[i]+d[L-1-i]+c[i];e.push(a%B);c.push(+(a>=B));}if(c[L])e.push(1);return {s:e.reverse().join(''),c};}
function addBlock(X,Y,c){assert(X.length===Y.length,'paired length');let out='';for(let i=X.length-1;i>=0;i--){let z=Number(X[i])+Number(Y[X.length-1-i])+c;out=String(z%6)+out;c=+(z>=6);}return [out,c];}
// Process LSD cap, stock, center, stock, MSD cap in actual carry order.
// k >=1 symbolic; h+l=5 ensures each stock transmits its carry unchanged.
// On G, grow caps/center by fixed resegmentation, shrink each stock by one.
function symStep(F){assert(F.A.length===F.Z.length&&F.A[0]!=='0'&&F.h!==F.l,'true caps and stock nonpal');let [Z,c1]=addBlock(F.Z,F.A,0);assert(F.h+F.l===5,'stock complement');let l=5*(1-c1);
let [M,c2]=addBlock(F.M,F.M,c1);let h=5*(1-c2);
let [A,g]=addBlock(F.A,F.Z,c2);
assert(h+l===5,'opposite carry output');
if(g){A='1'+A;M=String(h)+M;Z=String(l)+Z;}
return {F:form(A,M,Z,h,l),g,c1,c2};}
const arr=[];for(let t=0,gcount=0;t<12;t++){let X=symStep(F);assert(X.g===t%2,'actual calendar');
let word=literal(F,12-gcount),D=revAdd(word,6),n=word.length;
assert(word!==[...word].reverse().join(''),'base6 nonpal');
let a=[],b=[];for(let i=0;i<4;i++){a.push(D.c[i]-2*D.c[i+1]);b.push(D.c[n-1-i]-2*D.c[n-i]);}
arr.push({a,b,g:X.g});
assert(D.s===literal(X.F,12-gcount-X.g),'literal vs symbolic');
gcount+=X.g;F=X.F;}
assert(F.A===A0+'5'.repeat(6)&&F.Z==='0'.repeat(6)+Z0&&F.M==='555'+M0+'000'&&F.h===5&&F.l===0,'exact regroup');
for(let m=0;m<6;m++){let s=literal(form(A0,M0,Z0,5,0),m);for(let t=0;t<12;t++){assert(s!==[...s].reverse().join(''),'finite base6 nonpal');s=revAdd(s,6).s;}assert(s===literal(form(A0,M0,Z0,5,0),m+3),'finite base6 return');}
assert(JSON.stringify(arr.slice(0,4))===JSON.stringify(arr.slice(4,8))&&JSON.stringify(arr.slice(0,4))===JSON.stringify(arr.slice(8)),'outer 4-clock waveform');
// Each symbolic phase has caps >=6, so first four actual paired carry corrections
// are independent of k>=1: low carry scans Z; high carry enters A with c2 preserved through PROP.
let gamma=[0,0,0,0];for(let {a,b,g} of arr.slice(0,4)){gamma=gamma.map((S,i)=>g?(i?S+gamma[i-1]+a[i]+b[i-1]:1+S+a[i]):2*S+a[i]+b[i]);}
assert(gamma.join()=== '0,-9,-21,-24','macro affine constant');
// FG twice has linear part 4(I+J)^2 on indices >=1, 4 on index0.
const S0=0,S1=3,S2=-1;
assert(3*S1===9-8*S0&&3*S2===21-8*S1-4*S0,'forced bounded integer prefix');
const numerator=24-8*S2-4*S1;assert(numerator===20&&numerator%3!==0,'integer obstruction');
console.log('PASS base6 symbolic 12 phases, finite6, repeated outer4 carry waveform; shared-carry bounded affine lift impossible (S3=20/3).');
