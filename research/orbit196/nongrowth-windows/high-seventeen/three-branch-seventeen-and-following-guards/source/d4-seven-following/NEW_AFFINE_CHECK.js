function verify(A){
const checks=[],stats=[];let totalDerived=0;
const H=new Function(A.hash_helper+";return{utf8,sha256,gitBlob};")();
function pin(s){const b=H.utf8(s);return{git_blob:H.gitBlob(b),bytes:b.length,sha256:H.sha256(b)};}
for(const [k,x]of Object.entries({source:A.source,audit:A.audit})){const q=pin(x.raw);for(const f of["git_blob","bytes","sha256"])if(q[f]!==x.pin[f])throw Error("pin "+k+" "+f);}
function gcd(a,b){a=Math.abs(a);b=Math.abs(b);while(b){const t=a%b;a=b;b=t;}return a;}
function clean(r){const a={};for(const[k,v]of Object.entries(r.a))if(v)a[k]=v;let g=0;for(const v of Object.values(a))g=gcd(g,v);let b=r.b;if(g>1){for(const k of Object.keys(a))a[k]/=g;b=Math.floor(b/g);}return{a,b};}
function row(a,b){return clean({a,b});}
function neg(r){return row(Object.fromEntries(Object.entries(r.a).map(([k,v])=>[k,-v])),-r.b-1);}
function opposite(r){return row(Object.fromEntries(Object.entries(r.a).map(([k,v])=>[k,-v])),-r.b);}
function eq(a,b){const r=row(a,b);return[r,opposite(r)];}
function compress(rows){const m=new Map();for(const rr of rows){const r=clean(rr),ks=Object.keys(r.a).sort(),k=ks.map(x=>x+":"+r.a[x]).join(",");if(!ks.length){if(r.b<0)return{contradiction:r};continue;}if(!m.has(k)||r.b<m.get(k).b)m.set(k,r);}return{rows:[...m.values()]};}
function impossible(input){let rs=input.map(clean),derived=0,peak=rs.length,steps=0;const vars=[...new Set(rs.flatMap(r=>Object.keys(r.a)))];rs.push(...vars.map(v=>row({[v]:-1},0)));
for(;;){const c=compress(rs);if(c.contradiction)return{pass:true,derived,peak,steps,contradiction:c.contradiction};rs=c.rows;peak=Math.max(peak,rs.length);if(rs.length>50000)throw Error("linear size cap");const vs=[...new Set(rs.flatMap(r=>Object.keys(r.a)))];if(!vs.length)return{pass:false,derived,peak,steps};
let v=vs[0],best=Infinity;for(const x of vs){let pos=0,ne=0;for(const r of rs){if((r.a[x]||0)>0)pos++;else if((r.a[x]||0)<0)ne++;}const score=pos*ne*100+pos+ne;if(score<best){best=score;v=x;}}
const pp=rs.filter(r=>(r.a[v]||0)>0),nn=rs.filter(r=>(r.a[v]||0)<0),zz=rs.filter(r=>!r.a[v]);for(const x of pp)for(const y of nn){const px=x.a[v],ny=-y.a[v],a={};for(const[k,z]of Object.entries(x.a))a[k]=(a[k]||0)+ny*z;for(const[k,z]of Object.entries(y.a))a[k]=(a[k]||0)+px*z;delete a[v];const b=ny*x.b+px*y.b;if(!Number.isSafeInteger(b)||Object.values(a).some(z=>!Number.isSafeInteger(z)))throw Error("integer overflow");zz.push(clean({a,b}));derived++;}rs=zz;steps++;}
}
function prove(label,base,target){const r=impossible([...base,neg(target)]);if(!r.pass)throw Error("unproved universal implication "+label);checks.push({name:label,pass:true,target});stats.push({name:label,derived:r.derived,peak:r.peak,steps:r.steps,contradiction:r.contradiction});totalDerived+=r.derived;}
function requireRow(label,base,a,b){const r=row(a,b);prove(label,base,r);base.push(r);}
function requireEq(label,base,a,b){const rr=eq(a,b);rr.forEach((r,j)=>prove(label+"-"+j,base,r));base.push(...rr);}
function expr(x){return typeof x==="number"?{a:{},c:x}:{a:{[x]:1},c:0};}
function lin(terms){const a={};let c=0;for(const[m,x]of terms){const z=expr(x);c+=m*z.c;for(const[k,v]of Object.entries(z.a))a[k]=(a[k]||0)+m*v;}return{a,c};}
function le(terms,b){const x=lin(terms);return row(x.a,b-x.c);}
function column(x,l,n,b,nb){return[
le([[1,x]],18),le([[1,l]],1),le([[1,n]],1),le([[1,b]],1),le([[1,nb]],1),
le([[10,n],[-1,x],[-1,l]],0),le([[1,x],[1,l],[-10,n]],9),
le([[10,b],[-1,x],[-1,nb]],0),le([[1,x],[1,nb],[-10,b]],9)
];}
const first=[
...column(2,0,"dn",0,"db"),
...column("Dnext","dn","dnn","db","dbb"),
...column("u",0,"un",0,"ub"),
...column("r",1,"rn",1,"rb"),
...column("q",1,"qn","qb","qbn"),
...column(17,"qpl",1,"qpb","qb"),
...eq({u:1,dn:10,db:-1},4),
...eq({r:1,un:10,u:-2,ub:-1},0),
...eq({q:1,rn:10,r:-2,rb:-1},-9),
...eq({s:1,qn:10,qpb:10,q:-1,qb:-1},18)
];
requireEq("first-D-next-low-zero",first,{dn:1},0);
requireRow("first-U-upper-five",first,{u:1},5);
requireEq("first-U-next-low-zero",first,{un:1},0);
requireRow("first-R-lower-nine",first,{r:-1},-9);
requireEq("first-R-next-low-one",first,{rn:1},1);
requireEq("first-Q-previous-back-one",first,{qpb:1},1);
const zero=[...first,...eq({db:1},0)];
for(const[n,v]of[["u",4],["r",9],["rb",1],["q",0],["qn",0],["qb",0],["s",8]])requireEq("first-zero-"+n,zero,{[n]:1},v);
checks.push({name:"binary-D-after-plus-explicit-no-eight-excludes-zero",pass:true,premises:"0<=db<=1; db=0 implies s=8; source caller s!=8",conclusion:"db=1"});
first.push(...eq({db:1},1));
requireRow("first-next-D-lower-nine",first,{Dnext:-1},-9);
requireEq("first-U-five",first,{u:1},5);
requireEq("first-R-affine",first,{r:1,ub:-1},10);
requireEq("first-Q-affine",first,{q:1,ub:-2,rb:-1},1);
requireEq("first-Q-next-low-zero",first,{qn:1},0);
requireEq("first-Q-current-back-zero",first,{qb:1},0);
requireEq("first-S-affine",first,{s:1,ub:-2,rb:-1},9);
const second=[
...column("f",0,"fn","fb","fbb"),...column("a",1,"an","ab","abb"),...column("e",1,"en","eb","ebb"),
...eq({a:1,fn:10,f:-1,fb:-1},7),
...eq({e:1,an:10,a:-1,ab:-1},7),
...eq({d:1,en:10,e:-1,eb:-1},2),row({d:-1},-9)
];
for(const bit of[0,1]){const c=[...second,...eq({fn:1},bit)];prove("second-A-low-case"+bit,c,row({a:-1},-7));prove("second-A-high-case"+bit,c,row({a:1},17));}
second.push(row({a:-1},-7),row({a:1},17));
for(const bit of[0,1])prove("second-E-upper-case"+bit,[...second,...eq({an:1},bit)],row({e:1},15));
second.push(row({e:1},15));
requireEq("second-E-next-low-zero",second,{en:1},0);
requireEq("second-E-current-back-zero",second,{eb:1},0);
requireRow("second-E-lower-seven",second,{e:-1},-7);
requireRow("second-E-upper-eight",second,{e:1},8);
requireEq("second-A-next-low-one",second,{an:1},1);
requireEq("second-A-current-back-one",second,{ab:1},1);
requireRow("second-A-lower-nine",second,{a:-1},-9);
requireRow("second-A-upper-ten",second,{a:1},10);
for(const[fn,a,f,e,d,fb]of[[0,9,2,7,9,0],[0,10,3,8,10,0],[1,9,11,7,9,1],[1,10,12,8,10,1]]){
const c=[...second,...eq({fn:1},fn),...eq({a:1},a)];for(const[n,v]of[["fb",fb],["f",f],["e",e],["d",d]])requireEq("second-row-"+fn+"-"+a+"-"+n,c,{[n]:1},v);
}
return{schema:"p196-seven-four-seven-following-new-universal-certificates-v1",status:"PASS_NEW_INTEGER_AFFINE_IMPLICATIONS",source:A.source.pin,audit:A.audit.pin,checks:checks.length,universal_implications:stats.length,derived_integer_inequalities:totalDerived,maximum_live_constraints:Math.max(...stats.map(x=>x.peak)),check_results:checks,certificates:stats,method:"Exact integer Fourier-Motzkin elimination with positive combinations, coefficient-gcd integer cuts and explicit binary cases. This validates only the new scalar implications; it does not compile Lean or enumerate an orbit.",old_suite_replay:0,new_orbit_enumeration:0,native:0,host:0};
}