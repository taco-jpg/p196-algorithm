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
const base=[
 ...column(8,1,"dn",0,"db"),
 ...column("u",1,"un","ub","ubn"),
 ...column("r","rl","rn","rb","rbn"),
 ...eq({u:1,dn:10,db:-1},17),
 ...eq({r:1,un:10,ub:10,u:-2,ubn:-1},1),
 row({ub:1,rb:1},1)
];
requireEq("D-eight-lower-one-forces-next-lower-zero",base,{dn:1},0);
requireEq("same-DU-gives-U-seventeen-plus-free-D-next-back",base,{u:1,db:-1},17);
requireEq("U-large-forces-current-reflected-one",base,{ub:1},1);
requireEq("U-large-forces-next-lower-one",base,{un:1},1);
requireEq("reflected-sum-bound-forces-R-current-reflected-zero",base,{rb:1},0);
requireRow("same-UR-gives-R-at-least-fifteen",base,{r:-1},-15);
requireRow("R-current-reflected-zero-gives-R-at-most-nine",base,{r:1},9);
const final=impossible(base);
if(!final.pass)throw Error("final contradiction absent");
checks.push({name:"D-eight-impossible-with-free-following-reflected-bits",pass:true,contradiction:final.contradiction});
return{schema:"direct196-nongrowing-one-one-small-back-universal-v1",
 status:"PASS_NEW_INTEGER_AFFINE_IMPLICATIONS",source:A.source.pin,audit:A.audit.pin,
 checks:checks.length,universal_implications:stats.length,derived_integer_inequalities:totalDerived,
 maximum_live_constraints:Math.max(...stats.map(x=>x.peak)),
 check_results:checks,certificates:stats,final,
 method:"Exact integer Fourier-Motzkin elimination with nonnegative variables, positive combinations and coefficient-gcd integer cuts. Only the new scalar implications are checked; no Lean compilation or orbit enumeration.",
 free_variables:["D-next-reflected","U-next-reflected","R-current-lower","R-next-lower","R-next-reflected"],
 new_guard:0,old_suite_replay:0,new_orbit_enumeration:0,native:0,host:0};
}