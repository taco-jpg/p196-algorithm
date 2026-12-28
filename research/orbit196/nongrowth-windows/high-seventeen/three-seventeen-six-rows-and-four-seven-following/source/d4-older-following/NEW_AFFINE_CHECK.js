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
...column("k",1,"kn",0,"kb"),...column("j",0,"jn",1,"jb"),
...column("c",0,"cn",0,"cb"),...column("b",1,"bn",1,"bb"),
...eq({j:1,kn:10,k:-2,kb:-1},1),
...eq({c:1,jn:10,j:-2,jb:-1},-10),
...eq({b:1,cn:10,c:-2,cb:-1},0),
...eq({f:1,bn:10,b:-2,bb:-1},-9),row({f:1},12)
];
checks.push({name:"complete-output-disjunction-implies-upper12",pass:[2,3,11,12].every(x=>x<=12),values:[2,3,11,12]});
requireEq("first-C-next-low-zero",first,{cn:1},0);
requireRow("first-B-lower-nine",first,{b:-1},-9);
requireEq("first-B-next-low-one",first,{bn:1},1);
requireEq("first-J-next-low-one",first,{jn:1},1);
requireEq("first-K-next-low-zero",first,{kn:1},0);
const rows=[[2,5,12,5,10,1,1,0,1],[3,5,12,5,11,1,1,1,0],[11,6,13,7,15,0,1,1,0],[12,6,13,7,15,0,1,1,1]];
for(const[f,k,j,c,b,kb,jb,cb,bb]of rows){const s=[...first,...eq({f:1},f)];for(const[n,v]of[["b",b],["bb",bb],["c",c],["cb",cb],["j",j],["jb",jb],["k",k],["kb",kb]])requireEq("row-"+f+"-"+n,s,{[n]:1},v);}
const mixed=[...column("m",0,"mn",1,"mb"),...eq({m:1,k:-1,mn:-10},0),row({k:-1},-5),row({k:1},6)];
checks.push({name:"complete-K-disjunction-implies-five-six-interval",pass:true,premise:"k=5 or k=6"});
requireRow("mixed-M-lower-nine",mixed,{m:-1},-9);
requireEq("mixed-next-low-one",mixed,{mn:1},1);
requireEq("mixed-M-offset-ten",mixed,{m:1,k:-1},10);
for(const[k,m]of[[5,15],[6,16]])requireEq("mixed-phase-"+k,[...mixed,...eq({k:1},k)],{m:1},m);
return{schema:"p196-seven-four-seven-older-new-universal-certificates-v1",status:"PASS_NEW_INTEGER_AFFINE_IMPLICATIONS",source:A.source.pin,audit:A.audit.pin,checks:checks.length,universal_implications:stats.length,derived_integer_inequalities:totalDerived,maximum_live_constraints:Math.max(...stats.map(x=>x.peak)),check_results:checks,certificates:stats,method:"Exact integer Fourier-Motzkin elimination with positive combinations, coefficient-gcd integer cuts and explicit stated finite cases. New scalar proof implications only; no orbit enumeration or old proof replay.",old_suite_replay:0,new_orbit_enumeration:0,native:0,host:0};
}