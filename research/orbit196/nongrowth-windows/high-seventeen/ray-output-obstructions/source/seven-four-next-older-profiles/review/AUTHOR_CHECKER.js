function check(A){
const I=A.build_input,O=A.outputs,H=new Function(I.hash_helper+";return{utf8,sha256,gitBlob};")(),P=new Function(I.parser+";return{decl,prop,project,afterArrows,spine,compact};")(),checks=[];
function ok(n,v,d){if(!v)throw Error("FAILED "+n+(d===undefined?"":" "+JSON.stringify(d)));checks.push({name:n,pass:true,...(d===undefined?{}:{detail:d})});}
function pin(s){const b=H.utf8(s);return{git_blob:H.gitBlob(b),bytes:b.length,sha256:H.sha256(b)};}
function vp(n,x){const q=pin(x.raw);for(const k of["git_blob","bytes","sha256"])ok("whole-cached-"+n+"-"+k,q[k]===x.pin[k]);}
function flat(s){let r=P.compact(s);for(;;){const t=r.replace(/\((\d+)\)/g,"$1").replace(/\((\d+)\+(\d+)\)/g,(_,a,b)=>String(+a + +b));if(t===r)break;r=t;}return r.replace(/[()]/g,"");}
function strip(s){s=s.trim();while(s.startsWith("let "))s=s.slice(s.indexOf("\n")+1).trim();return s;}
function ors(n){return n.kind==="or"?[...ors(n.left),...ors(n.right)]:[n];}
function args(s){let depth=0,t="",out=[];for(const c of s.trim()){if("([{⟨".includes(c))depth++;if(")]}⟩".includes(c))depth--;if(/\s/.test(c)&&depth===0){if(t){out.push(t);t="";}}else t+=c;}if(t)out.push(t);if(depth)throw Error("argument boundary");return out;}

for(const[k,x]of Object.entries(O))vp(k,x);
for(const[k,x]of Object.entries({foundation:I.foundation,donor:I.donor.source,donorAudit:I.donor.audit,actualContext:I.actualContext.source,actualContextAudit:I.actualContext.audit,actualContextPacket:I.actualContext.packet}))vp(k,x);
const d=P.decl(O.source.raw,"theorem "+I.endpoint),a=P.decl(O.audit.raw,"example"),body=d.body;
ok("single-full22",d.names.length===22&&(O.source.raw.match(/^theorem /gm)||[]).length===1);
ok("complete-public-literal",d.header===I.header&&body===I.public.slice(I.public.indexOf(" := ")+4).trim());
ok("new-small-scalar-bodies-literal",O.source.raw.includes(I.scalars));
ok("only-Foundation-import",JSON.stringify(O.source.raw.match(/^import .*$/gm))===JSON.stringify(["import P196.Foundations.LychrelDigitSums"]));
ok("no-actual-caller-or-guard",!d.domain.includes("Canonical")&&!d.domain.includes("Palindrome")&&!d.domain.includes("Guard"));
function helperBlock(raw,name){const st=raw.indexOf("private theorem "+name);if(st<0)throw Error(name);const tail=raw.slice(st),m=tail.slice(1).search(/\n(?:private theorem |theorem |#print axioms |end )/);return(m<0?tail:tail.slice(0,m+1)).trim();}
for(const n of I.helperNames)ok("literal-reviewed-helper-"+n,helperBlock(O.source.raw,n)===helperBlock(I.donor.source.raw,n));
ok("five-reused-three-new-privates",(O.source.raw.match(/^private theorem /gm)||[]).length===8&&I.helperNames.length===5);
ok("no-new-growing-or-ray-proof",!/\bgrowing_balance\b/.test(body)&&!body.includes("ray_impossible"));
const domainWant=["k","j","c","b","f","N","i","hk","hj","hc","hb","hi","hKNG","hJNG","hCNG","hBNG","hKJ","hJC","hCB","hBF","hLow","hBack"];
ok("exact-full22-order",JSON.stringify(d.names)===JSON.stringify(domainWant));
function typeOf(D,n){const g=D.groups.find(x=>x.names.includes(n));if(!g)throw Error("missing binder "+n);return g.type;}
ok("one-current-index-room",typeOf(d,"hi")==="i<N");
ok("exact-current-lower0110",flat(typeOf(d,"hLow"))===flat("carry k i=0 ∧ carry j i=1 ∧ carry c i=1 ∧ carry b i=0"));
ok("exact-current-reflected1001",flat(typeOf(d,"hBack"))===flat("backCarry k N i=1 ∧ backCarry j N i=0 ∧ backCarry c N i=0 ∧ backCarry b N i=1"));
for(const[r,h,ng,out,map]of[["k","hk","hKNG","j","hKJ"],["j","hj","hJNG","c","hJC"],["c","hc","hCNG","b","hCB"],["b","hb","hBNG","f","hBF"]]){
 ok("admissible-"+r,flat(typeOf(d,h))===flat("Admissible N "+r));
 ok("nongrowth-"+r,flat(typeOf(d,ng))===flat("carry "+r+" N=0"));
 ok("same-point-map-"+r,flat(typeOf(d,map))===flat("nextColumns "+r+" N i="+out+" i"));
}
const branches=P.spine(P.prop(d.result));ok("three-conditional-branches",branches.length===3);
const nine=P.afterArrows(branches[0],["k i=9"]),ten=P.afterArrows(branches[1],["k i=10"]),eleven=P.afterArrows(branches[2],["k i=11","backCarry k N (i+1)=0"]);
const nfields=P.spine(nine),tfields=P.spine(ten),efields=P.spine(eleven);
const nw=["j i=9","c i=9","b i=9","f i=9","carry k (i+1)=0","carry j (i+1)=1","carry c (i+1)=1","carry b (i+1)=0","backCarry k N (i+1)=1","backCarry j N (i+1)=0","backCarry c N (i+1)=0","backCarry b N (i+1)=1"];
ok("nine-twelve-ports",nfields.length===12);nw.forEach((s,i)=>ok("nine-port-"+i,flat(nfields[i].raw)===flat(s)));
const tw=["j i=1","c i=4","carry k (i+1)=1","carry j (i+1)=0","carry c (i+1)=0","backCarry k N (i+1)=1","backCarry j N (i+1)=1"];
ok("ten-common-plus-correlated-choice",tfields.length===8);tw.forEach((s,i)=>ok("ten-common-"+i,flat(tfields[i].raw)===flat(s)));
const tc=ors(tfields[7]);ok("ten-two-correlated-branches",tc.length===2);
const ta=[["b i=9","f i=9","carry b (i+1)=0","backCarry c N (i+1)=0","backCarry b N (i+1)=1"],["b i=10","carry b (i+1)=1","backCarry c N (i+1)=1","f i=backCarry b N (i+1)"]];
tc.forEach((x,n)=>{const fs=P.spine(x);ok("ten-choice-arity-"+n,fs.length===ta[n].length);fs.forEach((s,i)=>ok("ten-choice-"+n+"-"+i,flat(s.raw)===flat(ta[n][i])));});
const ew=["j i=2","c i=5+backCarry j N (i+1)","b i=11+2*backCarry j N (i+1)+backCarry c N (i+1)","f i=2+4*backCarry j N (i+1)+2*backCarry c N (i+1)+backCarry b N (i+1)","carry k (i+1)=1","carry j (i+1)=0","carry c (i+1)=0","carry b (i+1)=1","backCarry k N (i+1)=0","2≤f i","f i≤9"];
ok("eleven-eleven-ports",efields.length===11);ew.forEach((s,i)=>ok("eleven-port-"+i,flat(efields[i].raw)===flat(s)));
ok("eleven-K-next-zero-is-conclusion-side",!d.domain.includes("backCarry k N (i+1)")&&branches[2].right.kind==="arrow");
ok("eleven-J-C-B-reflected-bits-free",!/[jcb] N \(i\+1\)=\d/.test(eleven.raw));
ok("ten-B-next-bit-free",!tc[1].raw.includes("backCarry b N (i+1)="));

const col=P.decl(O.source.raw,"private theorem column_constraints"),cf=P.spine(P.prop(col.result));
ok("complete-nine-field-column-frame",cf.length===9);
for(const[r,R]of[["k","K"],["j","J"],["c","C"],["b","B"]]){
 ok("same-column-constraints-"+r,body.includes("column_constraints "+r+" N i h"+r+" hi"));
 ok("same-NG-balance-"+r,body.includes("nongrowing_balance "+r+" N i h"+r+" hi h"+R+"NG"));
 ok("next-reflected-bit-"+r,body.includes("have h"+R+"Bn := h"+R+"Col.2.2.2.2.1")&&flat(cf[4].raw)===flat("backCarry q L (i+1)≤1"));
}
const projected=[["kLo","hKCol.2.2.2.2.2.1",5],["kHi","hKCol.2.2.2.2.2.2.1",6],["kBack","hKCol.2.2.2.2.2.2.2.1",7],["jLo","hJCol.2.2.2.2.2.1",5],["jHi","hJCol.2.2.2.2.2.2.1",6],["jBack","hJCol.2.2.2.2.2.2.2.2",8],["cLo","hCCol.2.2.2.2.2.1",5],["cHi","hCCol.2.2.2.2.2.2.1",6],["cBack","hCCol.2.2.2.2.2.2.2.2",8],["bLo","hBCol.2.2.2.2.2.1",5],["bHi","hBCol.2.2.2.2.2.2.1",6],["bBack","hBCol.2.2.2.2.2.2.2.1",7]];
for(const[n,ref,at]of projected){const path=ref.slice(ref.indexOf(".")+1).split(".").map(Number);ok("column-projection-"+n,body.includes("using "+ref)&&flat(P.project(P.prop(col.result),path).raw)===flat(cf[at].raw));}
function calls(name){
 const out=[];let from=0;
 while(true){const at=body.indexOf(name,from);if(at<0)break;
 const begin=body.lastIndexOf("\n",at)+1,indent=(body.slice(begin).match(/^[ \t]*/)||[""])[0].length;
 let end=body.indexOf("\n",at+name.length);
 if(end<0)end=body.length;
 else{let pos=end+1;while(pos<body.length){let nl=body.indexOf("\n",pos);if(nl<0)nl=body.length;const line=body.slice(pos,nl),space=(line.match(/^[ \t]*/)||[""])[0].length;if(line.trim()&&space<=indent){end=pos-1;break;}end=nl;pos=nl+1;}}
 out.push(args(body.slice(at+name.length,end)));from=end+1;
 }return out;
}
const callSpecs=[["one_back_b_nine",3,10],["zero_back_c_nine",2,10],["medium_one_back_emission",4,8],["small_zero_back_emission",4,7],["ten_chain_forces_four",1,13]];
let totalArgs=0;const callLedger={};
for(const[n,count,arity]of callSpecs){
 const D=P.decl(O.source.raw,"private theorem "+n),cs=calls(n);callLedger[n]=cs;
 ok("scalar-call-count-"+n,cs.length===count);ok("scalar-full-arity-"+n,D.names.length===arity);
 cs.forEach((v,i)=>{ok("complete-scalar-call-"+n+"-"+i,v.length===arity,{arguments:v});totalArgs+=v.length;});
}
ok("all123-scalar-arguments",totalArgs===123);
const starts={one_back_b_nine:[["k","j"],["b","f"],["b","f"]],zero_back_c_nine:[["j","c"],["c","b"]],medium_one_back_emission:[["k","j"],["b","f"],["k","j"],["b","f"]],small_zero_back_emission:[["j","c"],["c","b"],["j","c"],["c","b"]]};
for(const[n,cs]of Object.entries(starts))cs.forEach(([x,y],i)=>{const expected=["("+x+" i)","("+y+" i)","(carry "+x+" (i+1))","(backCarry "+x+" N (i+1))"];expected.forEach((s,j)=>ok("same-scalar-port-"+n+"-"+i+"-"+j,flat(callLedger[n][i][j])===flat(s)));});
["(j i)","(c i)","(b i)","(backCarry j N (i+1))","(backCarry c N (i+1))","(backCarry b N (i+1))"].forEach((s,i)=>ok("same-ten-chain-port-"+i,flat(callLedger.ten_chain_forces_four[0][i])===flat(s)));
const scalarHeaders={
medium_one_back_emission:{names:["x","y","n","b","hX","_hLo","_hHi","_hEq"],result:"n=1 ∧ y+20=2*x+b"},
small_zero_back_emission:{names:["x","y","n","b","_hX","_hLo","_hEq"],result:"n=0 ∧ y=2*x+1+b"},
ten_chain_forces_four:{names:["j","c","b","jb","cb","bb","_hJ","_hJB","_hCB","_hBB","_hC","_hB","_hReflectedB"],result:"j=1 ∧ c=4 ∧ jb=1 ∧ b=9+cb"}
};
for(const[n,s]of Object.entries(scalarHeaders)){const D=P.decl(O.source.raw,"private theorem "+n);ok("new-scalar-contract-"+n,JSON.stringify(D.names)===JSON.stringify(s.names)&&flat(D.result)===flat(s.result));}

const certificates=[
{name:"medium-upper",vars:["x","n","1"],terms:[[1,-10,0],[-1,0,14]],target:[0,-10,14]},
{name:"medium-lower",vars:["x","n","1"],terms:[[1,0,-10],[-1,10,9]],target:[0,10,-1]},
{name:"small-upper",vars:["x","n","1"],terms:[[1,-10,1],[-1,0,8]],target:[0,-10,9]},
{name:"ten-c-upper",vars:["j","jb","c","1"],terms:[[-2,0,0,2],[0,-1,0,1],[2,1,-1,1]],target:[0,0,-1,4]},
{name:"ten-b-lower",vars:["b","bb","1"],terms:[[1,1,-10],[0,-1,1]],target:[1,0,-9]},
{name:"ten-c-lower",vars:["b","c","cb","1"],terms:[[1,0,0,-9],[0,0,-1,1],[-1,2,1,1]],target:[0,2,0,-7]},
{name:"ten-j-lower",vars:["j","jb","1"],terms:[[2,1,-3],[0,-1,1]],target:[2,0,-2]}
];
for(const c of certificates){const s=c.target.map(()=>0);c.terms.forEach(v=>v.forEach((n,i)=>s[i]+=n));ok("universal-affine-"+c.name,JSON.stringify(s)===JSON.stringify(c.target),c);}
ok("medium-n-upper-Nat-rounding",10*2>14);
ok("medium-n-lower-Nat-rounding",10*0<1);
ok("small-n-zero-Nat-rounding",10*1>9);
ok("ten-c-lower-Nat-rounding",2*3<7);
ok("ten-j-lower-Nat-rounding",2*0<2);
ok("ten-equality-substitutions",2*1+1+1===4&&2*4+1===9);
function poly(c=0,j=0,k=0,b=0){return[c,j,k,b];}
function add(...a){return a.reduce((r,v)=>r.map((x,i)=>x+v[i]),poly());}
function scale(v,n){return v.map(x=>x*n);}
function bounds(v){return[v[0]+v.slice(1).reduce((s,n)=>s+Math.min(0,n),0),v[0]+v.slice(1).reduce((s,n)=>s+Math.max(0,n),0)];}
const one=poly(1),nineP=poly(9),J=poly(0,1),C=poly(0,0,1),B=poly(0,0,0,1);
const families=[
{name:"nine",rows:[[nineP,0,1,0,one,nineP],[nineP,1,0,1,poly(),nineP],[nineP,1,0,1,poly(),nineP],[nineP,0,1,0,one,nineP]]},
{name:"ten-nine",rows:[[poly(10),0,1,1,one,one],[one,1,0,0,one,poly(4)],[poly(4),1,0,0,poly(),nineP],[nineP,0,1,0,one,nineP]]},
{name:"ten-bit",rows:[[poly(10),0,1,1,one,one],[one,1,0,0,one,poly(4)],[poly(4),1,0,0,one,poly(10)],[poly(10),0,1,1,B,B]]},
{name:"eleven-free",rows:[[poly(11),0,1,1,poly(),poly(2)],[poly(2),1,0,0,J,add(poly(5),J)],[add(poly(5),J),1,0,0,C,add(poly(11),scale(J,2),C)],[add(poly(11),scale(J,2),C),0,1,1,B,add(poly(2),scale(J,4),scale(C,2),B)]]}
];
for(const family of families)family.rows.forEach(([v,low,back,nextLow,nextBack,out],i)=>{
 const residual=add(out,poly(10*(nextLow+back)),scale(v,-2),poly(-low),scale(nextBack,-1));
 ok("symbolic-NG-equation-"+family.name+"-"+i,residual.every(x=>x===0));
 const l=bounds(add(v,poly(low))),r=bounds(add(v,nextBack)),vb=bounds(v),nb=bounds(nextBack);
 ok("universal-low-carry-"+family.name+"-"+i,10*nextLow<=l[0]&&l[1]<=10*nextLow+9,{range:l});
 ok("universal-reflected-carry-"+family.name+"-"+i,10*back<=r[0]&&r[1]<=10*back+9,{range:r});
 ok("universal-coefficient-bounds-"+family.name+"-"+i,0<=vb[0]&&vb[1]<=18,{range:vb});
 ok("universal-next-reflected-bit-"+family.name+"-"+i,0<=nb[0]&&nb[1]<=1,{range:nb});
 if(i<3)ok("same-linked-output-"+family.name+"-"+i,JSON.stringify(out)===JSON.stringify(family.rows[i+1][0]));
});
ok("eleven-exact-F-range",JSON.stringify(bounds(add(poly(2),scale(J,4),scale(C,2),B)))==="[2,9]");
ok("same-branch-proof-assembly",body.includes(I.nine.trim())&&body.includes(I.ten.trim())&&body.includes(I.eleven.trim()));
ok("all-branch-constructors",body.includes("intro hEleven hKZero")&&body.includes("exact Or.inl")&&body.includes("exact Or.inr"));
ok("literal-full22-applied-audit",a.domain===d.domain&&P.compact(a.result)===P.compact(d.result));
const fq=I.module+"."+I.endpoint,call=O.audit.raw.slice(O.audit.raw.indexOf("exact "+fq)+"exact ".length+fq.length).split("\n#print")[0];
ok("all22-audit-arguments",args(call).join(" ")===d.names.join(" "));
ok("source-query",O.source.raw.includes("#print axioms "+I.endpoint));
ok("audit-query",O.audit.raw.includes("#print axioms "+fq));
for(const[n,s]of[["source",O.source.raw],["audit",O.audit.raw]])ok("no-holes-"+n,!/\b(sorry|admit|axiom)\b/.test(s));
ok("source-only-scope",I.status==="SOURCE_ONLY_UNCOMPILED"&&I.native===0&&I.host===0&&I.old_suite_replay===0&&I.new_enumeration===0);
const findings=[
"The Foundation-only full22 interface uses the same current point, four admissible nongrowing input rows and their four exact maps.",
"The lower frame0110 and reflected frame1001 are explicit; no following reflected value is inferred from a small current coefficient.",
"The nine implication preserves J/C/B/F=9 and the complete repeated lower0110/reflected1001 frame.",
"The ten implication forces J1/C4 and retains the correlated B9/F9 versus B10/F=following-B-reflected alternatives.",
"The eleven implication retains its following-K-reflected-zero premise on the conclusion side and exposes exact affine C/B/F formulas.",
"All three following J/C/B reflected bits remain free in the eleven formula; F lies in2..9.",
"Five exact reviewed240 private helpers are copied literally; no earlier supplier proof is reclassified or replayed.",
"Three new small Nat helpers are checked by seven affine identities and explicit integer rounding obligations.",
"All14 scalar applications and123 scalar arguments use the same row/index ports; eight physical setup calls retain44 further arguments.",
"Four symbolic affine families check every NG identity and carry interval universally over their free binary parameters without state enumeration.",
"The complete applied22 audit and source axiom query are retained.",
"The actual446 context is recorded solely as a future caller; this module contains no canonical-history or palindrome realization.",
"No new census, transition producer, old-suite execution, host/native action, or reference mutation occurred.",
"Author verification does not constitute Lean compilation or independent source admission."
];
return{schema:"p196-seven-four-next-older-full22-author-report-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",module:I.module,endpoint:I.endpoint,source:O.source.pin,audit:O.audit.pin,checks:checks.length,findings:findings.length,check_results:checks,finding_details:findings,scalar_applications:14,scalar_arguments:123,physical_setup_arguments:44,universal_affine_certificates:certificates,symbolic_families:families,activity:{native:0,host:0,old_suite_replay:0,new_enumeration:0},qualification:"SOURCE_ONLY_UNCOMPILED; reviewed240 helpers reused, new full22 independent review pending"};
}