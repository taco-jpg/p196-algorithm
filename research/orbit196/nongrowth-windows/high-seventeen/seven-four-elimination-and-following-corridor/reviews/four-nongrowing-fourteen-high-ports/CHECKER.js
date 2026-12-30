function review(I){
const H=new Function(I.hash_helper+";return{utf8,sha256,gitBlob};")(),P=new Function(I.parser+";return{decl,compact,prop,project,spine,closeAt};")(),checks=[];
function ok(name,yes,detail){if(!yes)throw Error("FAILED "+name+(detail===undefined?"":" "+JSON.stringify(detail)));checks.push({name,pass:true,...(detail===undefined?{}:{detail})});}
function pin(raw){const b=H.utf8(raw);return{git_blob:H.gitBlob(b),bytes:b.length,sha256:H.sha256(b)};}
function verify(x,name){const p=pin(x.raw);ok("whole-"+name,["git_blob","bytes","sha256"].every(k=>p[k]===x.pin[k]));}
function block(src,name){const at=src.search(new RegExp("^(?:private )?theorem "+name+"\\b","m"));if(at<0)throw Error("missing declaration "+name);const rest=src.slice(at+1),next=rest.search(/\n(?:private theorem |theorem |#print axioms |end )/);return(next<0?src.slice(at):src.slice(at,at+1+next)).trim();}
function dec(src,name){return P.decl(block(src,name).replace(/^private theorem /,"theorem "),"theorem "+name);}
function args(s){const out=[];let d=0,t="";for(const c of s.trim()){if("([{⟨".includes(c))d++;if(")]}⟩".includes(c))d--;if(/\s/.test(c)&&d===0){if(t){out.push(t);t="";}}else t+=c;}if(t)out.push(t);if(d)throw Error("argument delimiters");return out;}
function canon(s){return P.compact(s).replace(/[()]/g,"");}
function sub(s,env){return s.replace(/\b[A-Za-z_][A-Za-z_0-9']*\b/g,x=>Object.hasOwn(env,x)?"("+env[x]+")":x);}
for(const[k,x]of Object.entries(I.artifacts))verify(x,k);
verify(I.donor,"whole-reviewed-helper-donor");verify(I.foundation,"Foundation");
const src=I.artifacts.source.raw,audit=I.artifacts.audit.raw,meta=JSON.parse(I.artifacts.metadata.raw),D=dec(src,I.endpoint),A=dec(audit.replace(/^example\b/m,"theorem full_audit"),"full_audit");
ok("Foundation-only-import",JSON.stringify(src.match(/^import .+$/gm))===JSON.stringify(["import P196.Foundations.LychrelDigitSums"]));
ok("one-public",JSON.stringify([...src.matchAll(/^theorem (\w+)/gm)].map(x=>x[1]))===JSON.stringify([I.endpoint]));
ok("full23-count",D.names.length===23&&new Set(D.names).size===23);
ok("full23-order",JSON.stringify(D.names)===JSON.stringify(["k","j","c","b","f","N","i","hk","hj","hc","hb","hi","hKNG","hJNG","hCNG","hBNG","hKJ","hJC","hCB","hBF","hLow","hBack","hK"]));
ok("complete-audit-domain",D.domain===A.domain);
ok("complete-audit-result",P.compact(D.result)===P.compact(A.result));
ok("complete-audit-application",P.compact(A.body)==="byexact"+I.module+"."+I.endpoint+D.names.join(""));
ok("metadata-whole-header",meta.publics.length===1&&P.compact(meta.publics[0].header)===P.compact(D.header)&&meta.publics[0].arity===23);
ok("metadata-whole-result",P.compact(meta.publics[0].returnType)===P.compact(D.result));
for(const k of["source","audit"])ok("metadata-"+k,["git_blob","bytes","sha256"].every(n=>meta[k][n]===pin(I.artifacts[k].raw)[n]));
ok("exact-interior-room",D.groups.find(g=>g.names.includes("hi")).type==="i<N");
ok("no-positive-index-premise",!D.domain.includes("0<i")&&!D.domain.includes("0 < i"));
ok("no-B-current-back-premise",P.compact(D.groups.find(g=>g.names.includes("hBack")).type)==="backCarrykNi=1∧backCarryjNi=1∧backCarrycNi=1");
ok("four-current-lower-ports",P.compact(D.groups.find(g=>g.names.includes("hLow")).type)==="carryki=1∧carryji=0∧carryci=1∧carrybi=1");
ok("only-current-K-bound",P.compact(D.groups.find(g=>g.names.includes("hK")).type)==="ki≤14");
ok("no-F-admissibility-or-guard",!D.domain.includes("Admissible N f")&&!D.domain.includes("Guard")&&!D.domain.includes("Palindrome"));
ok("no-unsafe-or-unchecked-proof",!/\bsorry\b|\badmit\b|^axiom |native_decide|by_contra|set_option linter|warningAsError false/m.test(src+audit));
ok("public-assembly-no-broad-omega",!D.body.includes("omega"));
for(const n of["back_bit","growing_balance","nongrowing_balance","column_constraints"])ok("literal-reviewed-helper-"+n,block(src,n)===block(I.donor.raw,n));
for(const n of["carry_bounded","column_equation","back_column_equation","output_bounded","next_column_no_overflow","next_column_overflow_interior"])ok("Foundation-public-"+n,new RegExp("theorem "+n+"\\b").test(I.foundation.raw));
const constraint=dec(src,"column_constraints"),C=P.spine(P.prop(constraint.result));
const cs=["q i≤18","carry q i≤1","carry q (i+1)≤1","backCarry q L i≤1","backCarry q L (i+1)≤1","10*carry q (i+1)≤q i+carry q i","q i+carry q i≤10*carry q (i+1)+9","10*backCarry q L i≤q i+backCarry q L (i+1)","q i+backCarry q L (i+1)≤10*backCarry q L i+9"];
ok("complete-nine-column-constraints",C.length===9&&C.every((x,i)=>P.compact(x.raw)===P.compact(cs[i])));
const privateNames=["narrow_k_fourteen_high","narrow_j_high_nine","narrow_c_nine_zero","narrow_b_zero_output","narrow_j_nine_kback_zero"];
const priv=Object.fromEntries(privateNames.map(n=>[n,dec(src,n)]));
for(const n of privateNames)ok("small-Nat-proof-"+n,priv[n].body==="by\n  omega"&&priv[n].groups[0].type==="Nat"&&priv[n].groups[0].names.length<=5);
const callSpecs=[
["kRow","narrow_k_fourteen_high",["(k i)","(j i)","(carry k (i+1))","(backCarry k N (i+1))","(backCarry j N (i+1))","hK","hKCol.2.2.2.2.1","hJCol.2.2.2.2.1","kLo","kHi","kBack","jBack","eK"]],
["jRow","narrow_j_high_nine",["(j i)","(c i)","(carry j (i+1))","(backCarry j N (i+1))","(backCarry c N (i+1))","jChoice","hJCol.2.2.2.2.1","hCCol.2.2.2.2.1","jLo","jHi","jBack","cBack","eJ'"]],
["cRow","narrow_c_nine_zero",["(c i)","(b i)","(carry c (i+1))","(backCarry c N (i+1))","jRow.2.2.2","hCCol.2.2.2.2.1","cLo","cHi","cBack","eC"]],
["bRow","narrow_b_zero_output",["(b i)","(f i)","(carry b (i+1))","(backCarry b N i)","(backCarry b N (i+1))","cRow.2.2","hBCol.2.2.2.1","hBCol.2.2.2.2.1","bLo","bHi","hBCol.2.2.2.2.2.2.2.1","eB"]],
["kBackZero","narrow_j_nine_kback_zero",["(j i)","(backCarry k N (i+1))","jRow.1","kRow.2.2"]]
];
const env={};
for(const q of["K","J","C","B"])env["h"+q+"Col"]=P.prop(sub(constraint.result,{q:q.toLowerCase(),L:"N"}));
for(const[name,lemma,expected]of callSpecs){const label="have "+name+" := "+lemma,at=D.body.indexOf(label);if(at<0)throw Error(label);const rest=D.body.slice(at+label.length),end=rest.search(/\n  (?:have|exact) /),actual=args(end<0?rest:rest.slice(0,end));ok("complete-private-application-"+name,JSON.stringify(actual)===JSON.stringify(expected),actual);ok("private-arity-"+name,actual.length===priv[lemma].names.length);const substitutions=Object.fromEntries(priv[lemma].groups[0].names.map((x,i)=>[x,actual[i]]));env[name]=P.prop(sub(priv[lemma].result,substitutions));}
const projectionRecords=[];
for(const m of D.body.matchAll(/\b(h[KJCB]Col|kRow|jRow|cRow|bRow)\.([12](?:\.[12])*)/g)){const p=P.project(env[m[1]],m[2].split(".").map(Number));projectionRecords.push({term:m[0],type:p.raw});}
ok("all-proof-projections-defined",projectionRecords.length>=30,projectionRecords);
const finals=["kRow.1","jRow.1","jRow.2.2.2","cRow.2.2","kRow.2.1","jRow.2.1","cRow.1","bRow.1","kBackZero","jRow.2.2.1","cRow.2.1","bRow.2.1","bRow.2.2"],conclusion=P.spine(P.prop(D.result));
ok("complete-thirteen-result-fields",conclusion.length===13);
for(let i=0;i<finals.length;i++){const term=finals[i],bits=term.split("."),type=bits.length===1?env[bits[0]].raw:P.project(env[bits[0]],bits.slice(1).map(Number)).raw;ok("final-field-"+i,canon(type)===canon(conclusion[i].raw),{term,type,conclusion:conclusion[i].raw});}
ok("literal-final-constructor",P.compact(D.body).endsWith("exact⟨"+finals.join(",")+"⟩"));
const aliasNames=["kLo","kHi","kBack","jBack","cBack","jChoice","jLo","jHi","eJ'","cLo","cHi","bLo","bHi"];
const proofTypes={hK:D.groups.find(g=>g.names.includes("hK")).type};
for(const name of aliasNames){const marker="have "+name+" :",at=D.body.indexOf(marker);if(at<0)throw Error("missing alias "+name);const end=D.body.indexOf(" := by",at);proofTypes[name]=D.body.slice(at+marker.length,end).trim();}
proofTypes.eK="j i+10*(carry k (i+1)+1)=2*k i+1+backCarry k N (i+1)";
proofTypes.eJ="c i+10*(carry j (i+1)+1)=2*j i+0+backCarry j N (i+1)";
proofTypes.eC="b i+10*(carry c (i+1)+1)=2*c i+1+backCarry c N (i+1)";
proofTypes.eB="f i+10*(carry b (i+1)+backCarry b N i)=2*b i+1+backCarry b N (i+1)";
for(const[q,map,low,back]of[["K","hKJ","hKL","hKB"],["J","hJC","hJL","hJB"],["C","hCB","hCL","hCBk"],["B","hBF","hBL",null]]){
 ok("same-NG-helper-call-"+q,D.body.includes("have e"+q+" := nongrowing_balance "+q.toLowerCase()+" N i h"+q.toLowerCase()+" hi h"+q+"NG"));
 ok("exact-NG-rewrite-"+q,D.body.includes("rw ["+[map,low,back].filter(Boolean).join(",")+"] at e"+q));
}
function typeOf(term){if(proofTypes[term])return proofTypes[term];const b=term.split(".");if(env[b[0]])return(b.length===1?env[b[0]]:P.project(env[b[0]],b.slice(1).map(Number))).raw;throw Error("unknown proof term "+term);}
const scalarApplicationTypes=[];
for(const[name,lemma,actual]of callSpecs){const de=priv[lemma],values=de.groups[0].names,substitutions=Object.fromEntries(values.map((x,i)=>[x,actual[i]]));for(let i=values.length;i<de.names.length;i++){const formal=de.names[i],expected=sub(de.groups.find(g=>g.names.includes(formal)).type,substitutions),given=typeOf(actual[i]);ok("typed-private-argument-"+name+"-"+formal,canon(expected)===canon(given),{argument:actual[i],expected,given});scalarApplicationTypes.push({call:name,parameter:formal,argument:actual[i],expected,given});}}
function arithmetic(text,env){const tokens=text.match(/[A-Za-z_][A-Za-z_0-9]*|\d+|[()+*]/g)||[];if(tokens.join("")!==P.compact(text))throw Error("arithmetic token "+text);let at=0;function atom(){const x=tokens[at++];if(x==="("){const n=add();if(tokens[at++]!==")")throw Error("close");return n;}if(/^\d+$/.test(x))return Number(x);if(Object.hasOwn(env,x))return env[x];throw Error("variable "+x);}function mul(){let n=atom();while(tokens[at]==="*"){at++;n*=atom();}return n;}function add(){let n=mul();while(tokens[at]==="+"){at++;n+=mul();}return n;}const n=add();if(at!==tokens.length)throw Error("remaining arithmetic "+text);return n;}
function evalProp(n,env){if(n.kind==="and")return evalProp(n.left,env)&&evalProp(n.right,env);if(n.kind==="or")return evalProp(n.left,env)||evalProp(n.right,env);if(n.kind!=="atom")throw Error("non-scalar proposition");const m=n.raw.match(/^(.*?)\s*(≤|=|<)\s*(.*?)$/);if(!m)throw Error("comparison "+n.raw);const a=arithmetic(m[1],env),b=arithmetic(m[3],env);return m[2]==="≤"?a<=b:m[2]==="<"?a<b:a===b;}
function scanLemma(name,ranges){const de=priv[name],names=de.groups[0].names,premises=de.groups.slice(1).map(g=>P.prop(g.type)),out=P.prop(de.result),states=[];let examined=0;function loop(i,e){if(i===names.length){examined++;if(premises.every(p=>evalProp(p,e))){if(!evalProp(out,e))throw Error("scalar counterexample "+name+" "+JSON.stringify(e));states.push({...e});}return;}for(const v of ranges[names[i]]){e[names[i]]=v;loop(i+1,e);}}loop(0,{});ok("complete-scalar-implication-"+name,states.length>0,{examined,satisfying:states.length,states});return{name,examined,states,variables:names,premises:de.groups.slice(1).map(g=>g.type),conclusion:de.result};}
const int=n=>Array.from({length:n+1},(_,i)=>i),bits=[0,1];
const scalarReports=[
scanLemma("narrow_k_fourteen_high",{k:int(14),j:int(30),kn:bits,kb:bits,jb:bits}),
scanLemma("narrow_j_high_nine",{j:[9,10],c:int(21),jn:bits,jb:bits,cb:bits}),
scanLemma("narrow_c_nine_zero",{c:[9],b:int(20),cn:bits,cb:bits}),
scanLemma("narrow_b_zero_output",{b:[0],f:int(2),bn:[0],bb:bits,bbn:bits}),
scanLemma("narrow_j_nine_kback_zero",{j:[9],kb:bits})
];
ok("exhaustive-derived-finite-bounds",priv.narrow_k_fourteen_high.domain.includes("(k j kn kb jb : Nat)")&&priv.narrow_j_high_nine.domain.includes("(j c jn jb cb : Nat)"));
const boundArguments=[
{name:"narrow_k_fourteen_high",argument:"The premises give k<=14, kb,jb<=1, 10*kn<=k+1<=15 so kn<=1. Its equality and natural nonnegativity give j<=2*k+1+kb<=30. Thus the listed finite domain covers every Nat assignment."},
{name:"narrow_j_high_nine",argument:"j is9 or10; jb,cb<=1. From10*jn<=j followsjn<=1. The equation givesc<=2*j+jb<=21."},
{name:"narrow_c_nine_zero",argument:"c=9,cb<=1;10*cn<=10 forcescn<=1. The equation givesb<=2*c+1+cb<=20."},
{name:"narrow_b_zero_output",argument:"b=0,bb,bbn<=1;10*bn<=1 forcesbn=0. The equation givesf<=1+bbn<=2."},
{name:"narrow_j_nine_kback_zero",argument:"j=9; either disjunct explicitly fixes kb to0 or1. No unbounded variable remains."}
];
function column(q,low,back){const rows=[];for(const nextLow of[0,1])for(const nextBack of[0,1]){const lowDigit=q+low-10*nextLow,backDigit=q+nextBack-10*back;if(0<=lowDigit&&lowDigit<=9&&0<=backDigit&&backDigit<=9)rows.push({q,low,back,nextLow,nextBack,out:lowDigit+backDigit});}return rows;}
const physical=[];
for(let k=0;k<=14;k++)for(const K of column(k,1,1)){
 const j=K.out;if(j>18)continue;
 for(const J of column(j,0,1)){const c=J.out;if(c>18)continue;
 for(const C of column(c,1,1)){const b=C.out;if(b>18)continue;
 for(const bb of[0,1])for(const B of column(b,1,bb)){
 physical.push({k,j,c,b,f:B.out,kl:1,jl:0,cl:1,bl:1,kb:1,jb:1,cb:1,bb,kn:K.nextLow,jn:J.nextLow,cn:C.nextLow,bn:B.nextLow,kbn:K.nextBack,jbn:J.nextBack,cbn:C.nextBack,bbn:B.nextBack});
 }}}}
function scalarPublic(s){let t=P.compact(s);const reps=[];for(const q of["k","j","c","b"]){reps.push(["backCarry"+q+"N(i+1)",q+"bn"],["backCarry"+q+"Ni",q+"b"],["carry"+q+"(i+1)",q+"n"],["carry"+q+"i",q+"l"],[q+"i",q]);}reps.push(["fi","f"]);reps.sort((a,b)=>b[0].length-a[0].length);for(const[a,b]of reps)t=t.split(a).join(b);return t;}
ok("complete-one-column-physical-projection",physical.length===2,physical);
const sourceResult=P.prop(scalarPublic(D.result)),auditResult=P.prop(scalarPublic(A.result));
for(let i=0;i<physical.length;i++){ok("complete-public-result-state-"+i,evalProp(sourceResult,physical[i]));ok("complete-audit-result-state-"+i,evalProp(auditResult,physical[i]));for(let j=0;j<conclusion.length;j++)ok("public-field-"+j+"-state-"+i,evalProp(P.prop(scalarPublic(conclusion[j].raw)),physical[i]));}
ok("B-current-zero-derived-not-assumed",physical.every(x=>x.bb===0));
ok("F-following-B-port-correlation",physical.every(x=>x.f===1+x.bbn));
ok("both-following-B-ports-preserved",physical.some(x=>x.bbn===0)&&physical.some(x=>x.bbn===1));
ok("complete-outgoing-lower1010",physical.every(x=>[x.kn,x.jn,x.cn,x.bn].join("")==="1010"));
ok("complete-outgoing-reflected-KJC011",physical.every(x=>[x.kbn,x.jbn,x.cbn].join("")==="011"));
ok("author-input-not-executed",I.execution_policy.author_builder===0&&I.execution_policy.author_checker===0&&I.execution_policy.author_linear_solver===0);
const findings=[
"The complete public23 domain, result and literal imported audit were independently compared.",
"The point uses only four SAME nongrowing maps at one index i<N; no strict positive-index or future-room assumption is added.",
"Current lowerK/J/C/B1011 and current reflectedK/J/C111 are exactly the caller assumptions.",
"The current reflectedB value is deliberately absent from the domain and is derived as zero.",
"Four retained Foundation helper blocks are literal copies of the reviewed baeb source, including private visibility.",
"Five new scalar Nat proofs have at most five variables; each finite domain is justified by its own written premises.",
"Every satisfying scalar assignment was evaluated against the literal parsed conclusion, without running the author's solver.",
"The five private applications, all projection terms and every final constructor field were checked against the complete types.",
"An independent four-map column calculation yields exactly two necessary physical coefficient/carry states.",
"Both complete states satisfy every source and audit conclusion field.",
"The outgoing lower pattern1010 and reflectedK/J/C pattern011 remain correlated.",
"The next B reflected carry remains free0/1 and is paired exactly with F1/F2.",
"No palindrome, orbit196 occurrence, future guard, M phase, or whole-word realization is asserted by this supplier.",
"The unused growing helper remains literal; no new imported theorem or hidden scalar bridge is introduced.",
"All author package members were read in full and hash-verified; none of its builder, checker or solver was executed.",
"This independent source review is not Lean compilation, native admission, or a global P196 conclusion."
];
return{schema:"p196-fourteen-high-ports23-independent-review-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",source:pin(src),audit:pin(audit),check_count:checks.length,findings_count:findings.length,checks,findings,scalar_reports:scalarReports,finite_bound_arguments:boundArguments,scalar_application_types:scalarApplicationTypes,projection_records:projectionRecords,complete_physical_states:physical,author_scope_preserved:{checks:102,universal_checks:247,no_author_execution:true},source_corrections:[],native:0};
}
