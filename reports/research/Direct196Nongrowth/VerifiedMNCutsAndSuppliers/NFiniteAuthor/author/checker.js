const {H,U}=new Function(input.utility+"return {H,U};")();
const checks=[],findings=[],calls=[];
function C(id,ok,detail){checks.push({id,pass:!!ok,detail});if(!ok){const e=Error(id);e.partial={checks,findings,calls};throw e;}}
const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),key=w=>JSON.stringify(w),W=w=>"["+w.join(",")+"]",ws=s=>s.replace(/\s+/g," ").trim();
const source=input.bodies.source,audit=input.bodies.audit,E=input.expected;
for(const [name,raw]of Object.entries(input.bodies))C("pin/"+name,same(H.textPin(raw),input.pins[name]),input.pins[name]);
C("imports",same([...source.matchAll(/^import (.+)$/gm)].map(m=>m[1]),E.imports),"No old tree or giant table import.");
C("namespace",source.includes("namespace Direct196Nongrowth.FirstJSixColumnImmediateNCuts\n")&&source.endsWith("end Direct196Nongrowth.FirstJSixColumnImmediateNCuts\n"),"Exact namespace.");
C("no-placeholder",!/\b(sorry|admit|native_decide|unsafe)\b|^axiom\s/m.test(source+audit),"No placeholder or extra axiom.");
const publics=[...source.matchAll(/^theorem (\w+)/gm)].map(m=>m[1]);
C("publics",same(publics,E.public_names),publics);
publics.forEach((name,i)=>C("arity/"+name,U.signature(source,name).names.length===E.public_arities[i],U.signature(source,name).source_type));
C("full8-domain",ws(U.signature(source,E.public_names[3]).source_type)===ws("(t : Nat) (ht : 56 ≤ t) (d : Nat → Nat) (L : Nat) (hd : Canonical (orbit 196 t) d L) (p : Word) (hp : p ∈ sevenMTargets) (hpred : wordPrefix (columnSum d L) 6 ∈ SevenColumn.prefixPredecessors p) : (p, wordPrefix (columnSum d L) 6) ∈ survivingMNPairs"),"Exact requested full8; no added width/guard.");
let ai=0;const auditNamed=audit.replace(/^example/gm,()=> "theorem audit_"+ai++);
C("audit-count",ai===4,ai);
function D(raw,name){return U.decl(raw,name).split(/\n#print axioms/)[0].trim();}
for(let i=0;i<4;i++){
 const a=U.signature(auditNamed,"audit_"+i),s=U.signature(source,publics[i]);
 C("audit-type/"+i,ws(a.source_type)===ws(s.source_type),a.source_type);
 const decl=D(auditNamed,"audit_"+i),body=decl.slice(decl.indexOf(":=")+2).trim();
 C("audit-call/"+i,ws(body)===ws(publics[i]+" "+s.names.join(" ")),body);
 C("source-query/"+i,source.includes("#print axioms "+publics[i]+"\n"),publics[i]);
 C("audit-query/"+i,audit.includes("#print axioms Direct196Nongrowth.FirstJSixColumnImmediateNCuts."+publics[i]+"\n"),publics[i]);
}
const oldName="numeric196_after55_no_excluded_M",newName="numeric196_after56_no_excluded_N";
C("name-repair-source",input.bodies.r0_source.replaceAll(oldName,newName)===source,"Only declaration/reference identifier changed.");
C("name-repair-audit",input.bodies.r0_audit.replaceAll(oldName,newName)===audit,"Only direct application/query identifier changed.");
C("name-repair-type",ws(U.signature(input.bodies.r0_source,oldName).source_type)===ws(U.signature(source,newName).source_type),"The first type already had N data and56.");
C("selected-no-stale-name",!source.includes(oldName)&&!audit.includes(oldName),"Requested public name selected.");
function arrayDef(name){const start=source.indexOf("def "+name+" "),eq=source.indexOf(":=",start),begin=source.indexOf("[",eq);let depth=0,end=-1;for(let i=begin;i<source.length;i++){if(source[i]==="[")depth++;if(source[i]==="]"&&!--depth){end=i+1;break;}}if(end<0)throw Error("array "+name);return JSON.parse(source.slice(begin,end));}
function pairsDef(name,next){return source.slice(source.indexOf("def "+name+" "),source.indexOf("def "+next+" ")).split("\n").flatMap(line=>{const m=line.match(/^\s*\((\[[^\]]*\]),\s*(\[.*\])\),?\s*$/);return m?[[JSON.parse(m[1]),JSON.parse(m[2])]]:[];});}
const targets=arrayDef("sevenMTargets"),excluded=arrayDef("excludedN"),rows=pairsDef("savedRows","survivingMNPairs"),survivors=pairsDef("survivingMNPairs","excludedN");
C("targets7",targets.length===7&&same(targets,input.saved_rows.map(r=>r.word)),targets);
C("root-singleton",same(excluded,[E.root])&&same(E.root,input.saved_closure.root)&&input.saved_closure.savedRank===5,"One exact rank5 root.");
C("rows7",rows.length===7&&same(rows.map(x=>x[0]),targets),"Every M target retains its saved row.");
let pairCount=0;
for(let i=0;i<rows.length;i++){const [p,qs]=rows[i],saved=input.saved_rows[i];pairCount+=qs.length;C("saved-row/"+i,same(p,saved.word)&&same(qs,saved.parents.map(x=>x.word))&&saved.known===true,{p,count:qs.length});
 for(let j=0;j<qs.length;j++){const q=qs[j];C("pair-classification/"+i+"/"+j,same(q,E.root)||survivors.some(x=>same(x,[p,q])),q);}}
C("pairs8",pairCount===8,pairCount);
const expectedSurvivors=rows.flatMap(([p,qs])=>qs.filter(q=>!same(q,E.root)).map(q=>[p,q]));
C("survivors7",survivors.length===7&&same(survivors,expectedSurvivors),survivors);
C("survivor-outers8",survivors.every(x=>x[1][0]===8),"No actual terminal/growth inference is made here.");

function parseTree(raw){
 const start=raw.indexOf("def rankTree"),eq=raw.indexOf(":=",start),stop=raw.indexOf("\n\nprivate theorem row_",eq);
 if(start<0||stop<0)throw Error("tree boundary");
 const text=raw.slice(eq+2,stop).trim(),tokens=text.match(/RankTree\.node|RankTree\.empty|\[[^\]]*\]|\d+|[()]/g)||[];
 if(tokens.join("").replace(/\s/g,"")!==text.replace(/\s/g,""))throw Error("tree lexical coverage");
 let at=0;const need=x=>{if(tokens[at++]!==x)throw Error("tree token "+x);};
 function read(){if(tokens[at]==="RankTree.empty"){at++;return null;}need("(");need("RankTree.node");const pivot=Number(tokens[at++]),word=JSON.parse(tokens[at++]),rank=Number(tokens[at++]),left=read(),right=read();need(")");return{pivot,word,rank,left,right};}
 const tree=read();if(at!==tokens.length)throw Error("trailing tree tokens");return tree;
}
function flatten(tree){const out=[];(function walk(t){if(!t)return;walk(t.left);out.push(t);walk(t.right);})(tree);return out;}
const tree=parseTree(source),nodes=flatten(tree),nodeMap=new Map(nodes.map(n=>[key(n.word),n]));
const savedMap=new Map(input.saved_closure.nodes.map(n=>[key(n.word),n]));
const wordCode=w=>w.reduce((a,d)=>19*a+d,1);
function lookup(t,w){const c=wordCode(w);while(t){if(c<t.pivot)t=t.left;else if(t.pivot<c)t=t.right;else return same(w,t.word)?t.rank:null;}return null;}
C("tree25",nodes.length===25&&nodeMap.size===25&&savedMap.size===25,"Exact supplied closure.");
let edges=0;
for(let i=0;i<nodes.length;i++){
 const n=nodes[i],saved=savedMap.get(key(n.word));
 C("node-shape/"+i,n.word.length===6&&n.word.every(d=>Number.isInteger(d)&&0<=d&&d<=18)&&n.pivot===wordCode(n.word)&&n.rank<=5,{word:n.word,rank:n.rank});
 C("node-saved/"+i,!!saved&&saved.rank===n.rank,"Recorded rank retained without propagation.");
 C("node-lookup/"+i,lookup(tree,n.word)===n.rank,{pivot:n.pivot});
 for(let j=0;j<saved.predecessors.length;j++){const q=saved.predecessors[j],qn=nodeMap.get(key(q));edges++;C("edge/"+i+"/"+j,!!qn&&qn.rank<n.rank&&lookup(tree,q)===qn.rank,{word:n.word,child:q,rank:n.rank,child_rank:qn?.rank});}
 C("row-type/"+i,ws(U.signature(source,"row_"+i).returnType)===ws("checkRow rankTree SevenColumn.fastPrefixPredecessors "+W(n.word)+" "+n.rank+" = true"),"Whole fast inverse, not supplied edges.");
 const decl=D(source,"row_"+i);
 C("row-proof/"+i,ws(decl.slice(decl.indexOf(":=")+2))==="by decide +kernel","Unexecuted private ordinary Lean proof.");
}
C("edges24",edges===24,edges);
C("single-root-rank5",lookup(tree,E.root)===5,E.root);
for(const provider of ["old_rank78","old_K38","donor_M"]){
 const prior=flatten(parseTree(input.bodies[provider])),set=new Set(prior.map(x=>key(x.word)));
 C("no-overlap/"+provider,nodes.every(n=>!set.has(key(n.word))),{prior_nodes:prior.length,overlap:0});
}
const changeTree=t=>t?"("+changeTree(t.left)+" ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors "+W(t.word)+" "+t.rank+" = true ∧ "+changeTree(t.right)+")":"True";
const indices=new Map(nodes.map((n,i)=>[key(n.word),i]));
const proofTree=t=>t?"⟨"+proofTree(t.left)+", row_"+indices.get(key(t.word))+", "+proofTree(t.right)+"⟩":"True.intro";
const fast=D(source,"fast_checked_rows");
C("all25-proof-assembly",ws(fast.slice(fast.indexOf(":=")+2))===ws("by change "+changeTree(tree)+" exact "+proofTree(tree)),"Every tree node has its exact applied proof.");
C("complete-enumeration",ws(D(source,"checked_rows")).includes(ws("exact checkedRows_of_complete_enumeration fast_checked_rows (fun p q h => (SevenColumn.fastPrefixPredecessors_mem_iff).mpr h)")),"Original predecessor membership included in fast enumeration.");
C("rank-initial-check",ws(D(source,"checked_initials")).includes(ws("excludedN.all (checkInitial rankTree 5) = true := by decide +kernel")),"Exact singleton lookup bound5.");
C("complete-inverse-definition",input.bodies.prefix_certificate.includes("(pred p).all (checkBelow tree r)"),"Imported checkRow scans the whole enumeration.");
C("strict-rank-definition",input.bodies.prefix_certificate.includes("| some s => decide (s < r)"),"Imported strict rank definition.");
const coverage=D(input.bodies.donor_M,"predecessor_covered").replaceAll("twoLTargets","sevenMTargets");
C("literal-coverage-helper",D(source,"predecessor_covered")===coverage,"Only target name changes from the source donor.");
const timeDonor=D(input.bodies.donor_M,"numeric196_after55_no_excluded_M")
 .replaceAll("numeric196_after55_no_excluded_M","numeric196_after56_no_excluded_N")
 .replaceAll("excludedM","excludedN").replaceAll("55 ≤ t","56 ≤ t").replaceAll("hr4","hr5");
C("time-proof-pattern",D(source,"numeric196_after56_no_excluded_N")===timeDonor,"Only target/bound identifiers change; existing rank adapter is applied directly.");
C("coverage-definition",ws(D(source,"checked_coverage"))===ws("private theorem checked_coverage : savedRows.all (fun row => (SevenColumn.fastPrefixPredecessors row.1).all (fun q => decide (q ∈ row.2))) = true := by decide +kernel"),"Seven saved M rows are checked against complete fast enumeration.");
C("partition-definition",ws(D(source,"checked_survivors"))===ws("private theorem checked_survivors : savedRows.all (fun row => row.2.all (fun q => decide (q ∈ excludedN ∨ (row.1, q) ∈ survivingMNPairs))) = true := by decide +kernel"),"All eight entries are partitioned without selecting a free row.");

function explicitNames(sig){return sig.groups.filter(g=>g[0]==="(").flatMap(g=>g.slice(1,g.indexOf(":")).trim().split(/\s+/));}
const specs=[
{id:"complete-enumeration2",provider:"prefix_certificate",callee:"checkedRows_of_complete_enumeration",container:"checked_rows",args:["fast_checked_rows","(fun p q h => (SevenColumn.fastPrefixPredecessors_mem_iff).mpr h)"]},
{id:"initial-sound1",provider:"prefix_certificate",callee:"checkInitial_sound",container:"numeric196_after56_no_excluded_N",args:["hc"]},
{id:"actual-rank12",provider:"rank_adapter",callee:"numeric196_time_le_rank",source_name:"Actual196VariableWidthRank.numeric196_time_le_rank",container:"numeric196_after56_no_excluded_N",args:["rankTree","6","(by omega)","(by omega)","checked_rows","t","(by omega)","d","L","hd","r","hr"]},
{id:"coverage4",provider:"source",callee:"predecessor_covered",container:"surviving_predecessor",args:["p","q","hp","hq"]},
{id:"survivor5",provider:"source",callee:"surviving_predecessor",container:"numeric196_M_predecessor_supported",args:["p","(wordPrefix (columnSum d L) 6)","hp","hpred","(numeric196_after56_no_excluded_N t ht d L hd)"]},
{id:"canonical-cut5",provider:"source",callee:"numeric196_after56_no_excluded_N",container:"numeric196_M_predecessor_supported",args:["t","ht","d","L","hd"]}
];
for(const c of specs){const sig=U.signature(input.bodies[c.provider],c.callee),names=explicitNames(sig);
 C("call-arity/"+c.id,names.length===c.args.length,{formal:names.length,actual:c.args.length});
 C("call-arguments/"+c.id,ws(D(source,c.container)).includes(ws((c.source_name||c.callee)+" "+c.args.join(" "))),c.args);
 calls.push({...c,formal_type:sig.source_type,substitutions:Object.fromEntries(names.map((n,i)=>[n,c.args[i]]))});}
C("operands29",calls.length===6&&calls.reduce((s,c)=>s+c.args.length,0)===29,29);
C("audit-operands13",E.public_arities.reduce((a,b)=>a+b,0)===13,13);
C("actual-time56-bound5",source.includes("(ht : 56 ≤ t)")&&source.includes("checkInitial rankTree 5")&&source.includes("t (by omega) d L hd r hr"),"56≤t implies6≤t−50, contradicting t−50≤r≤5.");
C("same-canonical-application",ws(D(source,"numeric196_M_predecessor_supported")).endsWith(ws("exact surviving_predecessor p (wordPrefix (columnSum d L) 6) hp hpred (numeric196_after56_no_excluded_N t ht d L hd)")),"Same d,L,t and exact predecessor relation.");
C("no-extra-pair-inlet",ws(D(source,"surviving_predecessor")).includes("exact hEither.resolve_left hcut"),"Only excludedN avoidance removes N14.");
C("accounting-no-new-inverse",input.accounting.inverse_calls===0&&input.accounting.rank_propagations===0&&input.accounting.native_attempts===0,"No inverse/rank/native execution.");
const texts=[
"The four public endpoints have full arities0/0/5/8 and matching complete imported audits.",
"The full8 statement retains the exact requested canonical196/time56 and predecessor-membership domain, without a new width or guard premise.",
"The seven M targets retain all eight saved N predecessor entries before the finite cut.",
"The only excluded root is [8,7,17,12,8,14], with recorded rank5; seven correlated M/N pairs remain.",
"The certificate contains exactly25 saved nodes and24 saved edges. Each row and rank is copied from the supplied closure.",
"Every stored child is present with strictly smaller recorded rank. This comparison derives no new rank and executes no inverse.",
"The selected closure has no word overlap with the held78,38 or62-node trees; none is imported as a runtime dependency.",
"All25 private row proofs use ordinary decide +kernel against the complete fast inverse. Their actual execution belongs to Root's native controller.",
"The accepted complete-enumeration transport and fast-membership equivalence provide the original predecessor relation.",
"The full12 variable-width actual196 rank theorem receives k6 and the SAME canonical witness. Time56 exceeds the rank5 horizon.",
"The source-pattern coverage helper is literal modulo its target name. Its target definition reduces to the seven stored row heads.",
"The finite eight-entry partition preserves the exact M/N correlation and asserts no realizability of the seven remaining alternatives.",
"Six typed theorem applications supply29 explicit operands, and four full audit applications supply13 operands.",
"The first generated full5 name retained its M/55 donor identifier. R1 corrects only that identifier and all direct references; public types and proof arithmetic are unchanged.",
"The first pair, both builders, exact rename plan/inverse and selected pair are preserved. This is the first author comparison after the selected source freeze.",
"No actualN witness, original8 modification, native run or old proof replay is performed here; Root owns the separate actualN supplier."
];
texts.forEach((finding,i)=>findings.push({id:"F"+(i+1),finding}));
return {schema:"support388-N-certificate-author-report-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",checks:checks.length,findings:findings.length,check_results:checks,finding_results:findings,calls,summary:{public_arities:E.public_arities,targets:7,saved_pairs:8,excluded_roots:1,nodes:25,edges:24,new_fast_rows:25,old_reused_rows:0,surviving_pairs:7,max_saved_rank:5,time_bound:56,source_calls:6,source_operands:29,audit_operands:13,pre_author_identifier_corrections:1,selected_source_changes:0,selected_audit_changes:0,native:0,inverse:0,rank_propagations:0},source:input.pins.source,audit:input.pins.audit,qualification:input.qualifications,claim:input.claim};