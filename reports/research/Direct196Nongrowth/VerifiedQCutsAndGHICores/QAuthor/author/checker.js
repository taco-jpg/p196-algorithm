
const {H,U}=new Function(input.utility+"return {H,U};")();
const checks=[],findings=[],calls=[];
function C(id,ok,detail){checks.push({id,pass:!!ok,detail});if(!ok){const e=Error(id);e.partial={checks,findings,calls};throw e;}}
const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),key=w=>JSON.stringify(w),W=w=>"["+w.join(",")+"]",ws=s=>s.replace(/\s+/g," ").trim();
const S=input.bodies.source,A=input.bodies.audit,E=input.expected;
function D(raw,name){return U.decl(raw,name).split(/\n#print axioms/)[0].trim();}
for(const [name,raw]of Object.entries(input.bodies))C("pin/"+name,same(H.textPin(raw),input.pins[name]),input.pins[name]);
C("imports",same([...S.matchAll(/^import (.+)$/gm)].map(m=>m[1]),E.imports),"No unused old tree dependency.");
C("namespace",S.includes("namespace Direct196Nongrowth.FirstJSixColumnImmediateQCuts\n")&&S.endsWith("end Direct196Nongrowth.FirstJSixColumnImmediateQCuts\n"),"Exact namespace.");
C("no-placeholder",!/\b(sorry|admit|native_decide|unsafe)\b|^axiom\s/m.test(S+A),"No placeholder or added axiom.");
const publics=[...S.matchAll(/^theorem (\w+)/gm)].map(m=>m[1]);
C("publics",same(publics,E.public_names),publics);
publics.forEach((name,i)=>C("arity/"+name,U.signature(S,name).names.length===E.public_arities[i],U.signature(S,name).source_type));
C("full5-domain",ws(U.signature(S,publics[2]).source_type)===ws("(t : Nat) (ht : 53 ≤ t) (d : Nat → Nat) (L : Nat) (hd : Canonical (orbit 196 t) d L) : wordPrefix (columnSum d L) 6 ∉ excludedQ"),"No added width or guard.");
C("full8-domain",ws(U.signature(S,publics[3]).source_type)===ws("(t : Nat) (ht : 53 ≤ t) (d : Nat → Nat) (L : Nat) (hd : Canonical (orbit 196 t) d L) (p : Word) (hp : p ∈ fortyThreePTargets) (hpred : wordPrefix (columnSum d L) 6 ∈ SevenColumn.prefixPredecessors p) : (p, wordPrefix (columnSum d L) 6) ∈ survivingPQPairs"),"Same canonical witness and predecessor relation.");
let ai=0;const auditNamed=A.replace(/^example/gm,()=> "theorem audit_"+ai++);
C("audit-count",ai===4,ai);
for(let i=0;i<4;i++){
 const a=U.signature(auditNamed,"audit_"+i),s=U.signature(S,publics[i]),decl=D(auditNamed,"audit_"+i),body=decl.slice(decl.indexOf(":=")+2).trim();
 C("audit-type/"+i,ws(a.source_type)===ws(s.source_type),a.source_type);
 C("audit-call/"+i,ws(body)===ws(publics[i]+" "+s.names.join(" ")),body);
 C("source-query/"+i,S.includes("#print axioms "+publics[i]+"\n"),publics[i]);
 C("audit-query/"+i,A.includes("#print axioms Direct196Nongrowth.FirstJSixColumnImmediateQCuts."+publics[i]+"\n"),publics[i]);
}
function arrayDef(name){const decl=D(S,name),eq=decl.indexOf(":=");return JSON.parse(decl.slice(eq+2).trim());}
function pairsDef(name,next){return S.slice(S.indexOf("def "+name+" "),S.indexOf("def "+next+" ")).split("\n").flatMap(line=>{const m=line.match(/^\s*\((\[[^\]]*\]),\s*(\[.*\])\),?\s*$/);return m?[[JSON.parse(m[1]),JSON.parse(m[2])]]:[];});}
const targets=arrayDef("fortyThreePTargets"),excluded=arrayDef("excludedQ"),rows=pairsDef("savedRows","survivingPQPairs"),survivors=pairsDef("survivingPQPairs","excludedQ");
C("targets43",targets.length===E.targets&&same(targets,input.selection.fortyThreePTargets),targets);
C("fifteen-roots",excluded.length===E.roots&&same(excluded,input.selection.excludedQ),excluded);
C("rows43",rows.length===E.targets&&same(rows.map(r=>r[0]),targets),"Every P target has one exact saved row.");
const savedRows=new Map(input.saved_data.rows.map(r=>[key(r.target),r])),rankRecords=new Map(input.saved_data.ranked.map(r=>[key(r.word),r]));
let pairCount=0,cutOccurrences=0;
for(let i=0;i<rows.length;i++){
 const [p,qs]=rows[i],saved=savedRows.get(key(p));pairCount+=qs.length;
 C("saved-row/"+i,!!saved&&same(qs,saved.predecessors),{target:p,parent_count:qs.length});
 for(let j=0;j<qs.length;j++){
  const q=qs[j],cut=excluded.some(w=>same(w,q)),kept=survivors.some(x=>same(x,[p,q]));if(cut)cutOccurrences++;
  C("partition/"+i+"/"+j,cut!==kept,{parent:q,excluded:cut,survives:kept});
 }
}
C("original100-pairs",pairCount===E.saved_pairs,pairCount);
C("fifteen-cut-occurrences",cutOccurrences===15,cutOccurrences);
const expectedSurvivors=rows.flatMap(([p,qs])=>qs.filter(q=>!excluded.some(w=>same(w,q))).map(q=>[p,q]));
C("correlated85",survivors.length===E.surviving_pairs&&same(survivors,expectedSurvivors),survivors.length);
C("unique82",new Set(survivors.map(p=>key(p[1]))).size===E.surviving_unique,E.surviving_unique);

for(let i=0;i<survivors.length;i++){
 const [p,q]=survivors[i];
 C("retained-outer-correlation/"+i,(p[0]===13&&q[0]===6)||(p[0]===8&&(q[0]===4||q[0]===17)),{P:p[0],Q:q[0]});
 const saved=savedRows.get(key(p));
 C("saved-phase-label/"+i,q[0]===17?saved.overflow.some(w=>same(w,q)):saved.nonOverflow.some(w=>same(w,q)),{Q:q[0],qualification:"Saved inverse label only; no new actual carry theorem."});
}
C("both-P-phases",targets.some(w=>w[0]===13)&&targets.some(w=>w[0]===8),"Neither retained P phase is removed.");
C("no-whole-P-cut",targets.every(t=>survivors.some(p=>same(t,p[0]))),"Every P target retains a necessary parent.");
const growingTargets=[...new Set(survivors.filter(p=>p[1][0]===17).map(p=>key(p[0])))].sort();
C("only-two-P-prefixes-have-growing-Q",same(growingTargets,input.expected.growing_Q_P_prefixes.map(key).sort()),growingTargets);
C("retained-NOP-terminal-compatibility",survivors.every(([p,q])=>p[0]===13?q[0]===6:q[0]===4||q[0]===17),"Only terminal/outer compatibility is checked; this is not a realization or global non-contradiction assertion.");



function parseTree(raw){
 const decl=D(raw,"rankTree"),text=decl.slice(decl.indexOf(":=")+2).trim(),tokens=text.match(/RankTree\.node|RankTree\.empty|\[[^\]]*\]|\d+|[()]/g)||[];
 if(tokens.join("").replace(/\s/g,"")!==text.replace(/\s/g,""))throw Error("tree lexical coverage");
 let at=0;const need=x=>{if(tokens[at++]!==x)throw Error("tree token "+x);};
 function read(){if(tokens[at]==="RankTree.empty"){at++;return null;}need("(");need("RankTree.node");const pivot=Number(tokens[at++]),word=JSON.parse(tokens[at++]),rank=Number(tokens[at++]),left=read(),right=read();need(")");return{pivot,word,rank,left,right};}
 const tree=read();if(at!==tokens.length)throw Error("trailing tree tokens");return tree;
}
function flatten(tree){const out=[];(function walk(t){if(!t)return;walk(t.left);out.push(t);walk(t.right);})(tree);return out;}
const tree=parseTree(S),nodes=flatten(tree),nodeMap=new Map(nodes.map(n=>[key(n.word),n])),wordCode=w=>w.reduce((a,d)=>19*a+d,1);
function lookup(t,w){const c=wordCode(w);while(t){if(c<t.pivot)t=t.left;else if(t.pivot<c)t=t.right;else return same(w,t.word)?t.rank:null;}return null;}
C("exact29-tree",nodes.length===E.nodes&&nodeMap.size===E.nodes&&input.selection.nodes.length===E.nodes,"No auxiliary rows.");
C("tree-order",nodes.every((n,i)=>!i||nodes[i-1].pivot<n.pivot),"Strict pivot order.");
let edges=0;
for(let i=0;i<nodes.length;i++){
 const n=nodes[i],saved=rankRecords.get(key(n.word)),sel=input.selection.nodes.find(s=>same(s.word,n.word));
 C("node-shape/"+i,n.word.length===6&&n.word.every(d=>Number.isInteger(d)&&0<=d&&d<=18)&&n.pivot===wordCode(n.word)&&Number.isInteger(n.rank)&&0<=n.rank&&n.rank<=2,{word:n.word,rank:n.rank});
 C("node-exact-saved/"+i,!!saved&&!!sel&&saved.rank===n.rank&&sel.rank===n.rank&&same(saved.predecessors,sel.predecessors),"Existing rank and edge list only.");
 C("node-lookup/"+i,lookup(tree,n.word)===n.rank,{pivot:n.pivot});
 const row=savedRows.get(key(n.word));
 C("node-saved-inverse-row/"+i,!!row&&same(row.predecessors,saved.predecessors),"Copied row matches exact saved778 data; no inverse executed.");
 for(let j=0;j<saved.predecessors.length;j++){
  const q=saved.predecessors[j],child=nodeMap.get(key(q));edges++;
  C("edge/"+i+"/"+j,!!child&&child.rank<n.rank&&lookup(tree,q)===child.rank,{parent:n.word,child:q,rank:n.rank,child_rank:child?.rank});
 }
 C("row-type/"+i,ws(U.signature(S,"row_"+i).returnType)===ws("checkRow rankTree SevenColumn.fastPrefixPredecessors "+W(n.word)+" "+n.rank+" = true"),"Whole fast predecessor relation.");
 const decl=D(S,"row_"+i);
 C("row-proof/"+i,ws(decl.slice(decl.indexOf(":=")+2))==="by decide +kernel","New Lean private proof, not executed by this comparison.");
}
C("edges17",edges===E.edges,edges);
for(let i=0;i<excluded.length;i++){const w=excluded[i],r=lookup(tree,w),saved=rankRecords.get(key(w));C("root-rank/"+i,r!==null&&r<=2&&saved.rank===r,{word:w,rank:r});}
C("root-bound-is2",Math.max(...excluded.map(w=>lookup(tree,w)))===2,"Exact maximal excluded-root rank.");

for(const provider of input.old_provider_trees){
 const raw=input.bodies[provider.body],decl=D(raw,provider.tree),matches=[...decl.matchAll(/RankTree\.node\s+(?:\d+|\(wordCode\s*\[[^\]]*\]\))\s*(\[[^\]]*\])\s+(\d+)/g)];
 C("old-tree-literal-coverage/"+provider.body,matches.length===(decl.match(/RankTree\.node/g)||[]).length&&matches.length===provider.count,{old_nodes:matches.length});
 const prior=matches.map(m=>({word:JSON.parse(m[1]),rank:Number(m[2])})),set=new Set(prior.map(x=>key(x.word)));
 C("no-overlap/"+provider.body,nodes.every(n=>!set.has(key(n.word))),{prior_nodes:prior.length,overlap:0,proof_status:provider.status});
}

C("no-auxiliary",input.selection.counts.auxiliary_old_nodes===0&&input.selection.chosen_old_trees.length===0,"The29-node closure is already the minimal compatible proof tree.");
const changeTree=t=>t?"("+changeTree(t.left)+" ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors "+W(t.word)+" "+t.rank+" = true ∧ "+changeTree(t.right)+")":"True";
const indices=new Map(nodes.map((n,i)=>[key(n.word),i])),proofTree=t=>t?"⟨"+proofTree(t.left)+", row_"+indices.get(key(t.word))+", "+proofTree(t.right)+"⟩":"True.intro";
const fast=D(S,"fast_checked_rows");
C("all29-proof-assembly",ws(fast.slice(fast.indexOf(":=")+2))===ws("by change "+changeTree(tree)+" exact "+proofTree(tree)),"Every tree node has its exact private proof.");
C("complete-enumeration-literal",D(S,"checked_rows")===D(input.bodies.donor_P,"checked_rows"),"Exact named-argument transport, no new ordinary inverse elaboration.");
C("rank-initial-check",ws(D(S,"checked_initials"))===ws("theorem checked_initials : excludedQ.all (checkInitial rankTree 2) = true := by decide +kernel"),"Root-specific bound2.");
C("whole-predecessor-definition",input.bodies.prefix_certificate.includes("(pred p).all (checkBelow tree r)"),"Imported checkRow covers all predecessors.");
C("strict-rank-definition",input.bodies.prefix_certificate.includes("| some s => decide (s < r)"),"Imported child rank is strictly smaller.");

const coverage=D(input.bodies.donor_P,"predecessor_covered").replaceAll("twentyThreeOTargets","fortyThreePTargets");
C("literal-coverage-helper",D(S,"predecessor_covered")===coverage,"Only the target-definition name changes.");
const timeDonor=D(input.bodies.donor_P,"numeric196_after54_no_excluded_P").replaceAll("numeric196_after54_no_excluded_P","numeric196_after53_no_excluded_Q").replaceAll("excludedP","excludedQ").replaceAll("54 ≤ t","53 ≤ t").replaceAll("hr3","hr2");
C("time-proof-pattern",D(S,"numeric196_after53_no_excluded_Q")===timeDonor,"Existing full12 rank adapter reused with bound2/time53.");

C("coverage-definition",ws(D(S,"checked_coverage"))===ws("private theorem checked_coverage : savedRows.all (fun row => (SevenColumn.fastPrefixPredecessors row.1).all (fun q => decide (q ∈ row.2))) = true := by decide +kernel"),"Exact43 saved P rows covered by fast enumeration.");
C("survivor-partition-definition",ws(D(S,"checked_survivors"))===ws("private theorem checked_survivors : savedRows.all (fun row => row.2.all (fun q => decide (q ∈ excludedQ ∨ (row.1, q) ∈ survivingPQPairs))) = true := by decide +kernel"),"Every saved P/Q entry is excluded or retained.");


function explicitNames(sig){return sig.groups.filter(g=>g[0]==="(").flatMap(g=>g.slice(1,g.indexOf(":")).trim().split(/\s+/));}
const specs=[
{id:"complete-enumeration2",provider:"prefix_certificate",callee:"checkedRows_of_complete_enumeration",container:"checked_rows",named:["(tree := rankTree)","(pred := SevenColumn.prefixPredecessors)","(fast := SevenColumn.fastPrefixPredecessors)"],args:["fast_checked_rows","(fun p q h => (SevenColumn.fastPrefixPredecessors_mem_iff).mpr h)"]},
{id:"initial-sound1",provider:"prefix_certificate",callee:"checkInitial_sound",container:"numeric196_after53_no_excluded_Q",args:["hc"]},
{id:"actual-rank12",provider:"rank_adapter",callee:"numeric196_time_le_rank",source_name:"Actual196VariableWidthRank.numeric196_time_le_rank",container:"numeric196_after53_no_excluded_Q",args:["rankTree","6","(by omega)","(by omega)","checked_rows","t","(by omega)","d","L","hd","r","hr"]},
{id:"coverage4",provider:"source",callee:"predecessor_covered",container:"surviving_predecessor",args:["p","q","hp","hq"]},
{id:"survivor5",provider:"source",callee:"surviving_predecessor",container:"numeric196_P_predecessor_supported",args:["p","(wordPrefix (columnSum d L) 6)","hp","hpred","(numeric196_after53_no_excluded_Q t ht d L hd)"]},
{id:"canonical-cut5",provider:"source",callee:"numeric196_after53_no_excluded_Q",container:"numeric196_P_predecessor_supported",args:["t","ht","d","L","hd"]}
];
for(const c of specs){
 const sig=U.signature(input.bodies[c.provider],c.callee),names=explicitNames(sig);
 C("call-arity/"+c.id,names.length===c.args.length,{formal:names.length,actual:c.args.length});
 C("call-arguments/"+c.id,ws(D(S,c.container)).includes(ws((c.source_name||c.callee)+" "+[...(c.named||[]),...c.args].join(" "))),c.args);
 calls.push({...c,formal_type:sig.source_type,substitutions:Object.fromEntries(names.map((n,i)=>[n,c.args[i]]))});
}
C("source29-operands",calls.length===E.source_calls&&calls.reduce((s,c)=>s+c.args.length,0)===E.source_operands,29);
C("named3-transport",calls.reduce((s,c)=>s+(c.named||[]).length,0)===E.named_transport_arguments,3);
C("audit13-operands",E.public_arities.reduce((a,b)=>a+b,0)===13,13);
C("actual-time53-bound2",E.time_bound-50===E.rank_bound+1&&S.includes("(ht : 53 ≤ t)")&&S.includes("checkInitial rankTree 2"),"53<=t gives3<=t-50, contradicting t-50<=r<=2.");
C("same-canonical-and-pair",ws(D(S,"numeric196_P_predecessor_supported")).endsWith(ws("exact surviving_predecessor p (wordPrefix (columnSum d L) 6) hp hpred (numeric196_after53_no_excluded_Q t ht d L hd)")),"No alternate witness or target.");
C("only-cut-inlet",ws(D(S,"surviving_predecessor")).includes("exact hEither.resolve_left hcut"),"Only excludedQ membership is removed.");
C("time-not-strengthened",!/(?:54|55|56) ≤ t/.test(U.signature(S,publics[2]).header+U.signature(S,publics[3]).header),"Public time53.");
C("one-build",input.accounting.constructions===1,"First selected source.");
C("before-comparison0",input.accounting.author_comparisons_before_save===0,"Saved checker/input before first comparison.");
C("no-source-edit",input.accounting.source_changes===0&&input.accounting.audit_changes===0,"Exact first pair.");
C("no-old-execution",input.accounting.inverse_calls===0&&input.accounting.rank_propagations===0&&input.accounting.source_native===0&&input.accounting.old_proof_replays===0,"No native, inverse, rank propagation or old replay.");
C("Root-claim",input.claim.owner==="Root370"&&input.claim.task==="p196-root370-first-J-Q-finite-rank-certificate","Existing claim.");

const texts=[
"The four public endpoints have full arities0/0/5/8 and complete matching imported audits.",
"The full5 and full8 use exact canonical196 time53, with no added width, guard or occurrence premise.",
"All43 retained P targets retain their exact100 saved predecessor entries before the finite cut.",
"Fifteen inherited Q roots have ranks at most2, removing15 pair occurrences;85 correlated pairs and82 distinct Q words remain.",
"The proof tree is exactly29 saved nodes and17 saved edges, with no auxiliary nodes or newly inferred rank.",
"Every stored child has strictly smaller inherited rank, and the balanced literal tree resolves every lookup.",
"No node matches the seven held Low78/K38/Empty5/M62/N25/O91/P27 trees. This is a bounded source-data comparison, not a global absence claim.",
"All29 row proofs and three finite list checks use ordinary decide +kernel. This source comparison does not execute those Lean proofs.",
"The named-argument complete-enumeration bridge and fast membership equivalence are reused literally.",
"The full12 actual196 variable-width rank theorem receives the SAME canonical witness at k6; time53 exceeds each excluded root rank2.",
"The coverage helper is literal modulo its target name and retains the full prefixPredecessors relation.",
"The saved Pouter13 entries retain Qouter6; Pouter8 retains Qouter4 or17. These are correlated prefix alternatives, not an actual carry theorem.",
"Growing-Q saved alternatives occur only for P=[8,14,13,6,16,7] or P=[8,14,13,9,4,2]; both nongrowing and growing alternatives remain.",
"Every P target retains a necessary parent. No whole retained N/O/P case or global196 result is excluded by this certificate.",
"Six source calls supply29 explicit operands plus3 named transport arguments; four complete imported audits supply13 operands.",
"One source construction and one author comparison preserve the first pair. Root and387 own actual-Q/native work; no inverse, rank propagation, old proof or native replay is performed here."
];
texts.forEach((finding,i)=>findings.push({id:"F"+(i+1),finding}));
return {
schema:"support388-Q-certificate-author-report-v1",
status:"PASS_SOURCE_ONLY_UNCOMPILED",
checks:checks.length,findings:findings.length,
check_results:checks,finding_results:findings,calls,
source:input.pins.source,audit:input.pins.audit,
summary:{public_arities:E.public_arities,targets:43,saved_pairs:100,excluded_roots:15,
cut_occurrences:15,nodes:29,edges:17,new_fast_rows:29,reused_rows:0,
surviving_pairs:85,surviving_unique_Q:82,root_rank_bound:2,time_bound:53,
source_calls:6,source_operands:29,named_transport_arguments:3,audit_operands:13,
source_changes:0,audit_changes:0,native:0,inverse:0,rank_propagations:0,old_proof_replays:0},
qualification:input.qualifications,claim:input.claim
};
