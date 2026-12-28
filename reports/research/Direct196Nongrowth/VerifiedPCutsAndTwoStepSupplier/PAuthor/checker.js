
const {H,U}=new Function(input.utility+"return {H,U};")();
const checks=[],findings=[],calls=[];
function C(id,ok,detail){checks.push({id,pass:!!ok,detail});if(!ok){const e=Error(id);e.partial={checks,findings,calls};throw e;}}
const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),key=w=>JSON.stringify(w),W=w=>"["+w.join(",")+"]",ws=s=>s.replace(/\s+/g," ").trim();
const S=input.bodies.source,A=input.bodies.audit,E=input.expected;
function D(raw,name){return U.decl(raw,name).split(/\n#print axioms/)[0].trim();}
for(const [name,raw]of Object.entries(input.bodies))C("pin/"+name,same(H.textPin(raw),input.pins[name]),input.pins[name]);
C("imports",same([...S.matchAll(/^import (.+)$/gm)].map(m=>m[1]),E.imports),"No unused old tree dependency.");
C("namespace",S.includes("namespace Direct196Nongrowth.FirstJSixColumnImmediatePCuts\n")&&S.endsWith("end Direct196Nongrowth.FirstJSixColumnImmediatePCuts\n"),"Exact namespace.");
C("no-placeholder",!/\b(sorry|admit|native_decide|unsafe)\b|^axiom\s/m.test(S+A),"No placeholder or added axiom.");
const publics=[...S.matchAll(/^theorem (\w+)/gm)].map(m=>m[1]);
C("publics",same(publics,E.public_names),publics);
publics.forEach((name,i)=>C("arity/"+name,U.signature(S,name).names.length===E.public_arities[i],U.signature(S,name).source_type));
C("full5-domain",ws(U.signature(S,publics[2]).source_type)===ws("(t : Nat) (ht : 54 ≤ t) (d : Nat → Nat) (L : Nat) (hd : Canonical (orbit 196 t) d L) : wordPrefix (columnSum d L) 6 ∉ excludedP"),"No added width or guard.");
C("full8-domain",ws(U.signature(S,publics[3]).source_type)===ws("(t : Nat) (ht : 54 ≤ t) (d : Nat → Nat) (L : Nat) (hd : Canonical (orbit 196 t) d L) (p : Word) (hp : p ∈ twentyThreeOTargets) (hpred : wordPrefix (columnSum d L) 6 ∈ SevenColumn.prefixPredecessors p) : (p, wordPrefix (columnSum d L) 6) ∈ survivingOPPairs"),"Same canonical witness and predecessor relation.");
let ai=0;const auditNamed=A.replace(/^example/gm,()=> "theorem audit_"+ai++);
C("audit-count",ai===4,ai);
for(let i=0;i<4;i++){
 const a=U.signature(auditNamed,"audit_"+i),s=U.signature(S,publics[i]),decl=D(auditNamed,"audit_"+i),body=decl.slice(decl.indexOf(":=")+2).trim();
 C("audit-type/"+i,ws(a.source_type)===ws(s.source_type),a.source_type);
 C("audit-call/"+i,ws(body)===ws(publics[i]+" "+s.names.join(" ")),body);
 C("source-query/"+i,S.includes("#print axioms "+publics[i]+"\n"),publics[i]);
 C("audit-query/"+i,A.includes("#print axioms Direct196Nongrowth.FirstJSixColumnImmediatePCuts."+publics[i]+"\n"),publics[i]);
}
function arrayDef(name){const decl=D(S,name),eq=decl.indexOf(":=");return JSON.parse(decl.slice(eq+2).trim());}
function pairsDef(name,next){return S.slice(S.indexOf("def "+name+" "),S.indexOf("def "+next+" ")).split("\n").flatMap(line=>{const m=line.match(/^\s*\((\[[^\]]*\]),\s*(\[.*\])\),?\s*$/);return m?[[JSON.parse(m[1]),JSON.parse(m[2])]]:[];});}
const targets=arrayDef("twentyThreeOTargets"),excluded=arrayDef("excludedP"),rows=pairsDef("savedRows","survivingOPPairs"),survivors=pairsDef("survivingOPPairs","excludedP");
C("targets23",targets.length===E.targets&&same(targets,input.selection.twentyThreeOTargets),targets);
C("twelve-roots",excluded.length===E.roots&&same(excluded,input.selection.excludedP),excluded);
C("rows23",rows.length===E.targets&&same(rows.map(r=>r[0]),targets),"Every O target has one exact saved row.");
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
C("original61-pairs",pairCount===E.saved_pairs,pairCount);
C("fourteen-cut-occurrences",cutOccurrences===14,cutOccurrences);
const expectedSurvivors=rows.flatMap(([p,qs])=>qs.filter(q=>!excluded.some(w=>same(w,q))).map(q=>[p,q]));
C("correlated47",survivors.length===E.surviving_pairs&&same(survivors,expectedSurvivors),survivors.length);
C("unique43",new Set(survivors.map(p=>key(p[1]))).size===E.surviving_unique,E.surviving_unique);
for(let i=0;i<survivors.length;i++){const [o,p]=survivors[i];C("retained-outer-correlation/"+i,(o[0]===4&&p[0]===13)||(o[0]===17&&p[0]===8),{O:o[0],P:p[0]});}
C("both-O-phases",targets.some(w=>w[0]===4)&&targets.some(w=>w[0]===17),"Neither O phase is removed.");
C("no-whole-O-cut",targets.every(t=>survivors.some(p=>same(t,p[0]))),"Every O target retains a necessary parent.");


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
C("exact27-tree",nodes.length===E.nodes&&nodeMap.size===E.nodes&&input.selection.nodes.length===E.nodes,"No auxiliary rows.");
C("tree-order",nodes.every((n,i)=>!i||nodes[i-1].pivot<n.pivot),"Strict pivot order.");
let edges=0;
for(let i=0;i<nodes.length;i++){
 const n=nodes[i],saved=rankRecords.get(key(n.word)),sel=input.selection.nodes.find(s=>same(s.word,n.word));
 C("node-shape/"+i,n.word.length===6&&n.word.every(d=>Number.isInteger(d)&&0<=d&&d<=18)&&n.pivot===wordCode(n.word)&&Number.isInteger(n.rank)&&0<=n.rank&&n.rank<=3,{word:n.word,rank:n.rank});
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
C("edges18",edges===E.edges,edges);
for(let i=0;i<excluded.length;i++){const w=excluded[i],r=lookup(tree,w),saved=rankRecords.get(key(w));C("root-rank/"+i,r!==null&&r<=3&&saved.rank===r,{word:w,rank:r});}
C("root-bound-is3",Math.max(...excluded.map(w=>lookup(tree,w)))===3,"Exact maximal excluded-root rank.");
for(const provider of ["old_rank78","old_K38","old_M62","old_N25","donor_O"]){
 const prior=flatten(parseTree(input.bodies[provider])),set=new Set(prior.map(x=>key(x.word)));
 C("no-overlap/"+provider,nodes.every(n=>!set.has(key(n.word))),{prior_nodes:prior.length,overlap:0});
}
C("no-auxiliary",input.selection.counts.auxiliary_old_nodes===0&&input.selection.chosen_old_trees.length===0,"The27-node closure is already the minimal compatible proof tree.");
const changeTree=t=>t?"("+changeTree(t.left)+" ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors "+W(t.word)+" "+t.rank+" = true ∧ "+changeTree(t.right)+")":"True";
const indices=new Map(nodes.map((n,i)=>[key(n.word),i])),proofTree=t=>t?"⟨"+proofTree(t.left)+", row_"+indices.get(key(t.word))+", "+proofTree(t.right)+"⟩":"True.intro";
const fast=D(S,"fast_checked_rows");
C("all27-proof-assembly",ws(fast.slice(fast.indexOf(":=")+2))===ws("by change "+changeTree(tree)+" exact "+proofTree(tree)),"Every tree node has its exact private proof.");
C("complete-enumeration-literal",D(S,"checked_rows")===D(input.bodies.donor_O,"checked_rows"),"Exact named-argument transport, no new ordinary inverse elaboration.");
C("rank-initial-check",ws(D(S,"checked_initials"))===ws("theorem checked_initials : excludedP.all (checkInitial rankTree 3) = true := by decide +kernel"),"Root-specific bound3.");
C("whole-predecessor-definition",input.bodies.prefix_certificate.includes("(pred p).all (checkBelow tree r)"),"Imported checkRow covers all predecessors.");
C("strict-rank-definition",input.bodies.prefix_certificate.includes("| some s => decide (s < r)"),"Imported child rank is strictly smaller.");
const coverage=D(input.bodies.donor_O,"predecessor_covered").replaceAll("sevenNTargets","twentyThreeOTargets");
C("literal-coverage-helper",D(S,"predecessor_covered")===coverage,"Only target-definition name changes.");
const timeDonor=D(input.bodies.donor_O,"numeric196_after55_no_excluded_O").replaceAll("numeric196_after55_no_excluded_O","numeric196_after54_no_excluded_P").replaceAll("excludedO","excludedP").replaceAll("55 ≤ t","54 ≤ t").replaceAll("hr4","hr3");
C("time-proof-pattern",D(S,"numeric196_after54_no_excluded_P")===timeDonor,"Existing full12 rank adapter reused with bound3/time54.");
C("coverage-definition",ws(D(S,"checked_coverage"))===ws("private theorem checked_coverage : savedRows.all (fun row => (SevenColumn.fastPrefixPredecessors row.1).all (fun q => decide (q ∈ row.2))) = true := by decide +kernel"),"Exact23 saved O rows covered by fast enumeration.");
C("survivor-partition-definition",ws(D(S,"checked_survivors"))===ws("private theorem checked_survivors : savedRows.all (fun row => row.2.all (fun q => decide (q ∈ excludedP ∨ (row.1, q) ∈ survivingOPPairs))) = true := by decide +kernel"),"Every saved O/P entry is excluded or retained.");


function explicitNames(sig){return sig.groups.filter(g=>g[0]==="(").flatMap(g=>g.slice(1,g.indexOf(":")).trim().split(/\s+/));}
const specs=[
{id:"complete-enumeration2",provider:"prefix_certificate",callee:"checkedRows_of_complete_enumeration",container:"checked_rows",named:["(tree := rankTree)","(pred := SevenColumn.prefixPredecessors)","(fast := SevenColumn.fastPrefixPredecessors)"],args:["fast_checked_rows","(fun p q h => (SevenColumn.fastPrefixPredecessors_mem_iff).mpr h)"]},
{id:"initial-sound1",provider:"prefix_certificate",callee:"checkInitial_sound",container:"numeric196_after54_no_excluded_P",args:["hc"]},
{id:"actual-rank12",provider:"rank_adapter",callee:"numeric196_time_le_rank",source_name:"Actual196VariableWidthRank.numeric196_time_le_rank",container:"numeric196_after54_no_excluded_P",args:["rankTree","6","(by omega)","(by omega)","checked_rows","t","(by omega)","d","L","hd","r","hr"]},
{id:"coverage4",provider:"source",callee:"predecessor_covered",container:"surviving_predecessor",args:["p","q","hp","hq"]},
{id:"survivor5",provider:"source",callee:"surviving_predecessor",container:"numeric196_O_predecessor_supported",args:["p","(wordPrefix (columnSum d L) 6)","hp","hpred","(numeric196_after54_no_excluded_P t ht d L hd)"]},
{id:"canonical-cut5",provider:"source",callee:"numeric196_after54_no_excluded_P",container:"numeric196_O_predecessor_supported",args:["t","ht","d","L","hd"]}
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
C("actual-time54-bound3",E.time_bound-50===E.rank_bound+1&&S.includes("(ht : 54 ≤ t)")&&S.includes("checkInitial rankTree 3"),"54<=t gives4<=t-50, contradicting t-50<=r<=3.");
C("same-canonical-and-pair",ws(D(S,"numeric196_O_predecessor_supported")).endsWith(ws("exact surviving_predecessor p (wordPrefix (columnSum d L) 6) hp hpred (numeric196_after54_no_excluded_P t ht d L hd)")),"No alternate witness or target.");
C("only-cut-inlet",ws(D(S,"surviving_predecessor")).includes("exact hEither.resolve_left hcut"),"Only excludedP membership is removed.");
C("time-not-strengthened",!/\b55 ≤ t\b|\b56 ≤ t\b/.test(U.signature(S,publics[2]).header+U.signature(S,publics[3]).header),"Public time54.");
C("one-build",input.accounting.constructions===1,"First selected source.");
C("before-comparison0",input.accounting.author_comparisons_before_save===0,"Saved checker/input before first comparison.");
C("no-source-edit",input.accounting.source_changes===0&&input.accounting.audit_changes===0,"Exact first pair.");
C("no-old-execution",input.accounting.inverse_calls===0&&input.accounting.rank_propagations===0&&input.accounting.source_native===0&&input.accounting.old_proof_replays===0,"No native, inverse, rank propagation or old replay.");
C("Root-claim",input.claim.owner==="Root370"&&input.claim.task==="p196-root370-first-J-P-finite-rank-certificate","Existing claim.");
const texts=[
"The four public endpoints have full arities0/0/5/8 and complete matching imported audits.",
"The full5 and full8 use exact canonical196 time54, with no added width, guard or caller occurrence.",
"All23 retained O targets retain their exact61 saved predecessor entries before the finite cut.",
"Twelve inherited P roots have ranks at most3, accounting for14 pair occurrences;47 correlated pairs and43 distinct P words remain.",
"The proof tree is exactly27 saved nodes and18 saved edges. No new rank is inferred.",
"Every stored child has strictly smaller inherited rank, and the balanced literal tree resolves every lookup.",
"No node matches the held Low78/K38/M62/N25/O91 trees, so no auxiliary expansion or old row reexecution is needed.",
"All27 row proofs and three finite list checks use ordinary decide +kernel. This review does not execute those Lean proofs.",
"The named-argument complete-enumeration bridge and fast membership equivalence are reused literally.",
"The full12 actual196 variable-width rank theorem receives the SAME canonical witness at k6; time54 exceeds rank3.",
"The coverage helper is literal modulo its target name and retains exact prefixPredecessors membership.",
"All surviving Oouter4 pairs have Pouter13; all Oouter17 pairs have Pouter8. These are prefix correlations, not new actual carry proofs.",
"Every O target retains a necessary parent; no entire O arm or global196 result is closed.",
"Six source calls supply29 explicit operands plus3 named transport arguments; imported audits supply13 operands.",
"One source construction and one author comparison preserve the first pair, with no native or old-proof replay.",
"Root owns separate actual-P construction and the later original8 attachment; this certificate asserts no survivor realizability."
];
texts.forEach((finding,i)=>findings.push({id:"F"+(i+1),finding}));
return{schema:"support388-P-certificate-author-report-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",checks:checks.length,findings:findings.length,check_results:checks,finding_results:findings,calls,source:input.pins.source,audit:input.pins.audit,summary:{public_arities:E.public_arities,targets:23,saved_pairs:61,excluded_roots:12,cut_occurrences:14,nodes:27,edges:18,new_fast_rows:27,reused_rows:0,surviving_pairs:47,surviving_unique_P:43,root_rank_bound:3,time_bound:54,source_calls:6,source_operands:29,named_transport_arguments:3,audit_operands:13,source_changes:0,audit_changes:0,native:0,inverse:0,rank_propagations:0,old_proof_replays:0},qualification:input.qualifications,claim:input.claim};
