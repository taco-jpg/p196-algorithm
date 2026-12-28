
const {H,U}=new Function(input.utility+"return {H,U};")();
const checks=[],findings=[],calls=[];
function C(id,ok,detail=null){checks.push({id,pass:!!ok,detail});if(!ok){const e=Error(id);e.partial={checks,findings,calls};throw e;}}
const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),key=w=>JSON.stringify(w),W=w=>"["+w.join(",")+"]",ws=s=>s.replace(/\s+/g," ").trim();
const source=input.bodies.source,audit=input.bodies.audit,E=input.expected;
function D(s,n){return U.decl(s,n).split(/\n#print axioms/)[0].trim();}
for(const [n,s]of Object.entries(input.bodies))C("pin/"+n,same(H.textPin(s),input.pins[n]),input.pins[n]);
C("imports",same([...source.matchAll(/^import (.+)$/gm)].map(m=>m[1]),E.imports));
C("namespace",source.includes("namespace Direct196Nongrowth.FirstJSixColumnImmediateOCuts\n")&&source.endsWith("end Direct196Nongrowth.FirstJSixColumnImmediateOCuts\n"));
C("no-placeholder",!/\b(sorry|admit|native_decide|unsafe)\b|^axiom\s/m.test(source+audit));
const publics=[...source.matchAll(/^theorem (\w+)/gm)].map(m=>m[1]);
C("publics",same(publics,E.public_names),publics);
publics.forEach((n,i)=>C("arity/"+n,U.signature(source,n).names.length===E.public_arities[i],U.signature(source,n).source_type));
C("full8-domain",ws(U.signature(source,E.public_names[3]).source_type)===ws("(t : Nat) (ht : 55 ≤ t) (d : Nat → Nat) (L : Nat) (hd : Canonical (orbit 196 t) d L) (p : Word) (hp : p ∈ sevenNTargets) (hpred : wordPrefix (columnSum d L) 6 ∈ SevenColumn.prefixPredecessors p) : (p, wordPrefix (columnSum d L) 6) ∈ survivingNOPairs"));
let ai=0;const auditNamed=audit.replace(/^example/gm,()=> "theorem audit_"+ai++);
C("four-full-audits",ai===4);
for(let i=0;i<4;i++){
 const a=U.signature(auditNamed,"audit_"+i),s=U.signature(source,publics[i]);
 C("audit-type/"+i,ws(a.source_type)===ws(s.source_type));
 const d=D(auditNamed,"audit_"+i),b=d.slice(d.indexOf(":=")+2).trim();
 C("audit-application/"+i,ws(b)===ws(publics[i]+" "+s.names.join(" ")),b);
 C("source-query/"+i,source.includes("#print axioms "+publics[i]+"\n"));
 C("audit-query/"+i,audit.includes("#print axioms Direct196Nongrowth.FirstJSixColumnImmediateOCuts."+publics[i]+"\n"));
}
function arr(name){const d=D(source,name),q=d.indexOf(":=");return JSON.parse(d.slice(q+2).trim());}
function pairDef(name){const d=D(source,name);return d.split("\n").flatMap(l=>{const m=l.match(/^\s*\((\[[^\]]*\]),\s*(\[.*\])\),?\s*$/);return m?[[JSON.parse(m[1]),JSON.parse(m[2])]]:[];});}
const targets=arr("sevenNTargets"),excluded=arr("excludedO"),rows=pairDef("savedRows"),survivors=pairDef("survivingNOPairs");
C("targets7",targets.length===7&&same(targets,input.selection.sevenNTargets));
C("five-roots",excluded.length===5&&same(excluded,input.selection.excludedO.map(n=>n.word)));
C("target-heads",same(rows.map(x=>x[0]),targets));
const savedRows=new Map(input.saved_data.rows.map(r=>[key(r.target),r])),savedRanks=new Map(input.saved_data.ranked.map(r=>[key(r.word),r]));
let count=0;
for(let i=0;i<rows.length;i++){
 const [p,qs]=rows[i],old=savedRows.get(key(p));count+=qs.length;
 C("exact-saved-row/"+i,!!old&&same(qs,old.predecessors),{target:p,count:qs.length});
 for(let j=0;j<qs.length;j++)C("finite-partition/"+i+"/"+j,excluded.some(q=>same(q,qs[j]))||survivors.some(pair=>same(pair,[p,qs[j]])),qs[j]);
}
C("saved-pairs29",count===29);
const filtered=rows.flatMap(([p,qs])=>qs.filter(q=>!excluded.some(e=>same(q,e))).map(q=>[p,q]));
C("surviving-pairs23",survivors.length===23&&same(survivors,filtered));
C("mixed-O-outers",same([...new Set(survivors.map(x=>x[1][0]))].sort((a,b)=>a-b),[4,17]));
C("no-unselected-realizability",input.qualifications.survivors.includes("not realizability"));
function parseTree(s){
 const text=D(s,"rankTree").split(":=").slice(1).join(":=").trim();
 const tokens=text.match(/RankTree\.node|RankTree\.empty|\[[^\]]*\]|\d+|[()]/g)||[];
 C("tree-lexical-coverage/"+H.textPin(text).git_blob,tokens.join("").replace(/\s/g,"")===text.replace(/\s/g,""));
 let at=0;const need=x=>{if(tokens[at++]!==x)throw Error("tree token "+x);};
 function read(){if(tokens[at]==="RankTree.empty"){at++;return null;}need("(");need("RankTree.node");const pivot=Number(tokens[at++]),word=JSON.parse(tokens[at++]),rank=Number(tokens[at++]),left=read(),right=read();need(")");return{pivot,word,rank,left,right};}
 const t=read();C("tree-token-end/"+H.textPin(text).git_blob,at===tokens.length);return t;
}
function flat(t){return t?[...flat(t.left),t,...flat(t.right)]:[];}
const code=w=>w.reduce((a,d)=>19*a+d,1);
function lookup(t,w){const k=code(w);while(t){if(k<t.pivot)t=t.left;else if(t.pivot<k)t=t.right;else return same(w,t.word)?t.rank:null;}return null;}
const tree=parseTree(source),nodes=flat(tree),oldTree=parseTree(input.bodies.old_N25),oldNodes=flat(oldTree);
const nodeMap=new Map(nodes.map(n=>[key(n.word),n])),oldMap=new Map(oldNodes.map(n=>[key(n.word),n])),selectedMap=new Map(input.selection.selected_closure.map(n=>[key(n.word),n]));
C("selected77",selectedMap.size===77);
C("old25",oldNodes.length===25);
C("proof91",nodes.length===91&&nodeMap.size===91);
C("selected-old-union",same([...nodeMap.keys()].sort(),[...new Set([...selectedMap.keys(),...oldMap.keys()])].sort()));
C("auxiliary14",nodes.filter(n=>!selectedMap.has(key(n.word))).length===14);
C("overlap11",oldNodes.filter(n=>selectedMap.has(key(n.word))).length===11);
C("selected-edges76",input.selection.selected_closure.reduce((s,n)=>s+n.predecessors.length,0)===76);
for(const n of input.selection.selected_closure)C("selected-rank-copy/"+key(n.word),same(savedRanks.get(key(n.word)),n));
let newRows=0,oldRows=0,newEdges=0,treeEdges=0;
for(let i=0;i<nodes.length;i++){
 const n=nodes[i],old=oldMap.get(key(n.word)),saved=savedRanks.get(key(n.word));
 C("node-shape/"+i,n.word.length===6&&n.word.every(d=>Number.isInteger(d)&&0<=d&&d<=18)&&n.pivot===code(n.word)&&Number.isInteger(n.rank));
 C("node-saved-rank/"+i,!!saved&&saved.rank===n.rank);
 C("node-lookup/"+i,lookup(tree,n.word)===n.rank);
 treeEdges+=saved.predecessors.length;
 C("row-type/"+i,ws(U.signature(source,"row_"+i).returnType)===ws("checkRow rankTree SevenColumn.fastPrefixPredecessors "+W(n.word)+" "+n.rank+" = true"));
 const d=D(source,"row_"+i),b=ws(d.slice(d.indexOf(":=")+2));
 if(old){
  oldRows++;
  C("old-row-same-rank/"+i,old.rank===n.rank&&lookup(oldTree,n.word)===n.rank);
  C("old-row-symbolic-copy/"+i,b===ws("by exact copied_rank_row Direct196Nongrowth.FirstJSixColumnImmediateNCuts.rankTree rankTree "+W(n.word)+" "+n.rank+" Direct196Nongrowth.FirstJSixColumnImmediateNCuts.checked_rows (by decide +kernel) old_lookup_preserved"));
 }else{
  newRows++;
  C("new-row-kernel-proof/"+i,b==="by decide +kernel");
  const savedRow=savedRows.get(key(n.word));
  C("new-row-saved-edges/"+i,!!savedRow&&same(saved.predecessors,savedRow.predecessors));
  for(let j=0;j<saved.predecessors.length;j++){const q=saved.predecessors[j],qNode=nodeMap.get(key(q));newEdges++;C("new-edge/"+i+"/"+j,!!qNode&&qNode.rank<n.rank&&lookup(tree,q)===qNode.rank,{word:n.word,child:q,rank:n.rank,child_rank:qNode?.rank});}
 }
}
C("reuse25-new66",oldRows===25&&newRows===66,{oldRows,newRows});
C("edge-accounting",newEdges===70&&treeEdges===94,{newEdges,treeEdges});
for(let i=0;i<oldNodes.length;i++)C("global-old-lookup-preservation/"+i,lookup(tree,oldNodes[i].word)===oldNodes[i].rank);
C("old-preservation-proposition",ws(D(source,"old_lookup_preserved"))===ws("private theorem old_lookup_preserved : Direct196Nongrowth.FirstJSixColumnImmediateNCuts.rankTree.All (fun p r => lookup rankTree p = some r) := by decide +kernel"));
C("old-provider-public-type",ws(U.signature(input.bodies.old_N25,"checked_rows").returnType)==="CheckedRows rankTree SevenColumn.prefixPredecessors");
C("copied-helper7",same(U.signature(source,"copied_rank_row").names,["oldTree","newTree","p","r","hRows","hLookup","hPreserve"]));
C("copied-helper-literal",D(source,"copied_rank_row")===input.symbolic_helper.trim());
C("symbolic-before-instantiation",input.symbolic_helper.includes("(oldTree newTree : RankTree) (p : Word) (r : Nat)")&&!/\[[0-9]/.test(input.symbolic_helper));
C("fast-to-old-direction",input.symbolic_helper.includes("(SevenColumn.fastPrefixPredecessors_mem_iff).mp hq"));
C("old-checkRows-API",input.symbolic_helper.includes("checkedRows_closed hRows hLookup hqOld"));
C("lookup-all-transport",input.symbolic_helper.includes("lookup_all hPreserve hs"));
C("new-checkBelow-close",input.symbolic_helper.includes("unfold checkBelow\n  rw [hsNew]\n  exact decide_eq_true hlt"));
const indices=new Map(nodes.map((n,i)=>[key(n.word),i]));
const change=t=>t?"("+change(t.left)+" ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors "+W(t.word)+" "+t.rank+" = true ∧ "+change(t.right)+")":"True";
const tuple=t=>t?"⟨"+tuple(t.left)+", row_"+indices.get(key(t.word))+", "+tuple(t.right)+"⟩":"True.intro";
const fast=D(source,"fast_checked_rows");
C("all91-applied-assembly",ws(fast.slice(fast.indexOf(":=")+2))===ws("by change "+change(tree)+" exact "+tuple(tree)));
C("complete-original-relation",ws(D(source,"checked_rows"))===ws("theorem checked_rows : CheckedRows rankTree SevenColumn.prefixPredecessors := by exact checkedRows_of_complete_enumeration (tree := rankTree) (pred := SevenColumn.prefixPredecessors) (fast := SevenColumn.fastPrefixPredecessors) fast_checked_rows (fun p q h => (SevenColumn.fastPrefixPredecessors_mem_iff).mpr h)"));
C("root-bound4",ws(D(source,"checked_initials"))===ws("theorem checked_initials : excludedO.all (checkInitial rankTree 4) = true := by decide +kernel"));
for(let i=0;i<excluded.length;i++)C("excluded-root-rank4/"+i,lookup(tree,excluded[i])===4&&savedRanks.get(key(excluded[i])).rank===4);
C("auxiliary-rank5-retained",lookup(tree,[8,7,17,12,8,14])===5);
C("caller55-not56",U.signature(source,E.public_names[2]).groups[1]==="(ht : 55 ≤ t)"&&U.signature(source,E.public_names[3]).groups[1]==="(ht : 55 ≤ t)");
const donorCoverage=D(input.bodies.old_N25,"predecessor_covered").replaceAll("sevenMTargets","sevenNTargets");
C("literal-coverage-reuse",D(source,"predecessor_covered")===donorCoverage);
const donorTime=D(input.bodies.old_N25,"numeric196_after56_no_excluded_N").replaceAll("numeric196_after56_no_excluded_N","numeric196_after55_no_excluded_O").replaceAll("excludedN","excludedO").replaceAll("56 ≤ t","55 ≤ t").replaceAll("hr5","hr4");
C("literal-time-proof-reuse",D(source,"numeric196_after55_no_excluded_O")===donorTime);
C("coverage-whole-fast",ws(D(source,"checked_coverage"))===ws("private theorem checked_coverage : savedRows.all (fun row => (SevenColumn.fastPrefixPredecessors row.1).all (fun q => decide (q ∈ row.2))) = true := by decide +kernel"));
C("finite-survivor-partition",ws(D(source,"checked_survivors"))===ws("private theorem checked_survivors : savedRows.all (fun row => row.2.all (fun q => decide (q ∈ excludedO ∨ (row.1, q) ∈ survivingNOPairs))) = true := by decide +kernel"));
function explicitNames(sig){return sig.groups.filter(g=>g[0]==="(").flatMap(g=>g.slice(1,g.indexOf(":")).trim().split(/\s+/));}
const specs=[
{id:"complete2",provider:"prefix_certificate",callee:"checkedRows_of_complete_enumeration",container:"checked_rows",named:["(tree := rankTree)","(pred := SevenColumn.prefixPredecessors)","(fast := SevenColumn.fastPrefixPredecessors)"],args:["fast_checked_rows","(fun p q h => (SevenColumn.fastPrefixPredecessors_mem_iff).mpr h)"]},
{id:"initial1",provider:"prefix_certificate",callee:"checkInitial_sound",container:"numeric196_after55_no_excluded_O",args:["hc"]},
{id:"actual-rank12",provider:"rank_adapter",callee:"numeric196_time_le_rank",source_name:"Actual196VariableWidthRank.numeric196_time_le_rank",container:"numeric196_after55_no_excluded_O",args:["rankTree","6","(by omega)","(by omega)","checked_rows","t","(by omega)","d","L","hd","r","hr"]},
{id:"coverage4",provider:"source",callee:"predecessor_covered",container:"surviving_predecessor",args:["p","q","hp","hq"]},
{id:"survivor5",provider:"source",callee:"surviving_predecessor",container:"numeric196_N_predecessor_supported",args:["p","(wordPrefix (columnSum d L) 6)","hp","hpred","(numeric196_after55_no_excluded_O t ht d L hd)"]},
{id:"cut5",provider:"source",callee:"numeric196_after55_no_excluded_O",container:"numeric196_N_predecessor_supported",args:["t","ht","d","L","hd"]},
{id:"closed3",provider:"prefix_certificate",callee:"checkedRows_closed",container:"copied_rank_row",args:["hRows","hLookup","hqOld"]},
{id:"lookup2",provider:"prefix_certificate",callee:"lookup_all",container:"copied_rank_row",args:["hPreserve","hs"]}
];
for(let i=0;i<nodes.length;i++)if(oldMap.has(key(nodes[i].word)))specs.push({id:"copy7/"+i,provider:"source",callee:"copied_rank_row",container:"row_"+i,args:["Direct196Nongrowth.FirstJSixColumnImmediateNCuts.rankTree","rankTree",W(nodes[i].word),String(nodes[i].rank),"Direct196Nongrowth.FirstJSixColumnImmediateNCuts.checked_rows","(by decide +kernel)","old_lookup_preserved"]});
for(const c of specs){const sig=U.signature(input.bodies[c.provider],c.callee),names=explicitNames(sig);C("call-arity/"+c.id,names.length===c.args.length);C("call-arguments/"+c.id,ws(D(source,c.container)).includes(ws((c.source_name||c.callee)+" "+(c.named||[]).concat(c.args).join(" "))),c.args);calls.push({...c,formal_type:sig.source_type,substitutions:Object.fromEntries(names.map((n,i)=>[n,c.args[i]]))});}
C("selected-calls33",calls.length===33);C("explicit-operands209",calls.reduce((n,c)=>n+c.args.length,0)===209);
C("named-implicit-operands3",calls.reduce((n,c)=>n+(c.named||[]).length,0)===3);C("audit-operands13",E.public_arities.reduce((a,b)=>a+b,0)===13);
C("time55-vs-rank4",55-50>4);
C("no-new-inverse-execution",input.accounting.inverse_calls===0&&input.accounting.rank_propagations===0&&input.accounting.native_attempts===0);
C("source-first-pair",input.accounting.builds===1&&input.accounting.source_changes===0&&input.accounting.audit_changes===0);
const texts=[
"Four public endpoints retain full arities0/0/5/8 with complete matching imported audits.",
"The exact full8 domain uses actual196 time55, the SAME canonical row and predecessor membership; no guard, width or growth premise is added.",
"Seven N targets retain all29 saved O entries before the finite cut.",
"Five distinct saved rank4 O roots account for six pair occurrences; the23 surviving correlated pairs retain both outer4 and outer17.",
"The selected O closure remains exactly77 nodes and76 copied edges; no rank was recomputed.",
"The reusable proof tree has91 nodes: all77 selected nodes plus14 unchanged auxiliary N25 nodes.",
"All25 N25 nodes are preserved with their exact lookup ranks. Their existing CheckedRows theorem is consumed through the new symbolic full7 transport.",
"The25 copied rows execute no old inverse proof. The preservation check evaluates only the finite lookup table, not predecessor enumeration.",
"The remaining66 row statements use decide +kernel on the complete fast inverse. Their Lean execution belongs exclusively to Root's native controller.",
"The new helper transports fast membership into the old ordinary relation, gets a strict-rank child from checkedRows_closed, and preserves its lookup using lookup_all.",
"All91 row proofs are assembled into the exact RankTree.All shape. The accepted complete-enumeration theorem returns the ordinary predecessor relation.",
"The auxiliary rank5 N25 root does not affect the caller bound: every excluded O lookup is4 and checked_initials uses4, so time55 suffices.",
"The original full12 actual196 variable-width rank adapter is applied directly; no generic rank induction or orbit calculation is replayed.",
"Coverage and canonical-time proof patterns are literal N25 donor reuse modulo target/bound names. Seven N coverage checks are new obligations.",
"Thirty-three selected typed source calls supply209 explicit plus3 named implicit operands; the four audits supply13 explicit operands.",
"One build and one author comparison preserve the first pair. This is source-only; no native, inverse search, rank propagation or old certificate replay is performed."
];
texts.forEach((finding,i)=>findings.push({id:"F"+(i+1),finding}));
return{schema:"support388-O77-reusable91-author-report-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",checks:checks.length,findings:findings.length,check_results:checks,finding_results:findings,calls,summary:{public_arities:E.public_arities,targets:7,saved_pairs:29,excluded_roots:5,selected_nodes:77,selected_edges:76,proof_nodes:91,proof_edges:94,old_reused_rows:25,shared_selected_rows:11,auxiliary_old_nodes:14,new_fast_rows:66,new_row_edges:70,surviving_pairs:23,max_excluded_rank:4,max_tree_rank:5,time_bound:55,source_calls:33,explicit_source_operands:209,named_implicit_operands:3,audit_operands:13,source_changes:0,audit_changes:0,native:0,inverse:0,rank_propagations:0},source:input.pins.source,audit:input.pins.audit,qualification:input.qualifications,claim:input.claim};
