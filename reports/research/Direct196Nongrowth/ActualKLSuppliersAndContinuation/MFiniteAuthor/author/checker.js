const {H,U}=new Function(input.utility+"return {H,U};")();
const checks=[],findings=[],calls=[];
function C(id,ok,detail){checks.push({id,pass:!!ok,detail});if(!ok){const e=Error(id);e.partial={checks,findings,calls};throw e;}}
const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const ws=s=>s.replace(/\s+/g," ").trim();
const key=w=>JSON.stringify(w), W=w=>"["+w.join(",")+"]";
const source=input.bodies.source,audit=input.bodies.audit,expected=input.expected;
for(const [k,raw]of Object.entries(input.bodies))C("pin/"+k,same(H.textPin(raw),input.pins[k]),input.pins[k]);
C("no-placeholder",!/\b(sorry|admit|native_decide|unsafe)\b|^axiom\s/m.test(source+audit),"No placeholder, custom axiom or native_decide.");
C("imports",same([...source.matchAll(/^import (.+)$/gm)].map(m=>m[1]),expected.imports),"Exact three providers.");
C("namespace",source.includes("namespace Direct196Nongrowth.FirstJSixColumnImmediateMCuts\n")&&source.endsWith("end Direct196Nongrowth.FirstJSixColumnImmediateMCuts\n"),"Exact namespace.");
const publics=[...source.matchAll(/^theorem (\w+)/gm)].map(m=>m[1]);
C("public-names",same(publics,expected.public_names),publics);
publics.forEach((n,i)=>C("public-arity/"+n,U.signature(source,n).names.length===expected.public_arities[i],U.signature(source,n).source_type));
const sig=U.signature(source,"numeric196_L_predecessor_supported");
C("main-exact-domain",same(sig.names,["t","ht","d","L","hd","p","hp","hpred"])&&ws(sig.source_type)===ws("(t : Nat) (ht : 55 ≤ t) (d : Nat → Nat) (L : Nat) (hd : Canonical (orbit 196 t) d L) (p : Word) (hp : p ∈ twoLTargets) (hpred : wordPrefix (columnSum d L) 6 ∈ SevenColumn.prefixPredecessors p) : (p, wordPrefix (columnSum d L) 6) ∈ survivingLMPairs"),"No added guard, width or actual-history premise.");
let ai=0;const auditNamed=audit.replace(/^example/gm,()=> "theorem audit_"+ai++);
C("audit-count",ai===4,ai);
for(let i=0;i<4;i++){
 const a=U.signature(auditNamed,"audit_"+i),s=U.signature(source,publics[i]);
 C("audit-type/"+i,ws(a.source_type)===ws(s.source_type),a.source_type);
 const declaration=U.decl(auditNamed,"audit_"+i);
 const body=declaration.slice(declaration.indexOf(":=")+2).split(/\n#print axioms/)[0].trim();
 C("audit-application/"+i,ws(body)===ws(publics[i]+" "+s.names.join(" ")),body);
 C("source-query/"+i,source.includes("#print axioms "+publics[i]+"\n"),publics[i]);
 C("audit-query/"+i,audit.includes("#print axioms Direct196Nongrowth.FirstJSixColumnImmediateMCuts."+publics[i]+"\n"),publics[i]);
}
function arrayDef(name){const start=source.indexOf("def "+name+" "),eq=source.indexOf(":=",start),begin=source.indexOf("[",eq);let depth=0,end=-1;for(let i=begin;i<source.length;i++){if(source[i]==="[")depth++;if(source[i]==="]"&&!--depth){end=i+1;break;}}if(end<0)throw Error("array "+name);return JSON.parse(source.slice(begin,end));}
const Ls=arrayDef("twoLTargets"),excluded=arrayDef("excludedM");
C("two-L-targets",same(Ls,[[7,13,12,11,14,8],[7,13,12,11,14,9]]),Ls);
function pairsDef(name,next){const b=source.slice(source.indexOf("def "+name+" "),source.indexOf("def "+next+" "));return b.split("\n").flatMap(l=>{const m=l.match(/^\s*\((\[[^\]]*\]),\s*(\[.*\])\),?\s*$/);return m?[[JSON.parse(m[1]),JSON.parse(m[2])]]:[];});}
const saved=pairsDef("savedRows","survivingLMPairs"),survivors=pairsDef("survivingLMPairs","excludedM");
const dataRows=new Map(input.saved_data.rows.map(r=>[key(r.target),r]));
const dataRanks=new Map(input.saved_data.ranked.map(r=>[key(r.word),r]));
C("saved-counts",dataRows.size===778&&dataRanks.size===334,"Exact supplied maps.");
C("saved-targets",same(saved.map(x=>x[0]),Ls),"Both complete saved L rows.");
saved.forEach(([p,qs],i)=>C("saved-L-row/"+i,same(qs,dataRows.get(key(p)).predecessors),{target:p,count:qs.length}));
C("31-saved-pairs",saved.reduce((s,r)=>s+r[1].length,0)===31,"9+22 correlated entries.");
const expectedExcluded=[...new Map(saved.flatMap(x=>x[1]).filter(w=>dataRanks.has(key(w))).map(w=>[key(w),w])).values()];
C("excluded15",excluded.length===15&&same(excluded,expectedExcluded),excluded);
const expectedSurv=saved.flatMap(([p,qs])=>qs.filter(q=>!dataRanks.has(key(q))).map(q=>[p,q]));
C("surviving10",survivors.length===10&&same(survivors,expectedSurv),survivors);
C("survivor-outer16",survivors.every(x=>x[1][0]===16),"All retained M outers16; this is static data, not an actual growth claim.");
for(let i=0;i<saved.length;i++)for(let j=0;j<saved[i][1].length;j++){const q=saved[i][1][j];C("partition/"+i+"/"+j,excluded.some(w=>same(w,q))||survivors.some(pair=>same(pair,[saved[i][0],q])),q);}

function parseTree(raw){
 const start=raw.indexOf("def rankTree"),eq=raw.indexOf(":=",start),stop=raw.indexOf("\n\nprivate theorem row_",eq);
 if(start<0||stop<0)throw Error("tree declaration boundary");
 const text=raw.slice(eq+2,stop).trim();
 const tokens=text.match(/RankTree\.node|RankTree\.empty|\[[^\]]*\]|\d+|[()]/g)||[];
 if(tokens.join("").replace(/\s/g,"")!==text.replace(/\s/g,""))throw Error("tree lexical coverage");
 let at=0;const need=x=>{if(tokens[at++]!==x)throw Error("tree token "+x);};
 function read(){if(tokens[at]==="RankTree.empty"){at++;return null;}need("(");need("RankTree.node");const pivot=Number(tokens[at++]),word=JSON.parse(tokens[at++]),rank=Number(tokens[at++]);const left=read(),right=read();need(")");return {pivot,word,rank,left,right};}
 const tree=read();if(at!==tokens.length)throw Error("trailing tree tokens");return tree;
}
const tree=parseTree(source),oldTree=parseTree(input.bodies.old_rank78),nodes=[];
(function walk(t){if(!t)return;walk(t.left);nodes.push(t);walk(t.right);})(tree);
C("tree62",nodes.length===62,"Exact new certificate nodes.");
const nodeMap=new Map(nodes.map(n=>[key(n.word),n]));
C("tree-unique",nodeMap.size===nodes.length,"No repeated certificate word.");
const wordCode=w=>w.reduce((a,d)=>19*a+d,1);
function lookup(t,w){const k=wordCode(w);while(t){if(k<t.pivot)t=t.left;else if(t.pivot<k)t=t.right;else return same(w,t.word)?t.rank:null;}return null;}
const selectionMap=new Map(input.selection.nodes.map(n=>[key(n.word),n]));
let edgeCount=0,reused=0;
for(let i=0;i<nodes.length;i++){
 const n=nodes[i],savedRank=dataRanks.get(key(n.word)),savedRow=dataRows.get(key(n.word)),selected=selectionMap.get(key(n.word));
 C("node-shape/"+i,n.word.length===6&&n.word.every(d=>Number.isInteger(d)&&0<=d&&d<=18)&&n.pivot===wordCode(n.word)&&n.rank<=4,{word:n.word,rank:n.rank});
 C("node-saved-rank/"+i,!!savedRank&&n.rank===savedRank.rank&&!!selected&&n.rank===selected.rank,"Exact saved value; no rank propagation.");
 C("node-saved-row/"+i,!!savedRow&&same(savedRank.predecessors,savedRow.predecessors)&&same(savedRow.predecessors,selected.predecessors),{count:savedRow?.predecessors.length});
 C("node-lookup/"+i,lookup(tree,n.word)===n.rank,{pivot:n.pivot});
 for(let j=0;j<savedRow.predecessors.length;j++){const q=savedRow.predecessors[j],qn=nodeMap.get(key(q));edgeCount++;C("edge/"+i+"/"+j,!!qn&&qn.rank<n.rank&&lookup(tree,q)===qn.rank,{parent:n.word,child:q,rank:n.rank,child_rank:qn?.rank});}
 const decl=U.decl(source,"row_"+i);
 C("row-type/"+i,ws(U.signature(source,"row_"+i).returnType)===ws("checkRow rankTree SevenColumn.fastPrefixPredecessors "+W(n.word)+" "+n.rank+" = true"),"Complete fast inverse row.");
 const body=ws(decl.slice(decl.indexOf(":=")+2));
 if(same(n.word,expected.old_word)){
  reused++;
  C("old-zero-lookup",lookup(oldTree,n.word)===0&&n.rank===0,"Static lookup only; accepted old row is not recomputed.");
  C("old-zero-application",body.includes("lookup_all FirstJSixColumnLowTailCertificate.checked_rows hLookup")&&body.includes("checkRow_sound hOld hOriginal")&&body.includes("(SevenColumn.fastPrefixPredecessors_mem_iff).mp hq")&&body.endsWith("omega"),"Old checked row implies an impossible rank below0.");
 }else C("new-private-fast-proof/"+i,body==="by decide +kernel","Unexecuted ordinary Lean kernel decision.");
}
C("selected-node-set",selectionMap.size===nodeMap.size&&[...selectionMap.keys()].every(k=>nodeMap.has(k)),"Exact selected closure.");
C("edge51",edgeCount===51,edgeCount);
C("reuse1-new61",reused===1&&nodes.length-reused===61,{reused,new:nodes.length-reused});
for(let i=0;i<excluded.length;i++)C("root-lookup/"+i,lookup(tree,excluded[i])!==null&&lookup(tree,excluded[i])<=4,{word:excluded[i],rank:lookup(tree,excluded[i])});
const checkTree=t=>t?"("+checkTree(t.left)+" ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors "+W(t.word)+" "+t.rank+" = true ∧ "+checkTree(t.right)+")":"True";
const nodeIndex=new Map(nodes.map((n,i)=>[key(n.word),i]));
const proofTree=t=>t?"⟨"+proofTree(t.left)+", row_"+nodeIndex.get(key(t.word))+", "+proofTree(t.right)+"⟩":"True.intro";
const fastDecl=U.decl(source,"fast_checked_rows"),fastBody=fastDecl.slice(fastDecl.indexOf(":=")+2);
C("complete-tree-All-proof",ws(fastBody)===ws("by change "+checkTree(tree)+" exact "+proofTree(tree)),"Every tree node uses its exact private theorem once.");
C("ordinary-completeness",ws(U.decl(source,"checked_rows")).includes(ws("exact checkedRows_of_complete_enumeration fast_checked_rows (fun p q h => (SevenColumn.fastPrefixPredecessors_mem_iff).mpr h)")),"Original inverse membership maps to complete fast enumeration.");
const cert=input.bodies.prefix_certificate;
C("checkRow-complete-definition",cert.includes("(pred p).all (checkBelow tree r)"),"Closed rows quantify over the entire predecessor function.");
C("checkBelow-strict-rank",cert.includes("| some s => decide (s < r)"),"Strict rank descent is imported, not reproved.");

function declOnly(s,n){return U.decl(s,n).split(/\n#print axioms/)[0].trim();}
const donorCoverage=declOnly(input.bodies.donor_L,"predecessor_covered").replaceAll("threeKTargets","twoLTargets");
C("literal-coverage-helper",declOnly(source,"predecessor_covered")===donorCoverage,"Only the exact target definition name changes; old304 proof is reused.");
const donorNoRoot=declOnly(input.bodies.old_rank78,"numeric196_after55_no_low_first_J")
 .replaceAll("numeric196_after55_no_low_first_J","numeric196_after55_no_excluded_M").replaceAll("excludedJ","excludedM");
C("literal-time55-proof",declOnly(source,"numeric196_after55_no_excluded_M")===donorNoRoot,"Same canonical/time50 rank application and contradiction.");
C("fast-coverage-two-rows",ws(declOnly(source,"checked_coverage"))===ws("private theorem checked_coverage : savedRows.all (fun row => (SevenColumn.fastPrefixPredecessors row.1).all (fun q => decide (q ∈ row.2))) = true := by decide +kernel"),"Completeness of the two stored rows will be checked by Lean.");
C("static-survivor-partition",ws(declOnly(source,"checked_survivors"))===ws("private theorem checked_survivors : savedRows.all (fun row => row.2.all (fun q => decide (q ∈ excludedM ∨ (row.1, q) ∈ survivingLMPairs))) = true := by decide +kernel"),"All31 entries retain the exact correlation.");
function explicitNames(signature){return signature.groups.filter(g=>g[0]==="(").flatMap(g=>g.slice(1,g.indexOf(":")).trim().split(/\s+/));}
const callSpecs=[
 {id:"reuse-lookup2",provider:"prefix_certificate",callee:"lookup_all",container:"row_"+nodeIndex.get(key(expected.old_word)),args:["FirstJSixColumnLowTailCertificate.checked_rows","hLookup"]},
 {id:"reuse-zero-rank2",provider:"prefix_certificate",callee:"checkRow_sound",container:"row_"+nodeIndex.get(key(expected.old_word)),args:["hOld","hOriginal"]},
 {id:"complete-enumeration2",provider:"prefix_certificate",callee:"checkedRows_of_complete_enumeration",container:"checked_rows",args:["fast_checked_rows","(fun p q h => (SevenColumn.fastPrefixPredecessors_mem_iff).mpr h)"]},
 {id:"initial-sound1",provider:"prefix_certificate",callee:"checkInitial_sound",container:"numeric196_after55_no_excluded_M",args:["hc"]},
 {id:"actual196-rank12",provider:"rank_adapter",callee:"numeric196_time_le_rank",source_name:"Actual196VariableWidthRank.numeric196_time_le_rank",container:"numeric196_after55_no_excluded_M",args:["rankTree","6","(by omega)","(by omega)","checked_rows","t","(by omega)","d","L","hd","r","hr"]},
 {id:"complete-two-row4",provider:"source",callee:"predecessor_covered",container:"surviving_predecessor",args:["p","q","hp","hq"]},
 {id:"correlated-survivor5",provider:"source",callee:"surviving_predecessor",container:"numeric196_L_predecessor_supported",args:["p","(wordPrefix (columnSum d L) 6)","hp","hpred","(numeric196_after55_no_excluded_M t ht d L hd)"]},
 {id:"canonical-exclusion5",provider:"source",callee:"numeric196_after55_no_excluded_M",container:"numeric196_L_predecessor_supported",args:["t","ht","d","L","hd"]}
];
for(const call of callSpecs){
 const signature=U.signature(input.bodies[call.provider],call.callee),formals=explicitNames(signature);
 C("call-arity/"+call.id,formals.length===call.args.length,{formal_count:formals.length,actual_count:call.args.length});
 const expectedCall=(call.source_name||call.callee)+" "+call.args.join(" ");
 C("call-operands/"+call.id,ws(declOnly(source,call.container)).includes(ws(expectedCall)),{expected:expectedCall});
 calls.push({...call,formal_type:signature.source_type,substitutions:Object.fromEntries(formals.map((name,i)=>[name,call.args[i]]))});
}
C("source-operands33",calls.reduce((s,c)=>s+c.args.length,0)===33,33);
C("audit-operands13",expected.public_arities.reduce((a,b)=>a+b,0)===13,13);
C("time55-versus-rank4",source.includes("(ht : 55 ≤ t)")&&source.includes("checkInitial rankTree 4")&&source.includes("t (by omega) d L hd r hr"),"From55≤t, t−50≥5; the imported bound t−50≤r and r≤4 contradict.");
C("surviving-proof-no-extra-inlet",ws(declOnly(source,"surviving_predecessor")).includes("exact hEither.resolve_left hcut"),"Only exact predecessor membership plus excludedM avoidance is used.");
C("main-preserves-canonical",ws(declOnly(source,"numeric196_L_predecessor_supported")).endsWith(ws("exact surviving_predecessor p (wordPrefix (columnSum d L) 6) hp hpred (numeric196_after55_no_excluded_M t ht d L hd)")),"The SAME d,L,t witness is passed to the full5 exclusion.");
C("no-imported-old-table",!/^import .*DescendantPredecessors/m.test(source),"No uncompiled ordered256 table dependency.");
C("no-new-rank-computation",input.accounting.rank_recomputations===0&&input.accounting.inverse_executions===0,"The execution only checks saved rows and ranks.");
const texts=[
"Four public endpoints have full arities0/0/5/8; all imported audits are complete and query the fully qualified names.",
"The main full8 domain is exactly canonical196 at time≥55, one of two L prefixes, and SAME predecessor membership. No width, guard or history caller is added.",
"The two saved L rows contain9 and22 M entries. Their exact correlated remainder is3 and7, giving10 pairs.",
"Fifteen distinct M roots are excluded. Their recorded maximum rank is4, so the actual196 time50 adapter gives the threshold55.",
"The selected certificate contains62 nodes and51 saved edges; every node agrees with the supplied334-rank map and778-row data.",
"All saved children occur in the certificate with strictly smaller recorded rank. No inverse or rank propagation is executed.",
"One existing rank-zero node is reused through old low78.checked_rows and checkRow_sound. Its old predecessor decision is not replayed.",
"The other61 rows use private ordinary decide +kernel proofs over the complete fast inverse. These are source candidates until actual Lean compilation.",
"checkedRows_of_complete_enumeration and the exact fast-membership equivalence transfer the new tree to the original predecessor relation.",
"The full12 actual196 rank adapter receives the SAME canonical d,L,t and k6, with all12 operands explicit.",
"The previous generic L coverage helper is reused literally apart from the target definition name; both finite target definitions reduce to the same two list entries.",
"The finite31-entry classification preserves every L/M pairing. The ten remaining pairs are necessary alternatives, not realizability assertions.",
"Eight typed theorem applications have33 explicit operands; the four audits have13 explicit operands in total.",
"The saved-data selector ran once after authenticated code/input. It selected a closure without executing an inverse or deriving any new rank.",
"The source was constructed once. This is an author source/interface/data comparison, not independent review or native admission.",
"Root retains actualM witness construction and native control. No original8 premise or unconstrained future carry is changed by this generic supplier."
];
texts.forEach((finding,i)=>findings.push({id:"F"+(i+1),finding}));
return {schema:"support388-M-certificate-author-report-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",checks:checks.length,findings:findings.length,check_results:checks,finding_results:findings,calls,summary:{public_arities:expected.public_arities,roots:15,nodes:62,edges:51,reused_old_zero_rows:1,new_fast_rows:61,surviving_pairs:10,source_calls:calls.length,source_operands:33,audit_operands:13,max_saved_rank:4,time_bound:55,source_changes:0,audit_changes:0,native:0,inverse:0,rank_recomputations:0},source:input.pins.source,audit:input.pins.audit,qualification:input.qualifications,claim:input.claim};