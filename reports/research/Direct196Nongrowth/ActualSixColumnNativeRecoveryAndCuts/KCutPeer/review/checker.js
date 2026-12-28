function review(I,H,U) {
"use strict";
const checks=[],findings=[],calls=[],edges=[],selectedRows=[];
const norm=s=>s.replace(/\s+/g,"");
const canon=x=>x===null||typeof x!=="object"?JSON.stringify(x):Array.isArray(x)?"["+x.map(canon).join(",")+"]":"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+canon(x[k])).join(",")+"}";
const eq=(a,b)=>canon(a)===canon(b);
function check(label,ok,evidence){const v={number:checks.length+1,label,status:ok?"PASS":"FAIL",evidence};checks.push(v);if(!ok){const e=new Error(label);e.reviewReport={schema:"verification387-high-first-J-successor-independent-report-v1",status:"FAIL_REVIEW_INCOMPLETE",checks,findings,calls,selectedRows,edges};throw e;}return true;}
function same(label,a,b){return check(label,eq(a,b),{actual:a,expected:b});}
function textSame(label,a,b){return check(label,norm(a)===norm(b),{actual:a,expected:b,comparison:"whitespace only"});}
function finding(title,statement){findings.push({number:findings.length+1,title,statement});}
function raw(id){if(!I.files[id])throw Error("missing input file "+id);return I.files[id].raw;}
function sig(id,name,kind="theorem"){return U.signature(raw(id),name,kind);}
function body(id,name,kind="theorem"){
 const s=raw(id);
 if(kind==="def"){
  const escaped=U.esc(name);
  const start=s.search(new RegExp("^(?:private\\s+)?def\\s+"+escaped+"\\b","m"));
  if(start<0)throw Error("definition start "+id+"/"+name);
  let block=s.slice(start);
  const next=block.search(/\n(?=(?:private\s+)?(?:theorem|def|abbrev|instance)\s|#print\b|end\b|\/--|\/-!)/);
  if(next>=0)block=block.slice(0,next);
  const equation=block.search(/\n[ \t]*\|/),assignment=block.indexOf(":=");
  if(equation>=0&&(assignment<0||equation<assignment))return block.slice(equation).trim();
 }
 const g=U.signature(s,name,kind),tail=s.slice(g.end);
 if(!tail.startsWith(":="))throw Error("declaration assignment boundary "+id+"/"+name);
 let b=tail.slice(2);const k=b.search(/\n(?=(?:private\s+)?(?:theorem|def|abbrev|instance)\s|#print\b|end\b|\/--|\/-!)/);
 if(k>=0)b=b.slice(0,k);return b.trim();
}
function reader(s){
 const re=/\s+|[A-Za-z_][A-Za-z0-9_'.]*|[0-9]+|[()[\],=∧⟨⟩]/gy,ts=[];let at=0;
 while(at<s.length){re.lastIndex=at;const m=re.exec(s);if(!m)throw Error("literal token "+JSON.stringify(s.slice(at,at+80)));at=re.lastIndex;if(!/^\s+$/.test(m[0]))ts.push(m[0]);}
 let i=0;
 const R={peek:()=>ts[i],take:(want)=>{const x=ts[i++];if(want!==undefined&&x!==want)throw Error("token expected "+want+" got "+x);return x;},done:()=>{if(i!==ts.length)throw Error("unconsumed tokens "+ts.slice(i,i+8));},num:()=>{const x=R.take();if(!/^\d+$/.test(x))throw Error("non-natural token "+x);return Number(x);},literal:()=>{
  if(/^\d+$/.test(R.peek()||""))return R.num();
  const open=R.take();if(open!=="["&&open!=="(")throw Error("literal opening "+open);const close=open==="["?"]":")",xs=[];
  if(R.peek()!==close){for(;;){xs.push(R.literal());if(R.peek()!==",")break;R.take(",");}}
  R.take(close);return xs;
 }};return R;
}
function literal(s){const r=reader(s),v=r.literal();r.done();return v;}
function tree(s){
 const r=reader(s);
 function go(){if(r.peek()==="RankTree.empty"){r.take();return null;}r.take("(");r.take("RankTree.node");const key=r.num(),word=r.literal(),rank=r.num(),left=go(),right=go();r.take(")");return {key,word,rank,left,right};}
 const t=go();r.done();return t;
}
function inorder(t,out=[]){if(t){inorder(t.left,out);out.push(t);inorder(t.right,out);}return out;}
function wordCode(w){return w.reduce((a,d)=>19*a+d,1);}
function lookup(t,w){const k=wordCode(w);for(let n=t;n;){if(k<n.key)n=n.left;else if(k>n.key)n=n.right;else return eq(n.word,w)?n.rank:null;}return null;}
function widthConflict(w){return (w[0]!==w[4]||w[1]!==w[3]||w[2]%2!==0)&&(w[1]!==w[4]||w[2]!==w[3]);}
function propAST(s){
 const r=reader(s);
 function atom(){if(r.peek()==="("){r.take();const q=and();r.take(")");return q;}if(r.peek()==="True"){r.take();return {true:true};}r.take("checkRow");r.take("rankTree");r.take("SevenColumn.prefixPredecessors");const word=r.literal(),rank=r.num();r.take("=");r.take("true");return {row:{word,rank}};}
 function and(){const l=atom();if(r.peek()==="∧"){r.take();return {and:[l,and()]};}return l;}
 const a=and();r.done();return a;
}
function proofAST(s){
 const r=reader(s);
 function go(){if(r.peek()==="True.intro"){r.take();return {true:true};}r.take("⟨");const l=go();r.take(",");const name=r.take();if(!/^row_\d+$/.test(name))throw Error("row reference "+name);r.take(",");const rr=go();r.take("⟩");return {left:l,row:name,right:rr};}
 const a=go();r.done();return a;
}
function expectedProp(t){return t?{and:[expectedProp(t.left),{and:[{row:{word:t.word,rank:t.rank}},expectedProp(t.right)]}]}:{true:true};}
function explicitNames(g){return g.groups.filter(x=>x.startsWith("(")).flatMap(x=>x.slice(1,x.indexOf(":")).trim().split(/\s+/));}
function recordCall(name,args,types){calls.push({name,explicit_arity:args.length,args,types});}

function sameDigest(label,a,b){return check(label,eq(a,b),{actual_digest:H.textPin(canon(a)),expected_digest:H.textPin(canon(b)),digest_only:true});}
for(const[id,f]of Object.entries(I.files)){const p=H.textPin(f.raw);for(const k of["bytes","sha256","git_blob"])same(id+" "+k,p[k],f.pin[k]);}
const D=JSON.parse(raw("certificateInput")),GR=JSON.parse(raw("graphResult")),R=JSON.parse(raw("descendantResult")),initial=JSON.parse(raw("initialResult")),M=JSON.parse(raw("metadata"));
const parentPeer=JSON.parse(raw("descendantPeer")),initialPeer=JSON.parse(raw("initialPeer")),bridgePeer=JSON.parse(raw("bridgePeer"));
const S=raw("certificateSource"),A=raw("certificateAudit"),key=w=>w.join(",");
same("selected source",I.files.certificateSource.pin.git_blob,"547434765810cda4a37885093666692d708548dc");
same("selected audit",I.files.certificateAudit.pin.git_blob,"e4bcc61d0e733fb0c5d53b1de132f857655209c0");
same("descendant peer closed scope",parentPeer.status,"PASS_SOURCE_DATA_API_EXTENSION_RANK_ONLY_UNCOMPILED");
same("descendant peer exact source",parentPeer.selected.table.source.git_blob,I.files.tableSource.pin.git_blob);
same("descendant peer checks",parentPeer.summary.checks,8332);
same("initial peer status",initialPeer.status,"PASS_SOURCE_DATA_API_EXTENSION_ONLY_UNCOMPILED");
same("initial peer exact source",initialPeer.selected.source.git_blob,I.files.initialSource.pin.git_blob);
same("initial peer checks",initialPeer.summary.checks,535);
same("bridge peer scope",bridgePeer.status,"INDEPENDENT_SOURCE_API_PASS_NATIVE_UNBOUND");
same("bridge peer exact source",bridgePeer.selected.source.git_blob,I.files.bridge.pin.git_blob);
same("bridge peer checks",bridgePeer.summary.checks,277);
same("saved first256 graph identity",D.graphResult,I.files.graphResult.pin.git_blob);
same("exact reused builder identity",D.builder,I.files.certificateBuilder.pin.git_blob);
same("exact bridge identity",D.genericAdapter,I.files.bridge.pin.git_blob);
same("all chosen nodes already in first graph",D.selectedRankNodesAlreadyInFirstGraph,true);
same("root declaration",D.rootName,"excludedK");
same("source-only metadata",M.status,"SOURCE_ONLY_UNCOMPILED");
same("metadata selected counts",[M.nodes,M.roots,M.edges,M.maxRank,M.second512_dependencies],[38,11,29,3,0]);
same("metadata saved table source",M.source_table,I.files.tableSource.pin.git_blob);
same("metadata operations",[M.constructionExecutions,M.inverseExecutions,M.old_rank_proof_replays,M.nativeInvocations],[1,0,0,0]);
same("exact imports",Array.from(S.matchAll(/^import (.+)$/gm),m=>m[1]),[
 "P196.Direct196Nongrowth.Actual196VariableWidthRank",
 "P196.Direct196Nongrowth.FirstJSixColumnPredecessors",
 "P196.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors"]);
same("namespace",Array.from(S.matchAll(/^namespace (.+)$/gm),m=>m[1]),["Direct196Nongrowth.FirstJSixColumnImmediateKCuts"]);
same("public inventory",Array.from(S.matchAll(/^theorem (\w+)/gm),m=>m[1]),I.expected.public_names);
same("definition inventory",Array.from(S.matchAll(/^def (\w+)/gm),m=>m[1]),["excludedK","rankTree","highJ","survivorPairs"]);
same("private inventory",Array.from(S.matchAll(/^private theorem (\w+)/gm),m=>m[1]),[
 "exact_table_row",...Array.from({length:38},(_,i)=>"row_"+i),"highJ_supported","checked_survivors"]);
same("exact options",Array.from(S.matchAll(/^set_option (.+)$/gm),m=>m[1]),[
 "autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 8000000"]);
check("complete frozen prelude and suffix",S.startsWith(D.prelude)&&S.endsWith(D.suffix),{input:I.files.certificateInput.pin.git_blob});
check("no proof holes or native commands",!/\b(?:sorry|admit|native_decide|unsafe)\b|^axiom\s/m.test(S+"\n"+A),{native:0});
check("no added width shortcut or old leaf",!S.includes("shortWidthConflict")&&!S.includes("checked_widths")&&!S.includes("existing_zero_empty"),{all38_nodes_from_new_table:true});
const treeValue=tree(body("certificateSource","rankTree","def")),ns=inorder(treeValue),roots=literal(body("certificateSource","excludedK","def"));
same("node count",ns.length,38);same("input node count",D.nodes.length,38);
same("root count",roots.length,11);same("exact root ordering",roots,D.roots.map(r=>r.word));
same("distinct roots",new Set(roots.map(key)).size,11);
same("distinct node words",new Set(ns.map(n=>key(n.word))).size,38);
same("distinct node keys",new Set(ns.map(n=>n.key)).size,38);
same("all input node kinds new",D.nodes.every(n=>n.kind==="new"),true);
const graphRanked=new Map(GR.ranked.map(n=>[key(n.word),n])),nodeMap=new Map(ns.map((n,i)=>[key(n.word),{...n,index:i}]));
for(let i=0;i<ns.length;i++){
 const n=ns[i],d=D.nodes[i],g=graphRanked.get(key(n.word));
 same("node "+i+" literal word",n.word,d.word);
 same("node "+i+" literal rank",n.rank,d.rank);
 same("node "+i+" exact key",n.key,wordCode(n.word));
 check("node "+i+" finite six-domain",n.word.length===6&&n.word.every(x=>Number.isInteger(x)&&x>=0&&x<=18)&&Number.isInteger(n.rank)&&n.rank>=0,{word:n.word,rank:n.rank});
 if(i)check("node "+i+" key ordering",ns[i-1].key<n.key,{previous:ns[i-1].key,current:n.key});
 same("node "+i+" correct lookup",lookup(treeValue,n.word),n.rank);
 check("node "+i+" in saved first256 graph",!!g,{word:n.word});
 same("node "+i+" exact saved rank",g.rank,n.rank);
 same("node "+i+" exact saved predecessor list",g.predecessors,d.parents);
}
for(let i=0;i<roots.length;i++){
 const r=lookup(treeValue,roots[i]);
 same("root "+i+" input rank",r,D.roots[i].rank);
 check("root "+i+" rank at most3",r!==null&&r<=3,{root:roots[i],rank:r});
}
same("maximum selected rank",Math.max(...ns.map(n=>n.rank)),3);
same("only one row-data supplier",D.tables.length,1);
const T=D.tables[0];
same("supplier module",T.module,"FirstJSixColumnDescendantPredecessors");
same("supplier rowsName",T.rowsName,"frontierRows");
same("supplier exact selected source",T.source,I.files.tableSource.pin.git_blob);
sameDigest("supplier exact saved rows retained",T.rows,R.rows);
const tableRows=literal(body("tableSource","frontierRows","def"));
textSame("supplier full0 checked contract",sig("tableSource","checked_rows").returnType,"frontierRows.all (fun row => decide (prefixPredecessors row.1 = row.2)) = true");
same("supplier full0 arity",sig("tableSource","checked_rows").names,[]);
textSame("row extraction type preserved",sig("certificateSource","exact_table_row").source_type,sig("priorCertificate","exact_table_row").source_type);
textSame("row extraction proof preserved",body("certificateSource","exact_table_row"),body("priorCertificate","exact_table_row"));

for(let i=0;i<ns.length;i++){
 const n=ns[i],d=D.nodes[i],name="row_"+i,g=sig("certificateSource",name),b=body("certificateSource",name);
 same("row "+i+" nullary",g.names,[]);
 textSame("row "+i+" exact contract",g.returnType,"checkRow rankTree SevenColumn.prefixPredecessors "+JSON.stringify(n.word)+" "+n.rank+" = true");
 const actual=tableRows.filter(r=>eq(r[0],n.word)),saved=R.rows.filter(r=>eq(r.target,n.word)),frozen=T.rows.filter(r=>eq(r.target,n.word));
 same("row "+i+" literal multiplicity",actual.length,1);same("row "+i+" saved multiplicity",saved.length,1);same("row "+i+" input multiplicity",frozen.length,1);
 const parents=saved[0].predecessors;
 same("row "+i+" literal parents",actual[0][1],parents);
 same("row "+i+" frozen table parents",frozen[0].predecessors,parents);
 same("row "+i+" frozen node parents",d.parents,parents);
 const w=JSON.stringify(n.word),ps=JSON.stringify(parents);
 textSame("row "+i+" full proof",b,
 "by have hExact : SevenColumn.prefixPredecessors "+w+" = "+ps+" := exact_table_row _ _ _ _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.checked_rows (show ("+w+", "+ps+") ∈ _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.frontierRows by decide) simp only [checkRow, hExact] <;> decide");
 recordCall(name+"/exact_table_row",["frontierRows",w,ps,"FirstJSixColumnDescendantPredecessors.checked_rows","exact pair membership"],
 ["List (Word × List Word)","Word","List Word","all exact provider inverse equations","same provider list membership"]);
 for(const q of parents){
  const rank=lookup(treeValue,q);
  check("edge "+i+" -> "+key(q),rank!==null&&rank<n.rank,{word:n.word,rank:n.rank,predecessor:q,predecessor_rank:rank});
  edges.push({word:n.word,rank:n.rank,predecessor:q,predecessor_rank:rank});
 }
 same("row "+i+" exact finite height",n.rank,parents.length?1+Math.max(...parents.map(q=>lookup(treeValue,q))):0);
 selectedRows.push({index:i,word:n.word,rank:n.rank,parents,provider:T.module,source:T.source});
}
same("selected edge count",edges.length,29);
const reachable=new Set(),work=roots.slice();
while(work.length){const w=work.pop(),k=key(w);if(reachable.has(k))continue;reachable.add(k);
 const row=selectedRows.find(r=>eq(r.word,w));if(!row)throw Error("Missing selected node "+k);work.push(...row.parents);}
same("all38 nodes reachable",reachable.size,38);
textSame("reused RankTree.All",body("rankProvider","RankTree.All","def"),"| .empty => True | .node _ p r left right => left.All P ∧ P p r ∧ right.All P");
textSame("reused CheckedRows",body("rankProvider","CheckedRows","def"),"tree.All (fun p r => checkRow tree pred p r = true)");
textSame("reused checkRow",body("rankProvider","checkRow","def"),"(pred p).all (checkBelow tree r)");
textSame("reused checkInitial",body("rankProvider","checkInitial","def"),"match lookup tree p with | none => false | some r => decide (r ≤ bound)");
textSame("checked_rows full0 type",sig("certificateSource","checked_rows").returnType,"CheckedRows rankTree SevenColumn.prefixPredecessors");
const cb=body("certificateSource","checked_rows"),cm=cb.match(/^by\s+change\s+([\s\S]+?)\s+exact\s+([\s\S]+)$/);
check("complete changed proposition and proof structure",!!cm,{source:I.files.certificateSource.pin.git_blob});
sameDigest("full RankTree.All proposition",propAST(cm[1]),expectedProp(treeValue));
const proof=proofAST(cm[2]);let proofNodes=0;
function inspectProof(t,x,path){
 if(!t){same("empty proof branch "+path,x,{true:true});return;}
 check("proof node "+path,!!x&&!!x.row,{row:x&&x.row});
 same("proof binding "+path,x.row,"row_"+nodeMap.get(key(t.word)).index);proofNodes++;
 inspectProof(t.left,x.left,path+"L");inspectProof(t.right,x.right,path+"R");
}
inspectProof(treeValue,proof,"R");same("all38 row proofs used",proofNodes,38);
textSame("checked_initials full0 type",sig("certificateSource","checked_initials").returnType,"excludedK.all (checkInitial rankTree 3) = true");
textSame("checked_initials exact proof",body("certificateSource","checked_initials"),"by decide");
textSame("reused initial soundness type",sig("rankProvider","checkInitial_sound").source_type,
 "{tree : RankTree} {p : Word} {bound : Nat} (h : checkInitial tree bound p = true) : ∃ r, lookup tree p = some r ∧ r ≤ bound");
textSame("reused actual-time full12 type",sig("bridge","numeric196_time_le_rank").source_type,
 "(tree : RankTree) (k : Nat) (hk1 : 1 ≤ k) (hk24 : k ≤ 24) (hRows : CheckedRows tree SevenColumn.prefixPredecessors) (t : Nat) (ht : 50 ≤ t) (d : Nat → Nat) (L : Nat) (hd : Canonical (orbit 196 t) d L) (r : Nat) (hRank : lookup tree (wordPrefix (columnSum d L) k) = some r) : t - 50 ≤ r");
textSame("new actual exclusion full5 type",sig("certificateSource","numeric196_after54_no_excluded_K").source_type,
 "(t : Nat) (ht : 54 ≤ t) (d : Nat → Nat) (L : Nat) (hd : Canonical (orbit 196 t) d L) : wordPrefix (columnSum d L) 6 ∉ excludedK");
textSame("new actual exclusion proof",body("certificateSource","numeric196_after54_no_excluded_K"),
 "by intro hroot have hc := (List.all_eq_true.mp checked_initials) (wordPrefix (columnSum d L) 6) hroot obtain ⟨r, hr, hr3⟩ := checkInitial_sound hc have htime := Actual196VariableWidthRank.numeric196_time_le_rank rankTree 6 (by omega) (by omega) checked_rows t (by omega) d L hd r hr omega");
recordCall("numeric196_after54/checkInitial_sound",["hc"],["checkInitial rankTree 3 (wordPrefix (columnSum d L) 6) = true"]);
recordCall("numeric196_after54/full12",["rankTree","6","by omega","by omega","checked_rows","t","by omega","d","L","hd","r","hr"],
 ["RankTree","Nat","1≤6","6≤24","CheckedRows rankTree SevenColumn.prefixPredecessors","Nat","50≤t from54≤t","Nat→Nat","Nat","Canonical (orbit196 t) d L","Nat","lookup rankTree (wordPrefix (columnSum d L) 6)=some r"]);
same("k6 bound",[1<=6,6<=24],[true,true]);
const affine={variables:["t","s=t−50","r"],inequalities:[
 {name:"ht54",coefficients:[1,0,0,-54]},
 {name:"htime",coefficients:[0,-1,1,0]},
 {name:"hr3",coefficients:[0,0,-1,3]}],
 equation:{name:"Nat subtraction at t≥50",coefficients:[-1,1,0,50]},
 multipliers:[1,1,1,1],qualification:"54≤t supplies50≤t, so s=t−50 iff s−t+50=0."};
same("new final affine contradiction",Array.from({length:4},(_,i)=>affine.inequalities.reduce((v,a)=>v+a.coefficients[i],0)+affine.equation.coefficients[i]),[0,0,0,-1]);
same("time50 weakening",54-50,4);

const highJ=literal(body("certificateSource","highJ","def")),survivors=literal(body("certificateSource","survivorPairs","def"));
same("three exact high-J words",highJ,I.expected.highJ);
same("three exact correlated survivor pairs",survivors,I.expected.survivorPairs);
same("metadata exact correlated survivors",M.survivors,survivors.map(p=>({J:p[0],K:p[1]})));
same("three distinct survivor words",new Set(survivors.map(p=>key(p[1]))).size,3);
textSame("Word alias resolves to List Nat",(raw("rankProvider").match(/^abbrev Word := (.+)$/m)||[])[1]||"","List Nat");
const initialRows=literal(body("initialSource","frontierRows","def"));
sameDigest("reused initial ten exact saved rows",initialRows,initial.rows.map(r=>[r.target,r.predecessors]));
same("initial ten rows",initialRows.length,10);
textSame("initial target definition",body("initialSource","frontierTargets","def"),"frontierRows.map Prod.fst");
textSame("initial pair definition",body("initialSource","frontierPairs","def"),"frontierRows.flatMap (fun row => row.2.map (fun q => (row.1, q)))");
const initialTargets=initialRows.map(r=>r[0]),initialPairs=initialRows.flatMap(r=>r[1].map(q=>[r[0],q]));
same("initial existing pair count",initialPairs.length,50);
for(let i=0;i<highJ.length;i++){
 check("high-J "+i+" belongs to same initial target set",initialTargets.some(w=>eq(w,highJ[i])),{word:highJ[i]});
 const rows=initialRows.filter(r=>eq(r[0],highJ[i]));
 same("high-J "+i+" unique supplied row",rows.length,1);
 same("high-J "+i+" supplied predecessor count",rows[0][1].length,5);
 const remaining=rows[0][1].filter(q=>!roots.some(w=>eq(w,q)));
 same("high-J "+i+" exact remaining predecessor",remaining,[survivors[i][1]]);
}
const pairDecisions=[],excludedOccurrences=[],survivorOccurrences=[];
for(let i=0;i<initialPairs.length;i++){
 const pq=initialPairs[i],isHigh=highJ.some(w=>eq(w,pq[0])),isCut=roots.some(w=>eq(w,pq[1])),isSurvivor=survivors.some(w=>eq(w,pq));
 check("saved pair "+i+" conditional survivor coverage",!isHigh||isCut||isSurvivor,{pair:pq,isHigh,isCut,isSurvivor});
 if(isHigh){
  if(isCut)excludedOccurrences.push(pq);if(isSurvivor)survivorOccurrences.push(pq);
  check("high pair "+i+" cut and survivor disjoint",!(isCut&&isSurvivor),{pair:pq});
 }
 pairDecisions.push({index:i,pair:pq,isHigh,isCut,isSurvivor});
}
same("high-pair excluded occurrence count",excludedOccurrences.length,12);
same("high-pair surviving occurrence count",survivorOccurrences.length,3);
same("exact excluded unique set",Array.from(new Set(excludedOccurrences.map(p=>key(p[1])))).sort(),roots.map(key).sort());
same("exact survivor occurrence ordering",survivorOccurrences,survivors);
textSame("highJ_supported full2 type",sig("certificateSource","highJ_supported").source_type,
 "(p : Word) (hp : p ∈ highJ) : p ∈ FirstJSixColumnPredecessors.frontierTargets");
textSame("highJ_supported complete proof",body("certificateSource","highJ_supported"),
 "by have hc : highJ.all (fun w => decide (w ∈ FirstJSixColumnPredecessors.frontierTargets)) = true := by decide exact of_decide_eq_true ((List.all_eq_true.mp hc) p hp)");
textSame("checked_survivors full0 contract",sig("certificateSource","checked_survivors").returnType,
 "FirstJSixColumnPredecessors.frontierPairs.all (fun pq => decide (pq.1 ∈ highJ → pq.2 ∈ excludedK ∨ pq ∈ survivorPairs)) = true");
textSame("checked_survivors exact proof",body("certificateSource","checked_survivors"),"by decide");
textSame("reused predecessor full4 contract",sig("initialSource","predecessor_supported").source_type,
 "(p q : List Nat) (hp : p ∈ frontierTargets) (hq : q ∈ prefixPredecessors p) : (p, q) ∈ frontierPairs");
same("reused predecessor full4 order",sig("initialSource","predecessor_supported").names,["p","q","hp","hq"]);
textSame("surviving_predecessor full5 type",sig("certificateSource","surviving_predecessor").source_type,
 "(p q : Word) (hp : p ∈ highJ) (hq : q ∈ SevenColumn.prefixPredecessors p) (hcut : q ∉ excludedK) : (p, q) ∈ survivorPairs");
textSame("surviving_predecessor complete proof",body("certificateSource","surviving_predecessor"),
 "by have hPair := FirstJSixColumnPredecessors.predecessor_supported p q (highJ_supported p hp) hq have hChoice := of_decide_eq_true ((List.all_eq_true.mp checked_survivors) (p, q) hPair) exact (hChoice hp).resolve_left hcut");
recordCall("surviving_predecessor/highJ_supported",["p","hp"],["Word = List Nat","p ∈ highJ"]);
recordCall("surviving_predecessor/predecessor_supported",["p","q","highJ_supported p hp","hq"],
 ["Word = List Nat","Word = List Nat","p ∈ FirstJSixColumnPredecessors.frontierTargets","q ∈ SevenColumn.prefixPredecessors p"]);
const logicalCertificate=[];
for(const hp of[false,true])for(const hc of[false,true])for(const hs of[false,true]){
 const premises=hp&&(!hp||hc||hs)&&!hc;
 check("surviving disjunction elimination "+[hp,hc,hs],!premises||hs,{high_member:hp,cut_member:hc,survivor_member:hs,premises});
 logicalCertificate.push({hp,hc,hs,premises,conclusion:hs});
}
textSame("numeric high first-J full8 type",sig("certificateSource","numeric196_high_first_J_predecessor_supported").source_type,
 "(t : Nat) (ht : 54 ≤ t) (d : Nat → Nat) (L : Nat) (hd : Canonical (orbit 196 t) d L) (p : Word) (hp : p ∈ highJ) (hq : wordPrefix (columnSum d L) 6 ∈ SevenColumn.prefixPredecessors p) : (p, wordPrefix (columnSum d L) 6) ∈ survivorPairs");
textSame("numeric high first-J complete proof",body("certificateSource","numeric196_high_first_J_predecessor_supported"),
 "by exact surviving_predecessor p (wordPrefix (columnSum d L) 6) hp hq (numeric196_after54_no_excluded_K t ht d L hd)");
recordCall("numeric high first-J/surviving_predecessor",
 ["p","wordPrefix (columnSum d L) 6","hp","hq","numeric196_after54_no_excluded_K t ht d L hd"],
 ["Word","Word","p ∈ highJ","same prefix ∈ SevenColumn.prefixPredecessors p","same prefix ∉ excludedK"]);
recordCall("numeric high first-J/actual exclusion",["t","ht","d","L","hd"],
 ["Nat","54≤t","Nat→Nat","Nat","Canonical (orbit196 t) d L"]);
let auditCount=0;const namedAudit=A.replace(/^example\b/gm,()=>"theorem audit_"+auditCount++);
same("all five imported examples",auditCount,5);
same("audit sole import",Array.from(A.matchAll(/^import (.+)$/gm),m=>m[1]),[I.expected.module]);
const auditArgs=[[],[],["t","ht","d","L","hd"],["p","q","hp","hq","hcut"],["t","ht","d","L","hd","p","hp","hq"]];
for(let i=0;i<I.expected.public_names.length;i++){
 const n=I.expected.public_names[i],s=sig("certificateSource",n),a=U.signature(namedAudit,"audit_"+i);
 same("public arity "+n,s.names.length,I.expected.public_arities[i]);
 same("public full caller names "+n,s.names,auditArgs[i]);
 same("audit arity "+n,a.names.length,I.expected.public_arities[i]);
 textSame("whole imported public type "+n,s.source_type,a.source_type);
 const tail=namedAudit.slice(a.end+2),cut=tail.search(/\n(?=theorem audit_|#print\b)/),rhs=(cut>=0?tail.slice(0,cut):tail).trim();
 textSame("whole imported application "+n,rhs,n+(auditArgs[i].length?" "+auditArgs[i].join(" "):""));
 recordCall("imported "+n,auditArgs[i],s.groups);
}
same("source axiom queries",Array.from(S.matchAll(/^#print axioms (.+)$/gm),m=>m[1]),I.expected.public_names);
same("fully qualified imported axiom queries",Array.from(A.matchAll(/^#print axioms (.+)$/gm),m=>m[1]),
 I.expected.public_names.map(n=>"Direct196Nongrowth.FirstJSixColumnImmediateKCuts."+n));
same("no forbidden execution fields",
 [I.scope.builder_execution,I.scope.inverse_execution,I.scope.graph_producer_execution,I.scope.new_port_enumeration,I.scope.old_rank_proof_replay,I.scope.old_review_replay,I.scope.native,I.scope.host],[0,0,0,0,0,0,0,0]);
same("selected pair unchanged",[I.scope.source_changes,I.scope.audit_changes],[0,0]);
finding("Exact selected first256 data","The 38 certificate nodes and all 29 predecessor edges are literal selections from the first256 table and its saved graph. No second512 row or new inverse result is needed.");
finding("Correct rank tree","All keys equal the exact word code and are strictly ordered. Every predecessor is present at a lower rank, every displayed rank matches the saved finite height, and all 38 nodes are reachable from the 11 roots.");
finding("Exact source row extraction","Each row_i uses the existing nullary checked_rows and the actual frontierRows declaration. Full predecessor lists, frozen input rows, source literals, and selected node parents agree.");
finding("Complete CheckedRows proof","The expanded proposition and nested tuple match the selected RankTree.All structure, including every row_i and empty branch. No old rank proof is rerun.");
finding("Actual threshold54","The reused full12 bridge gives t−50≤r; the selected roots have rank at most3. The new full5 source proves the contradiction at t≥54 with justified Nat subtraction.");
finding("Three correlated survivors","The existing50 initial pairs contain15 high-J pair occurrences. Exactly12 occurrences are cut through11 unique words, leaving the three exact J/K pairs in survivorPairs. No cross-product weakening is introduced.");
finding("Same actual prefix","The full8 composition preserves t,d,L and the same wordPrefix. Actual canonicality, age≥54, and predecessor membership remain explicit inputs; no canonical witness is manufactured.");
finding("Complete public audit","All five public contracts, arities0/0/5/5/8, caller orders, applied imported examples, and fully qualified axiom queries agree.");
finding("Receipt reuse","Initial535, descendant8332, and bridge277 are reused at their exact source identities. Their proof computations, initial comparison, port extension, and bridge induction are not replayed.");
finding("Native and global qualifications","This is a source/data/API review. Current Long196 object compatibility and new native compilation remain unbound. This certificate alone is not a whole first-J exclusion or actual-orbit realization.");
return{
 schema:"verification387-high-first-J-successor-independent-report-v1",
 status:"PASS_SOURCE_DATA_API_RANK_SURVIVOR_ONLY_UNCOMPILED",reviewer:387,author:370,claim:I.task,
 summary:{checks:checks.length,findings:findings.length,nodes:38,edges:29,excluded_roots:11,max_rank:3,time_threshold:54,
 reused_initial_pairs:50,high_pair_occurrences:15,excluded_pair_occurrences:12,correlated_survivors:3,
 public_arities:[0,0,5,5,8],bridge_arity:12,reviewed_calls:calls.length,explicit_call_operands:calls.reduce((n,c)=>n+c.explicit_arity,0),
 new_affine_certificates:1,logical_truth_cases:8,selected_comparisons:1,failed_comparisons:0,source_changes:0,audit_changes:0,
 builder_execution:0,inverse_execution:0,graph_producer_execution:0,new_port_enumeration:0,old_rank_proof_replay:0,old_review_replay:0,native:0,host:0},
 selected:I.selected,checks,findings,calls,selected_rows:selectedRows,rank_edges:edges,
 correlated_survivors:survivors,saved_pair_decisions:pairDecisions,affine_certificate:affine,logical_certificate:logicalCertificate,
 reused_receipts:I.reused_receipts,limitations:I.limitations,authorship_disclosure:I.authorship_disclosure
};
}
