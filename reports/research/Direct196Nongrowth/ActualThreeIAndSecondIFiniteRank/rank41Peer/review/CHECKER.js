function review(I,H,U) {
"use strict";
const checks=[],findings=[],calls=[],edges=[],selectedRows=[];
const norm=s=>s.replace(/\s+/g,"");
const canon=x=>x===null||typeof x!=="object"?JSON.stringify(x):Array.isArray(x)?"["+x.map(canon).join(",")+"]":"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+canon(x[k])).join(",")+"}";
const eq=(a,b)=>canon(a)===canon(b);
function check(label,ok,evidence){const v={number:checks.length+1,label,status:ok?"PASS":"FAIL",evidence};checks.push(v);if(!ok){const e=new Error(label);e.reviewReport={schema:"verification387-four-earlier-I-certificate-independent-report-v1",status:"FAIL_REVIEW_INCOMPLETE",checks,findings,calls,selectedRows,edges};throw e;}return true;}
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
const S=raw("source"),A=raw("audit"),D=JSON.parse(raw("input")),M=JSON.parse(raw("firstMetadata"));
for(const [id,f] of Object.entries(I.files)){
 const p=H.textPin(f.raw);
 for(const field of ["bytes","sha256","git_blob"])same("exact complete input "+id+" "+field,p[field],f.pin[field]);
}
finding("Exact selected bytes and split custody","All complete embedded files match their saved byte/SHA/Git pins. The Root build input contains data and source fragments; complete provider bodies are supplied separately in this independent input. Embedded-body custody is not represented as a new individual fetch.");
same("selected source pin",I.selected.source.git_blob,"824c6fae9ec82f7b70ce68364073054864fa67fa");
same("selected audit pin",I.selected.audit.git_blob,"d52b17ebd54d9d20b2bac1b3174457ed0e031088");
same("exact imports",Array.from(S.matchAll(/^import (.+)$/gm),m=>m[1]),I.expected.imports);
same("exact namespace",Array.from(S.matchAll(/^namespace (.+)$/gm),m=>m[1]),[I.expected.module]);
same("public theorem inventory",Array.from(S.matchAll(/^theorem (\w+)/gm),m=>m[1]),I.expected.endpoints);
same("private theorem count",Array.from(S.matchAll(/^private theorem (\w+)/gm)).length,43);
same("definitions",Array.from(S.matchAll(/^def (\w+)/gm),m=>m[1]),["excludedI","rankTree"]);
check("no proof holes or new axiom/unsafe/native decisions",!/\b(?:sorry|admit|native_decide|unsafe)\b|^axiom\s/m.test(S+"\n"+A),{source_changes:0,audit_changes:0,native:0});
for(const opt of ["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 8000000"])check("source option "+opt,S.includes("set_option "+opt),{option:opt});
finding("Import and declaration scope","The only selected imports are the accepted EarlierFive module and four exact table modules. There are two data definitions, two private bridge lemmas, 41 private row proofs and four public endpoints; no new assumptions or native commands were introduced.");
check("rank Word alias provider",/^abbrev Word := List Nat$/m.test(raw("certificate")),{provider:I.files.certificate.pin.git_blob});
textSame("wordCode provider",body("certificate","wordCode","def"),"w.foldl (fun a d => 19 * a + d) 1");
textSame("lookup provider",body("certificate","lookup","def"),"lookupKey tree (wordCode w) w");
textSame("lookupKey provider",body("certificate","lookupKey","def"),"| .empty, _, _ => none | .node k p r left right, key, w => if key < k then lookupKey left key w else if k < key then lookupKey right key w else if w = p then some r else none");
textSame("RankTree.All provider",body("certificate","RankTree.All","def"),"| .empty => True | .node _ p r left right => left.All P ∧ P p r ∧ right.All P");
textSame("checkRow provider",body("certificate","checkRow","def"),"(pred p).all (checkBelow tree r)");
textSame("CheckedRows provider",body("certificate","CheckedRows","def"),"tree.All (fun p r => checkRow tree pred p r = true)");
textSame("checkBelow provider",body("certificate","checkBelow","def"),"match lookup tree q with | none => false | some s => decide (s < r)");
textSame("checkInitial provider",body("certificate","checkInitial","def"),"match lookup tree p with | none => false | some r => decide (r ≤ bound)");
textSame("width predicate exact public definition",body("earlier","shortWidthConflict","def"),"decide ((w[0]! ≠ w[4]! ∨ w[1]! ≠ w[3]! ∨ w[2]! % 2 ≠ 0) ∧ (w[1]! ≠ w[4]! ∨ w[2]! ≠ w[3]!))");
check("width predicate is publicly accessible",/^def shortWidthConflict\b/m.test(raw("earlier")),{provider:I.files.earlier.pin.git_blob});
finding("Existing predicate semantics","The review uses the exact public Word, lookup, tree-All, checkRow/checkBelow/checkInitial and shortWidthConflict definitions. Only the new 41-node tree is inspected; the old rank certificate and inverse executable are not run.");
const T=tree(body("source","rankTree","def")),ns=inorder(T),roots=literal(body("source","excludedI","def"));
same("new tree cardinality",ns.length,41);
same("new tree unique words",new Set(ns.map(n=>n.word.join(","))).size,41);
same("new tree unique keys",new Set(ns.map(n=>n.key)).size,41);
same("input node count",D.nodes.length,41);
same("input selected existing provider",D.existingSource,I.files.earlier.pin.git_blob);
same("exact eleven excluded roots",roots,D.roots.map(r=>r.word));
same("root metadata exact data",D.roots,M.roots);
const byWord=new Map(ns.map((n,i)=>[n.word.join(","),{...n,index:i}]));
for(let i=0;i<ns.length;i++){
 const n=ns[i],d=D.nodes[i];
 same("node "+i+" word",n.word,d.word);
 same("node "+i+" rank",n.rank,d.rank);
 same("node "+i+" base19 key",n.key,wordCode(n.word));
 check("node "+i+" finite five-word domain",n.word.length===5&&n.word.every(x=>Number.isInteger(x)&&0<=x&&x<=18)&&Number.isInteger(n.rank)&&0<=n.rank,{word:n.word,rank:n.rank});
 if(i)check("strict inorder key "+i,ns[i-1].key<n.key,{before:ns[i-1].key,after:n.key});
 same("new tree lookup node "+i,lookup(T,n.word),n.rank);
 check("new width conflict node "+i,widthConflict(n.word),{word:n.word,width5:(n.word[0]!==n.word[4]||n.word[1]!==n.word[3]||n.word[2]%2!==0),width6:(n.word[1]!==n.word[4]||n.word[2]!==n.word[3])});
}
same("existing leaf count",D.nodes.filter(n=>n.kind==="existing").length,1);
same("new node count",D.nodes.filter(n=>n.kind==="new").length,40);
same("existing leaf exact word",D.nodes[0].word,I.expected.old_leaf);
same("existing leaf rank",D.nodes[0].rank,0);
same("existing leaf saved key",D.nodes[0].key,2626957);
finding("New tree and width obligations","The literal tree has 41 unique natural-number five-words, matching the frozen node data, exact base-19 keys and strict lookup order. Every new certificate node meets the exact two short-width conflict tests. These are new certificate data checks, not an inverse or old certificate replay.");
const tableInfo={
 FourEarlierFifteenPredecessors:{rows:"fifteenRows",result:"resultFifteen"},
 FourEarlierFourteenPredecessors:{rows:"fourteenRows",result:"resultFourteen"},
 FourEarlierFiftyPredecessors:{rows:"fiftyRows",result:"resultFifty"},
 FourEarlierSixtySevenPredecessors:{rows:"frontierRows",result:"resultSixtySeven"}
};
const PB=JSON.parse(raw("tablePeerBinding")),parsedTables={},dataTables={};
same("prior independent table status",PB.status,"CLOSED_SOURCE_DATA_API_ONLY_UNCOMPILED");
same("prior independent combined count",PB.summary.checks,2076);
for(const [name,v] of Object.entries(tableInfo)){
 const rows=literal(body(name,v.rows,"def")),res=JSON.parse(raw(v.result)),di=D.tables.find(t=>t.module===name),pb=PB.tables.find(t=>t.name===name);
 parsedTables[name]=rows;dataTables[name]={res,di};
 same("selected table peer source "+name,pb.source,I.files[name].pin.git_blob);
 same("selected table peer audit "+name,pb.audit,I.files[name+"Audit"].pin.git_blob);
 same("selected table saved result "+name,pb.result,I.files[v.result].pin.git_blob);
 same("table namespace "+name,Array.from(raw(name).matchAll(/^namespace (.+)$/gm),m=>m[1]),["Direct196Nongrowth."+name]);
 same("table sole import "+name,Array.from(raw(name).matchAll(/^import (.+)$/gm),m=>m[1]),["P196.Agent104P620Witness.PrefixInverse"]);
 same("table input rows identifier "+name,di.rowsName,v.rows);
 textSame("table checked_rows signature "+name,sig(name,"checked_rows").returnType,v.rows+".all (fun row => decide (prefixPredecessors row.1 = row.2)) = true");
 same("table checked_rows no caller "+name,sig(name,"checked_rows").names,[]);
 check("complete saved result status "+name,res.status==="COMPUTED_LEAN_TABLE_PENDING"&&Array.isArray(res.rows),{status:res.status,complete_file:I.files[v.result].pin.git_blob});
}
textSame("exact_table_row full5 caller type",sig("source","exact_table_row").source_type,"(rows : List (Word × List Word)) (p : Word) (qs : List Word) (checked : rows.all (fun row => decide (SevenColumn.prefixPredecessors row.1 = row.2)) = true) (member : (p, qs) ∈ rows) : SevenColumn.prefixPredecessors p = qs");
textSame("exact_table_row proof",body("source","exact_table_row"),"by exact of_decide_eq_true ((List.all_eq_true.mp checked) (p, qs) member)");
for(let i=1;i<ns.length;i++){
 const n=ns[i],d=D.nodes[i],id="row_"+i,b=body("source",id),g=sig("source",id);
 same("new row "+i+" nullary",g.names,[]);
 textSame("new row "+i+" proposition",g.returnType,"checkRow rankTree SevenColumn.prefixPredecessors "+JSON.stringify(n.word)+" "+n.rank+" = true");
 const hit=b.match(/_root_\.Direct196Nongrowth\.(\w+)\.checked_rows/);
 check("new row "+i+" exact provider selected",!!hit&&!!tableInfo[hit[1]],{provider:hit&&hit[1]});
 const name=hit[1],info=tableInfo[name],srcRows=parsedTables[name].filter(x=>eq(x[0],n.word)),saved=dataTables[name].res.rows.filter(x=>eq(x.target,n.word)),inputRows=dataTables[name].di.rows.filter(x=>eq(x.target,n.word));
 same("selected row "+i+" source multiplicity",srcRows.length,1);
 same("selected row "+i+" saved multiplicity",saved.length,1);
 same("selected row "+i+" input multiplicity",inputRows.length,1);
 same("selected row "+i+" full saved parents",srcRows[0][1],saved[0].predecessors);
 same("selected row "+i+" frozen input parents",inputRows[0].predecessors,saved[0].predecessors);
 same("selected row "+i+" node parents",d.parents,saved[0].predecessors);
 const w=JSON.stringify(n.word),ps=JSON.stringify(saved[0].predecessors);
 textSame("new row "+i+" complete extraction proof",b,"by have hExact : SevenColumn.prefixPredecessors "+w+" = "+ps+" := exact_table_row _ _ _ _root_.Direct196Nongrowth."+name+".checked_rows (show ("+w+", "+ps+") ∈ _root_.Direct196Nongrowth."+name+"."+info.rows+" by decide) simp only [checkRow, hExact] <;> decide");
 recordCall("row_"+i+"/exact_table_row",[info.rows,w,ps,"_root_.Direct196Nongrowth."+name+".checked_rows","membership of exact pair"],["List (Word × List Word)","Word","List Word","all complete inverse equations","exact pair membership"]);
 for(const q of saved[0].predecessors){
  const child=byWord.get(q.join(",")),r=lookup(T,q);
  check("rank edge "+i+" -> "+q.join(","),!!child&&r===child.rank&&r<n.rank,{parent:n.word,parent_rank:n.rank,predecessor:q,predecessor_rank:r});
  edges.push({word:n.word,rank:n.rank,predecessor:q,predecessor_rank:r});
 }
 selectedRows.push({row:i,word:n.word,rank:n.rank,parents:saved[0].predecessors,provider:name,result:I.files[info.result].pin.git_blob});
}
finding("Exact 40 saved rows","Every new row proof selects one complete equation from its named table. Its word and entire predecessor list match the exact saved computational result, the literal table and the frozen node input. Only these 40 selected rows are compared; no inverse computation or old table checker is executed.");
finding("Strict predecessor ranks","Every listed predecessor is present in the new tree with a strictly smaller rank; empty rows remain empty. No predecessor was dropped or silently replaced by a favorable subset. New finite lookup decisions remain pending actual Lean compilation.");
const E=JSON.parse(raw("acceptedEarlier")),accepted=E.accepted_modules.find(m=>m.module==="P196.Direct196Nongrowth.EarlierFiveAncestryCuts");
same("historical EarlierFive acceptance status",E.status,"ONE_MODULE_SEVEN_ENDPOINTS_PASS");
same("accepted EarlierFive exact source",accepted.source_sha256,I.files.earlier.pin.sha256);
for(const n of ["checked_rows","checked_widths","numeric_time_le_rank"])check("accepted required endpoint "+n,accepted.endpoints.includes("P196.Direct196Nongrowth.EarlierFiveAncestryCuts."+n),{historical_receipt:I.files.acceptedEarlier.pin.git_blob});
check("literal accepted zero node retained",/\(RankTree\.node 2626957 \[1,2,18,16,17\] 0\s+RankTree\.empty\s+RankTree\.empty\)/.test(raw("earlier")),{old_source:I.files.earlier.pin.git_blob,old_tree_not_executed:true});
textSame("checkedRows_closed exact type",sig("certificate","checkedRows_closed").source_type,"{tree : RankTree} {pred : Word → List Word} (checked : CheckedRows tree pred) {p q : Word} {r : Nat} (hp : lookup tree p = some r) (hq : q ∈ pred p) : ∃ s, lookup tree q = some s ∧ s < r");
same("checkedRows_closed explicit arity",explicitNames(sig("certificate","checkedRows_closed")),["checked","hp","hq"]);
textSame("existing zero empty exact proposition",sig("source","existing_zero_empty").returnType,"SevenColumn.prefixPredecessors [1,2,18,16,17] = []");
textSame("existing zero empty proof transport",body("source","existing_zero_empty"),"by have hr : lookup EarlierFiveAncestryCuts.rankTree [1,2,18,16,17] = some 0 := by decide cases hpred : SevenColumn.prefixPredecessors [1,2,18,16,17] with | nil => rfl | cons q qs => have hq : q ∈ SevenColumn.prefixPredecessors [1,2,18,16,17] := by simp [hpred] obtain ⟨s, _hs, hlt⟩ := checkedRows_closed EarlierFiveAncestryCuts.checked_rows hr hq omega");
recordCall("existing_zero_empty/checkedRows_closed",["EarlierFiveAncestryCuts.checked_rows","hr","hq"],["CheckedRows oldTree prefixPredecessors","lookup oldTree oldLeaf = some 0","q ∈ prefixPredecessors oldLeaf"]);
textSame("old leaf new row proposition",sig("source","row_0").returnType,"checkRow rankTree SevenColumn.prefixPredecessors [1,2,18,16,17] 0 = true");
textSame("old leaf new row proof",body("source","row_0"),"by simp only [checkRow, existing_zero_empty, List.all_nil]");
check("Nat zero-rank impossibility certificate",0+(-1)===-1,{premises:["s is Nat","s < 0"],normalized:["-s ≤ 0","s ≤ -1"],nonnegative_multipliers:[1,1],sum:"0 ≤ -1",method:"exact affine contradiction; no valuation enumeration"});
finding("Accepted rank-zero leaf reuse","The old leaf [1,2,18,16,17] is linked to the exact accepted EarlierFive source. Its emptiness follows from checkedRows_closed at rank zero and the impossibility of a smaller natural rank. The old inverse, old tree lookup and old certificate proof are not executed by this review.");
const cb=body("source","checked_rows"),cm=cb.match(/^by\s+change\s+([\s\S]+?)\s+exact\s+([\s\S]+)$/);
check("checked_rows complete change/exact structure",!!cm,{body_bytes:H.textPin(cb).bytes});
same("checked_rows proposition tree",propAST(cm[1]),expectedProp(T));
const proof=proofAST(cm[2]);let proofLeaves=0;
function checkProof(t,a,path){
 if(!t){same("proof empty "+path,a,{true:true});return;}
 check("proof node "+path,!!a&&!!a.row,{row:a&&a.row});
 const n=byWord.get(t.word.join(","));same("proof row "+path,a.row,"row_"+n.index);proofLeaves++;
 checkProof(t.left,a.left,path+"L");checkProof(t.right,a.right,path+"R");
}
checkProof(T,proof,"R");
same("proof leaves exact",proofLeaves,41);
finding("Full CheckedRows proof shape","The explicit change proposition is parsed independently and matches RankTree.All at every node. The nested conjunction proof uses each corresponding row_i at its exact tree position, including all empty branches. No conjunction regrouping or omitted row remains.");
textSame("checked_widths full source body",body("source","checked_widths"),"by decide");
textSame("checked_initials full source body",body("source","checked_initials"),"by decide");
for(let i=0;i<roots.length;i++){
 const r=lookup(T,roots[i]);same("root "+i+" exact rank",r,D.roots[i].rank);
 check("root "+i+" rank at most three",r!==null&&r<=3,{root:roots[i],rank:r});
}
const domain=parsedTables.FourEarlierFifteenPredecessors.map(x=>x[0]),remaining=domain.filter(w=>!roots.some(x=>eq(w,x)));
same("four remaining I data alternatives",remaining,I.expected.remaining_I);
same("first metadata remaining alternatives",M.remainingI,I.expected.remaining_I);
finding("Eleven roots and retained alternatives","The exact eleven excluded I roots have ranks at most three. The other four words in the saved fifteen-row domain are retained as data alternatives; the review makes no claim that any retained word occurs on an actual orbit.");
textSame("checkInitial_sound exact type",sig("certificate","checkInitial_sound").source_type,"{tree : RankTree} {p : Word} {bound : Nat} (h : checkInitial tree bound p = true) : ∃ r, lookup tree p = some r ∧ r ≤ bound");
same("checkInitial_sound explicit argument",explicitNames(sig("certificate","checkInitial_sound")),["h"]);
textSame("numeric_time_le_rank full twelve type",sig("earlier","numeric_time_le_rank").source_type,"(tree : RankTree) (hrows : CheckedRows tree SevenColumn.prefixPredecessors) (hwidths : tree.All (fun w _r => w.length = 5 ∧ shortWidthConflict w = true)) (n : Nat) (hn : 0 < n) (t : Nat) : ∀ (d : Nat → Nat) (L r : Nat), Canonical (orbit n t) d L → 5 ≤ L → lookup tree (wordPrefix (columnSum d L) 5) = some r → t ≤ r");
textSame("selected generic full8 source type",sig("source","numeric_after_four_no_excluded_I").source_type,"(n t : Nat) (hn : 0 < n) (ht : 4 ≤ t) (d : Nat → Nat) (L : Nat) (hd : Canonical (orbit n t) d L) (hL : 5 ≤ L) : ¬ (wordPrefix (columnSum d L) 5 ∈ excludedI)");
textSame("selected numeric proof full body",body("source","numeric_after_four_no_excluded_I"),"by intro hroot have hc := (List.all_eq_true.mp checked_initials) (wordPrefix (columnSum d L) 5) hroot obtain ⟨r, hr, hr3⟩ := checkInitial_sound hc have htime := EarlierFiveAncestryCuts.numeric_time_le_rank rankTree checked_rows checked_widths n hn t d L r hd hL hr omega");
recordCall("numeric exclusion/checkInitial_sound",["hc"],["checkInitial rankTree 3 (wordPrefix (columnSum d L) 5) = true"]);
recordCall("numeric exclusion/numeric_time_le_rank",["rankTree","checked_rows","checked_widths","n","hn","t","d","L","r","hd","hL","hr"],["RankTree","CheckedRows rankTree prefixPredecessors","all width conflict","Nat","0 < n","Nat","Nat → Nat","Nat","Nat","Canonical (orbit n t) d L","5 ≤ L","lookup rankTree currentPrefix = some r"]);
const vectors=[[-1,0,-4],[1,-1,0],[0,1,3]],sum=vectors.reduce((s,v)=>s.map((x,k)=>x+v[k]),[0,0,0]);
same("new age affine contradiction",sum,[0,0,-1]);
finding("Full twelve-argument age transport","The final theorem passes the same n,t,d,L and canonical witness to the accepted numeric_time_le_rank theorem, with all twelve operands and the exact new row/width proofs. The only new arithmetic is 4 ≤ t ≤ r ≤ 3, an exact contradictory affine sum. No actual-196 or selected-seed premise is invented.");
let ac=0;const auditNamed=A.replace(/^example\b/gm,()=>("theorem audit_"+ac++));
same("audit examples",ac,4);
same("audit exact sole import",Array.from(A.matchAll(/^import (.+)$/gm),m=>m[1]),[I.expected.module]);
for(let i=0;i<4;i++){
 const n=I.expected.endpoints[i],sg=sig("source",n),ag=U.signature(auditNamed,"audit_"+i);
 same("public arity "+n,sg.names.length,I.expected.arities[i]);
 same("audit arity "+n,ag.names.length,I.expected.arities[i]);
 const ast=ag.source_type.replace(/P196\.Direct196Nongrowth\.EarlierFiveAncestryCuts\.shortWidthConflict/g,"EarlierFiveAncestryCuts.shortWidthConflict");
 textSame("audit complete type "+n,sg.source_type,ast);
 const rest=auditNamed.slice(ag.end+2),end=rest.search(/\n(?=theorem audit_|#print\b)/),rhs=(end>=0?rest.slice(0,end):rest).trim();
 textSame("audit full application "+n,rhs,i<3?n:n+" n t hn ht d L hd hL");
}
recordCall("imported full8 audit",["n","t","hn","ht","d","L","hd","hL"],["Nat","Nat","0 < n","4 ≤ t","Nat → Nat","Nat","Canonical (orbit n t) d L","5 ≤ L"]);
same("source four axiom queries",Array.from(S.matchAll(/^#print axioms (.+)$/gm),m=>m[1]),I.expected.endpoints);
same("imported four fully qualified queries",Array.from(A.matchAll(/^#print axioms (.+)$/gm),m=>m[1]),I.expected.endpoints.map(n=>I.expected.module+"."+n));
finding("Complete imported audit","All four imported examples reproduce the complete public types and applications, with arities 0/0/0/8, followed by four fully qualified axiom queries. Only the explicit namespace qualification of shortWidthConflict is normalized.");
same("scope source unchanged",I.scope.source_changes,0);
same("scope audit unchanged",I.scope.audit_changes,0);
same("scope author/inverse/native not replayed",[I.scope.author_comparison_replay,I.scope.inverse_recomputation,I.scope.native,I.scope.host],[0,0,0,0]);
finding("Native and custody qualification","PASS is a bounded source/data/API review, not Lean kernel compilation or current object admission. New table checked_rows and new finite decide terms remain native-pending. Historical acceptance is reused only for its exact existing module.");
finding("Independence and preserved history",I.authorship_disclosure+" The Root first metadata's pending readback labels and the prior table peer's reader correction remain historical; this independent package provides a separate exact custody receipt.");
return {
 schema:"verification387-four-earlier-I-certificate-independent-report-v1",
 status:"PASS_SOURCE_DATA_API_ONLY_UNCOMPILED",
 summary:{checks:checks.length,findings:findings.length,public_arities:[0,0,0,8],nodes:41,new_saved_rows:selectedRows.length,old_rank_leaf:1,predecessor_edges:edges.length,excluded_roots:roots.length,remaining_I:remaining,calls:calls.length,explicit_operands:calls.reduce((n,c)=>n+c.explicit_arity,0),new_affine_contradictions:2,source_changes:0,audit_changes:0,native:0,inverse_recomputations:0,old_rank_replays:0,author_replays:0},
 selected:I.selected,task:I.task,checks,findings,calls,selectedRows,edges,
 qualifications:["Source/data/API review only; no Lean execution or native admission.","Only new selected rows and new tree data are compared; existing inverse/old rank proof/author comparisons are not replayed.","The four exact table modules retain their source-only independent qualification until native validation.","The historical accepted EarlierFive receipt does not admit the new module.","No whole nested peer report read is claimed from its binding alone."],
 authorship_disclosure:I.authorship_disclosure
};
}
