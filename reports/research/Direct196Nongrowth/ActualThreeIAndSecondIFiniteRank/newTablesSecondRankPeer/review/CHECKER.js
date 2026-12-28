function review(I,H,U) {
"use strict";
const checks=[],findings=[],calls=[],edges=[],selectedRows=[];
const norm=s=>s.replace(/\s+/g,"");
const canon=x=>x===null||typeof x!=="object"?JSON.stringify(x):Array.isArray(x)?"["+x.map(canon).join(",")+"]":"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+canon(x[k])).join(",")+"}";
const eq=(a,b)=>canon(a)===canon(b);
function check(label,ok,evidence){const v={number:checks.length+1,label,status:ok?"PASS":"FAIL",evidence};checks.push(v);if(!ok){const e=new Error(label);e.reviewReport={schema:"verification387-second-I-three-module-independent-report-v1",status:"FAIL_REVIEW_INCOMPLETE",checks,findings,calls,selectedRows,edges};throw e;}return true;}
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

function reviewTable(sourceId,auditId,resultId,module,allowed,expectedRows,expectedParents) {
 const source=raw(sourceId),audit=raw(auditId),res=JSON.parse(raw(resultId)),rows=literal(body(sourceId,"frontierRows","def"));
 same(module+" import",Array.from(source.matchAll(/^import (.+)$/gm),m=>m[1]),["P196.Agent104P620Witness.PrefixInverse"]);
 same(module+" namespace",Array.from(source.matchAll(/^namespace (.+)$/gm),m=>m[1]),["Direct196Nongrowth."+module]);
 same(module+" public theorem inventory",Array.from(source.matchAll(/^theorem (\w+)/gm),m=>m[1]),["checked_rows","predecessor_supported","parent_outer_allowed"]);
 same(module+" source row count",rows.length,expectedRows);
 same(module+" result row count",res.rows.length,expectedRows);
 same(module+" target uniqueness",new Set(rows.map(r=>r[0].join(","))).size,expectedRows);
 same(module+" parent entries",rows.reduce((n,r)=>n+r[1].length,0),expectedParents);
 same(module+" saved count targets",res.counts.targets,expectedRows);
 same(module+" saved count parents",res.counts.parentEntries,expectedParents);
 same(module+" saved status",res.status,"COMPUTED_LEAN_TABLE_PENDING");
 for(let i=0;i<rows.length;i++){
  const [w,ps]=rows[i],saved=res.rows[i];
  same(module+" row "+i+" exact target",w,saved.target);
  same(module+" row "+i+" complete parents",ps,saved.predecessors);
  check(module+" row "+i+" finite target",w.length===5&&w.every(n=>Number.isInteger(n)&&n>=0&&n<=18),{word:w});
  for(let j=0;j<ps.length;j++){
   check(module+" row "+i+" predecessor "+j+" finite",ps[j].length===5&&ps[j].every(n=>Number.isInteger(n)&&n>=0&&n<=18),{word:ps[j]});
   check(module+" row "+i+" predecessor "+j+" allowed outer",allowed.includes(ps[j][0]),{word:ps[j],allowed});
  }
 }
 if(expectedParents===0) {
  same(module+" exact four empty frontier targets",rows.map(r=>r[0]),[[1,18,7,9,8],[1,18,8,11,14],[1,18,8,11,16],[1,18,8,11,18]]);
  check(module+" all saved parent lists empty",rows.every(r=>r[1].length===0),{no_predecessor_witness_assumed:true});
 }
 textSame(module+" target definition",body(sourceId,"frontierTargets","def"),"frontierRows.map Prod.fst");
 textSame(module+" pair definition",body(sourceId,"frontierPairs","def"),"frontierRows.flatMap (fun row => row.2.map (fun q => (row.1, q)))");
 textSame(module+" checked_rows type",sig(sourceId,"checked_rows").returnType,"frontierRows.all (fun row => decide (prefixPredecessors row.1 = row.2)) = true");
 textSame(module+" checked_rows body",body(sourceId,"checked_rows"),"by decide");
 textSame(module+" full4 membership type",sig(sourceId,"predecessor_supported").source_type,"(p q : List Nat) (hp : p ∈ frontierTargets) (hq : q ∈ prefixPredecessors p) : (p, q) ∈ frontierPairs");
 textSame(module+" membership proof literal reuse",body(sourceId,"predecessor_supported"),body("oldSixtySeven","predecessor_supported"));
 textSame(module+" outer check type",sig(sourceId,"checked_parent_outer").returnType,"frontierPairs.all (fun pq => decide (pq.2.headD 0 ∈ "+JSON.stringify(allowed)+")) = true");
 textSame(module+" outer check body",body(sourceId,"checked_parent_outer"),"by decide");
 textSame(module+" full4 outer type",sig(sourceId,"parent_outer_allowed").source_type,"(p q : List Nat) (hp : p ∈ frontierTargets) (hq : q ∈ prefixPredecessors p) : q.headD 0 ∈ "+JSON.stringify(allowed));
 textSame(module+" outer proof",body(sourceId,"parent_outer_allowed"),"by have hPair := predecessor_supported p q hp hq exact of_decide_eq_true ((List.all_eq_true.mp checked_parent_outer) (p, q) hPair)");
 recordCall(module+"/parent_outer_allowed -> predecessor_supported",["p","q","hp","hq"],["List Nat","List Nat","p ∈ frontierTargets","q ∈ prefixPredecessors p"]);
 let count=0;const named=audit.replace(/^example\b/gm,()=>"theorem audit_"+count++);
 same(module+" full imported examples",count,3);
 same(module+" audit sole import",Array.from(audit.matchAll(/^import (.+)$/gm),m=>m[1]),["P196.Direct196Nongrowth."+module]);
 const names=["checked_rows","predecessor_supported","parent_outer_allowed"],arities=[0,4,4];
 for(let j=0;j<3;j++){
  const s=sig(sourceId,names[j]),a=U.signature(named,"audit_"+j);
  same(module+" public arity "+names[j],s.names.length,arities[j]);
  same(module+" imported arity "+names[j],a.names.length,arities[j]);
  textSame(module+" full imported type "+names[j],s.source_type,a.source_type);
  const rest=named.slice(a.end+2),n=rest.search(/\n(?=theorem audit_|#print\b)/),rhs=(n>=0?rest.slice(0,n):rest).trim();
  textSame(module+" imported full application "+names[j],rhs,names[j]+(j?" p q hp hq":""));
  if(j)recordCall(module+"/imported "+names[j],["p","q","hp","hq"],["List Nat","List Nat","p ∈ frontierTargets","q ∈ prefixPredecessors p"]);
 }
 same(module+" imported axiom queries",Array.from(audit.matchAll(/^#print axioms (.+)$/gm),m=>m[1]),names.map(n=>"Direct196Nongrowth."+module+"."+n));
 check(module+" no holes or native commands",!/\b(?:sorry|admit|native_decide|unsafe)\b|^axiom\s/m.test(source+"\n"+audit),{native:0});
 return {rows,result:res};
}

const S=raw("source"),A=raw("audit"),D=JSON.parse(raw("input")),D0=JSON.parse(raw("inputR0")),M=JSON.parse(raw("repairMetadata")),delta=JSON.parse(raw("repairDelta"));
for(const [id,f] of Object.entries(I.files)){
 const pin=H.textPin(f.raw);for(const k of ["bytes","sha256","git_blob"])same("exact input "+id+" "+k,pin[k],f.pin[k]);
}
same("selected certificate source",I.selected.certificate.source.git_blob,"3abf33756097360b7550dd334108ceb28c53fd87");
same("selected certificate audit",I.selected.certificate.audit.git_blob,"91defa6b083227531c269c7bcf1a2b92b6a85e27");
const priorCertificate=JSON.parse(raw("previousCertificateBinding")),priorTables=JSON.parse(raw("previousTableBinding"));
same("reused prior certificate count",priorCertificate.summary.checks,1074);
same("reused prior table count",priorTables.summary.checks,2076);
check("distinct selected certificate scope",priorCertificate.selected.source.git_blob!==I.selected.certificate.source.git_blob,{no_credit_transfer:true});
finding("Exact inputs and scope","The two new tables and selected corrected certificate are reviewed as three distinct source modules. Prior1074 and2076 are referenced as exact provider/pattern authorities; neither prior checker nor its mathematical work is replayed.");
let forward=raw("sourceR0"),inverse=S,totalChanges=0;
const replacements=[
 ["FourEarlierFifteenPredecessors.frontierRows","FourEarlierFifteenPredecessors.fifteenRows",1],
 ["FourEarlierFourteenPredecessors.frontierRows","FourEarlierFourteenPredecessors.fourteenRows",1],
 ["FourEarlierFiftyPredecessors.frontierRows","FourEarlierFiftyPredecessors.fiftyRows",5]
];
for(const [before,after,n] of replacements){
 same("source correction old selector count "+before,forward.split(before).length-1,n);
 same("source correction new selector count "+after,S.split(after).length-1,n);
 forward=forward.split(before).join(after);inverse=inverse.split(after).join(before);totalChanges+=n;
}
same("exact whole source forward",H.textPin(forward),H.textPin(S));
same("exact whole source inverse",H.textPin(inverse),H.textPin(raw("sourceR0")));
same("seven selector corrections only",totalChanges,7);
same("recorded source correction finding",delta.finding,I.files.sourceFinding.pin.git_blob);
same("recorded source inverse",delta.exactInversePass,true);
same("original source pin in delta",delta.originalSource,I.files.sourceR0.pin.git_blob);
same("unchanged audit pin in delta",delta.unchangedAudit,I.files.audit.pin.git_blob);
const dCompare=JSON.parse(JSON.stringify(D));delete dCompare.sourceOnlyCorrection;dCompare.status=D0.status;
const correctedOriginal=JSON.parse(JSON.stringify(D0));
for(const t of correctedOriginal.tables){if(t.module==="FourEarlierFifteenPredecessors")t.rowsName="fifteenRows";if(t.module==="FourEarlierFourteenPredecessors")t.rowsName="fourteenRows";if(t.module==="FourEarlierFiftyPredecessors")t.rowsName="fiftyRows";}
same("corrected input data only three row-name fields",dCompare,correctedOriginal);
same("source correction input original",D.sourceOnlyCorrection.originalInput,I.files.inputR0.pin.git_blob);
same("source correction input no builder rerun",D.sourceOnlyCorrection.builderReexecuted,false);
same("source correction metadata no builder rerun",M.builderReexecutions,0);
for(const n of I.expected.endpoints)textSame("preserved public type "+n,sig("source",n).source_type,sig("sourceR0",n).source_type);
finding("Preserved static source defect and exact repair","R0 had seven nonexistent frontierRows selections in the Fifteen/Fourteen/Fifty providers. Root's selected source changes only those selectors, with a byte-exact whole inverse. Three saved input row-name fields and explicit correction metadata are updated; public types, audit, nodes, ranks and predecessor data remain literal. This was found before any comparison, not by native execution.");
const table61=reviewTable("sixtyOneSource","sixtyOneAudit","sixtyOneResult","FourEarlierSixtyOnePredecessors",[1,2,8,9,11],61,93);
finding("New61-row table","All61 ordered target rows and all93 predecessor entries exactly match the saved result. Each allowed parent outer coefficient is in the displayed set1/2/8/9/11. The full0/4/4 interfaces, membership proof reuse and imported audit are checked; no inverse is recomputed.");
const focused=reviewTable("fourEmptySource","fourEmptyAudit","fourEmptyResult","FourEarlierSecondIFocusedPredecessors",[],4,0);
finding("Four exact empty rows","The new focused module retains precisely the four saved empty inverse rows. Its outer-membership conclusion in the empty list is conditional on a purported predecessor; no actual predecessor or orbit witness is asserted.");
same("certificate imports",Array.from(S.matchAll(/^import (.+)$/gm),m=>m[1]),I.expected.imports);
same("certificate namespace",Array.from(S.matchAll(/^namespace (.+)$/gm),m=>m[1]),[I.expected.module]);
same("certificate public inventory",Array.from(S.matchAll(/^theorem (\w+)/gm),m=>m[1]),I.expected.endpoints);
same("certificate private count",Array.from(S.matchAll(/^private theorem (\w+)/gm)).length,21);
same("certificate data definitions",Array.from(S.matchAll(/^def (\w+)/gm),m=>m[1]),["excludedI","rankTree"]);
check("no old rank-leaf helper",!S.includes("existing_zero_empty")&&!S.includes("checkedRows_closed"),{old_rank_leaves:0});
same("input existingSource is null",D.existingSource,null);
same("input generic rank provider",D.genericProvider,I.files.earlier.pin.git_blob);
same("metadata no old rank leaf",M.oldRankLeaves,0);
check("certificate no holes or native commands",!/\b(?:sorry|admit|native_decide|unsafe)\b|^axiom\s/m.test(S+"\n"+A),{native:0});
const treeValue=tree(body("source","rankTree","def")),ns=inorder(treeValue),rootWords=literal(body("source","excludedI","def"));
same("exact singleton root",rootWords,[I.expected.root]);
same("exact source node count",ns.length,20);
same("exact input node count",D.nodes.length,20);
same("new-only input nodes",D.nodes.every(n=>n.kind==="new"&&n.existing===false),true);
same("unique node words",new Set(ns.map(n=>n.word.join(","))).size,20);
same("unique node keys",new Set(ns.map(n=>n.key)).size,20);
const nodeMap=new Map(ns.map((n,i)=>[n.word.join(","),{...n,index:i}]));
for(let i=0;i<ns.length;i++){
 const n=ns[i],d=D.nodes[i];
 same("new node "+i+" word",n.word,d.word);same("new node "+i+" rank",n.rank,d.rank);
 same("new node "+i+" code",n.key,wordCode(n.word));same("new node "+i+" input key",n.key,d.key);
 check("node "+i+" natural finite domain",n.word.length===5&&n.word.every(v=>Number.isInteger(v)&&v>=0&&v<=18)&&Number.isInteger(n.rank)&&n.rank>=0,{word:n.word,rank:n.rank});
 if(i)check("node "+i+" strict order",ns[i-1].key<n.key,{previous:ns[i-1].key,current:n.key});
 same("node "+i+" exact lookup",lookup(treeValue,n.word),n.rank);
 check("node "+i+" exact width conflicts",widthConflict(n.word),{word:n.word,definition_provider:I.files.earlier.pin.git_blob});
}
same("root exact rank5",lookup(treeValue,I.expected.root),5);
finding("New20-node rank tree","The focused tree contains20 unique new certificate nodes and no accepted old rank leaf. The literal keys, ordering, node data and lookups are exact. Every node has length5 and satisfies the established short-width conflicts; the singleton I root has rank5.");
const parsed={},saved={},tableMap=new Map(I.tableInfo.map(t=>[t.module,t]));
for(const t of I.tableInfo){
 parsed[t.module]=literal(body(t.source,t.rowsName,"def"));saved[t.module]=JSON.parse(raw(t.result));
 const ti=D.tables.find(x=>x.module===t.module);
 same("supplier row name "+t.module,ti.rowsName,t.rowsName);
 textSame("supplier checked_rows contract "+t.module,sig(t.source,"checked_rows").returnType,t.rowsName+".all (fun row => decide (prefixPredecessors row.1 = row.2)) = true");
 same("supplier checked_rows arity "+t.module,sig(t.source,"checked_rows").names,[]);
 if(!t.new_table){
  const pb=priorTables.tables.find(x=>x.name===t.module);
  same("old supplier exact source "+t.module,pb.source,I.files[t.source].pin.git_blob);
  same("old supplier exact audit "+t.module,pb.audit,I.files[t.audit].pin.git_blob);
  same("old supplier exact saved result "+t.module,pb.result,I.files[t.result].pin.git_blob);
 }
}
textSame("exact table bridge full5 type",sig("source","exact_table_row").source_type,"(rows : List (Word × List Word)) (p : Word) (qs : List Word) (checked : rows.all (fun row => decide (SevenColumn.prefixPredecessors row.1 = row.2)) = true) (hm : (p, qs) ∈ rows) : SevenColumn.prefixPredecessors p = qs");
textSame("exact table bridge proof",body("source","exact_table_row"),"by exact of_decide_eq_true ((List.all_eq_true.mp checked) (p, qs) hm)");

for(let i=0;i<ns.length;i++){
 const n=ns[i],d=D.nodes[i],name="row_"+i,b=body("source",name),g=sig("source",name);
 same("certificate row "+i+" nullary",g.names,[]);
 textSame("certificate row "+i+" proposition",g.returnType,"checkRow rankTree SevenColumn.prefixPredecessors "+JSON.stringify(n.word)+" "+n.rank+" = true");
 const hit=b.match(/_root_\.Direct196Nongrowth\.(\w+)\.checked_rows/);
 check("certificate row "+i+" provider selected",!!hit&&tableMap.has(hit[1]),{provider:hit&&hit[1]});
 const t=tableMap.get(hit[1]),literalRows=parsed[t.module].filter(r=>eq(r[0],n.word)),savedRows=saved[t.module].rows.filter(r=>eq(r.target,n.word)),inputRows=D.tables.find(x=>x.module===t.module).rows.filter(r=>eq(r.target,n.word));
 same("certificate row "+i+" literal multiplicity",literalRows.length,1);
 same("certificate row "+i+" saved multiplicity",savedRows.length,1);
 same("certificate row "+i+" input multiplicity",inputRows.length,1);
 same("certificate row "+i+" exact literal parents",literalRows[0][1],savedRows[0].predecessors);
 same("certificate row "+i+" exact input parents",inputRows[0].predecessors,savedRows[0].predecessors);
 same("certificate row "+i+" exact node parents",d.parents,savedRows[0].predecessors);
 same("certificate row "+i+" pinned provider",d.source,I.files[t.source].pin.git_blob);
 const w=JSON.stringify(n.word),ps=JSON.stringify(savedRows[0].predecessors);
 textSame("certificate row "+i+" complete extraction proof",b,"by have hExact : SevenColumn.prefixPredecessors "+w+" = "+ps+" := exact_table_row _ _ _ _root_.Direct196Nongrowth."+t.module+".checked_rows (show ("+w+", "+ps+") ∈ _root_.Direct196Nongrowth."+t.module+"."+t.rowsName+" by decide) simp only [checkRow, hExact] <;> decide");
 recordCall("row_"+i+"/exact_table_row",[t.rowsName,w,ps,t.module+".checked_rows","exact pair membership"],["List (Word × List Word)","Word","List Word","complete table inverse equations","membership in exact supplier rows"]);
 for(const q of savedRows[0].predecessors){
  const rank=lookup(treeValue,q);
  check("rank edge "+i+" -> "+q.join(","),rank!==null&&rank<n.rank,{parent:n.word,parent_rank:n.rank,predecessor:q,predecessor_rank:rank});
  edges.push({word:n.word,rank:n.rank,predecessor:q,predecessor_rank:rank});
 }
 const heights=savedRows[0].predecessors.map(q=>lookup(treeValue,q));
 same("node "+i+" focused rank height",n.rank,heights.length?1+Math.max(...heights):0);
 selectedRows.push({index:i,word:n.word,rank:n.rank,parents:savedRows[0].predecessors,provider:t.module,result:I.files[t.result].pin.git_blob});
}
same("certificate selected rows",selectedRows.length,20);
const reachable=new Set(),work=[I.expected.root];
while(work.length){const w=work.pop(),key=w.join(",");if(reachable.has(key))continue;reachable.add(key);const r=selectedRows.find(x=>eq(x.word,w));if(!r)throw Error("Missing new reachable row "+key);work.push(...r.parents);}
same("whole focused tree reachable from root",reachable.size,20);
finding("All20 exact supplier rows","Every node selects the full predecessor list from one of the six exact saved table suppliers, with its correctly named row declaration. Every predecessor is in the new tree with smaller rank. All20 nodes are reachable from the one root, and the assigned ranks equal the displayed finite tree heights. No inverse computation or old rank leaf is used.");
const cb=body("source","checked_rows"),cm=cb.match(/^by\s+change\s+([\s\S]+?)\s+exact\s+([\s\S]+)$/);
check("certificate complete change/exact structure",!!cm,{source:I.files.source.pin.git_blob});
same("certificate complete CheckedRows proposition",propAST(cm[1]),expectedProp(treeValue));
const proof=proofAST(cm[2]);let covered=0;
function inspectProof(t,x,path){
 if(!t){same("certificate empty proof "+path,x,{true:true});return;}
 check("certificate proof node "+path,!!x&&!!x.row,{row:x&&x.row});
 same("certificate row binding "+path,x.row,"row_"+nodeMap.get(t.word.join(",")).index);covered++;
 inspectProof(t.left,x.left,path+"L");inspectProof(t.right,x.right,path+"R");
}
inspectProof(treeValue,proof,"R");same("all20 proof leaves covered",covered,20);
textSame("certificate width proof",body("source","checked_widths"),"by decide");
textSame("certificate initial proof",body("source","checked_initials"),"by decide");
finding("Complete certificate proof term","The parsed change proposition equals RankTree.All on the exact20-node tree. The nested proof term binds every row_i at the correct position, including empty branches. The width and root decisions concern the new finite certificate only and remain kernel-pending.");
textSame("exact reused short-width predicate",body("earlier","shortWidthConflict","def"),"decide ((w[0]! ≠ w[4]! ∨ w[1]! ≠ w[3]! ∨ w[2]! % 2 ≠ 0) ∧ (w[1]! ≠ w[4]! ∨ w[2]! ≠ w[3]!))");
textSame("reused checkInitial_sound type",sig("certificate","checkInitial_sound").source_type,"{tree : RankTree} {p : Word} {bound : Nat} (h : checkInitial tree bound p = true) : ∃ r, lookup tree p = some r ∧ r ≤ bound");
textSame("reused numeric_time_le_rank full12 type",sig("earlier","numeric_time_le_rank").source_type,"(tree : RankTree) (hrows : CheckedRows tree SevenColumn.prefixPredecessors) (hwidths : tree.All (fun w _r => w.length = 5 ∧ shortWidthConflict w = true)) (n : Nat) (hn : 0 < n) (t : Nat) : ∀ (d : Nat → Nat) (L r : Nat), Canonical (orbit n t) d L → 5 ≤ L → lookup tree (wordPrefix (columnSum d L) 5) = some r → t ≤ r");
const accepted=JSON.parse(raw("acceptedEarlier")),acceptedModule=accepted.accepted_modules.find(x=>x.module==="P196.Direct196Nongrowth.EarlierFiveAncestryCuts");
same("reused accepted EarlierFive source",acceptedModule.source_sha256,I.files.earlier.pin.sha256);
check("reused rank transport accepted endpoint",acceptedModule.endpoints.includes("P196.Direct196Nongrowth.EarlierFiveAncestryCuts.numeric_time_le_rank"),{receipt:I.files.acceptedEarlier.pin.git_blob,current_certificate_admission:false});
textSame("new generic full8 type",sig("source","numeric_after_six_ne_second_I").source_type,"(n t : Nat) (hn : 0 < n) (ht : 6 ≤ t) (d : Nat → Nat) (L : Nat) (hd : Canonical (orbit n t) d L) (hL : 5 ≤ L) : wordPrefix (columnSum d L) 5 ≠ [13,7,8,11,18]");
textSame("new generic proof",body("source","numeric_after_six_ne_second_I"),"by intro heq have hroot : wordPrefix (columnSum d L) 5 ∈ excludedI := by simp [excludedI, heq] have hc := (List.all_eq_true.mp checked_initials) (wordPrefix (columnSum d L) 5) hroot obtain ⟨r, hr, hr5⟩ := checkInitial_sound hc have htime := EarlierFiveAncestryCuts.numeric_time_le_rank rankTree checked_rows checked_widths n hn t d L r hd hL hr omega");
recordCall("numeric exclusion/checkInitial_sound",["hc"],["checkInitial rankTree 5 currentPrefix = true"]);
recordCall("numeric exclusion/numeric_time_le_rank",["rankTree","checked_rows","checked_widths","n","hn","t","d","L","r","hd","hL","hr"],["RankTree","CheckedRows","all exact width conflicts","Nat","0<n","Nat","Nat→Nat","Nat","Nat","Canonical(orbit n t)dL","5≤L","lookup currentPrefix = some r"]);
const affine=[[-1,0,-6],[1,-1,0],[0,1,5]],affineSum=affine.reduce((s,v)=>s.map((x,k)=>x+v[k]),[0,0,0]);
same("new age6 rank5 affine contradiction",affineSum,[0,0,-1]);
finding("Exact generic age6 exclusion","Equality to the singleton excluded word supplies root membership. The full12 old numeric rank application keeps the same n,t,d,L and Canonical witness. It gives t≤r≤5 against the unchanged6≤t premise. The explicit inequality conclusion needs no actual196, new guard, selected seed or additional width premise.");
let count=0;const namedAudit=A.replace(/^example\b/gm,()=>"theorem audit_"+count++);
same("certificate four complete audit examples",count,4);
same("certificate audit import",Array.from(A.matchAll(/^import (.+)$/gm),m=>m[1]),[I.expected.module]);
for(let i=0;i<4;i++){
 const n=I.expected.endpoints[i],g=sig("source",n),a=U.signature(namedAudit,"audit_"+i);
 same("certificate source arity "+n,g.names.length,I.expected.arities[i]);same("certificate audit arity "+n,a.names.length,I.expected.arities[i]);
 textSame("certificate exact audit type "+n,g.source_type,a.source_type.replace(/P196\.Direct196Nongrowth\.EarlierFiveAncestryCuts\.shortWidthConflict/g,"EarlierFiveAncestryCuts.shortWidthConflict"));
 const rest=namedAudit.slice(a.end+2),k=rest.search(/\n(?=theorem audit_|#print\b)/),rhs=(k>=0?rest.slice(0,k):rest).trim();
 textSame("certificate audit application "+n,rhs,n+(i===3?" n t hn ht d L hd hL":""));
}
recordCall("certificate imported full8",["n","t","hn","ht","d","L","hd","hL"],["Nat","Nat","0<n","6≤t","Nat→Nat","Nat","Canonical(orbit n t)dL","5≤L"]);
same("certificate source axiom queries",Array.from(S.matchAll(/^#print axioms (.+)$/gm),m=>m[1]),I.expected.endpoints);
same("certificate imported axiom queries",Array.from(A.matchAll(/^#print axioms (.+)$/gm),m=>m[1]),I.expected.endpoints.map(n=>I.expected.module+"."+n));
finding("Three full imported audits","The new tables each retain full0/4/4 applications and three fully qualified axiom queries. The selected certificate retains full0/0/0/8 applications and four fully qualified queries. Only the explicit shortWidthConflict namespace qualification is normalized.");
same("new table target total",table61.rows.length+focused.rows.length,65);
same("new table predecessor total",table61.rows.reduce((n,r)=>n+r[1].length,0)+focused.rows.reduce((n,r)=>n+r[1].length,0),93);
same("reviewer no native or old execution",[I.scope.native,I.scope.host,I.scope.inverse_recomputation,I.scope.builder_execution,I.scope.author_replay,I.scope.old_rank_replay,I.scope.reviewer_source_mutations],[0,0,0,0,0,0,0]);
finding("Native qualification","PASS covers source/data/API and new finite-data checks only. The source ordinary decide proofs, table checked_rows and new certificate still require actual Lean validation. No accepted provider, inverse calculator, Root builder, prior review or native stage is executed.");
finding("History and independence",I.authorship_disclosure+" The original defective source/input and exact author-owned seven-selector correction remain immutable. The precomparison static finding is a source/API issue, not a failed native run or mathematical counterexample.");
return {
 schema:"verification387-second-I-three-module-independent-report-v1",
 status:"PASS_SOURCE_DATA_API_ONLY_UNCOMPILED",
 summary:{checks:checks.length,findings:findings.length,new_modules:3,new_table_rows:65,new_parent_entries:93,certificate_nodes:20,certificate_edges:edges.length,root:I.expected.root,root_rank:5,old_rank_leaves:0,public_arities:[[0,4,4],[0,4,4],[0,0,0,8]],calls:calls.length,explicit_operands:calls.reduce((n,c)=>n+c.explicit_arity,0),new_affine_contradictions:1,author_source_selector_corrections:7,reviewer_source_changes:0,audit_changes:0,native:0,inverse_recomputations:0,builder_executions:0,old_rank_replays:0,old_review_replays:0},
 selected:I.selected,task:I.task,checks,findings,calls,selectedRows,edges,
 qualifications:["Source/data/API review only; no Lean/native acceptance.","The two new tables are compared only with their saved results; no inverse computation is replayed.","The certificate20 rows use six exact saved table suppliers. Prior2076 and1074 are reused without replay.","No accepted old rank leaf is included in this20-node certificate.","Seven imported-selector changes are preserved as an author-owned precomparison source repair; audit/data/ranks/public types are unchanged."],
 authorship_disclosure:I.authorship_disclosure
};
}
