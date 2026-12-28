function review(I,H,U) {
"use strict";
const checks=[],findings=[],calls=[],edges=[],selectedRows=[];
const norm=s=>s.replace(/\s+/g,"");
const canon=x=>x===null||typeof x!=="object"?JSON.stringify(x):Array.isArray(x)?"["+x.map(canon).join(",")+"]":"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+canon(x[k])).join(",")+"}";
const eq=(a,b)=>canon(a)===canon(b);
function check(label,ok,evidence){const v={number:checks.length+1,label,status:ok?"PASS":"FAIL",evidence};checks.push(v);if(!ok){const e=new Error(label);e.reviewReport={schema:"verification387-first-I256-table-independent-report-v1",status:"FAIL_REVIEW_INCOMPLETE",checks,findings,calls,selectedRows,edges};throw e;}return true;}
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

for (const [id,f] of Object.entries(I.files)) {
 const actual=H.textPin(f.raw);
 same(id+" exact UTF-8 bytes",actual.bytes,f.pin.bytes);
 same(id+" exact SHA256",actual.sha256,f.pin.sha256);
 same(id+" exact Git blob",actual.git_blob,f.pin.git_blob);
}
same("selected source",I.files.source.pin.git_blob,"a2ebee4c35befbd0163ffa316598316f81efdeff");
same("selected audit",I.files.audit.pin.git_blob,"ecdebddec5f28973d752c8a12576d44e77fa53cd");
same("saved result",I.files.result.pin.git_blob,"726d0802b495687da34ba435cb637f7feb62b718");
same("frozen exploration input",I.files.input.pin.git_blob,"e462914344253dfd1b0f8c7b22d89bdc24cd1497");
same("held explorer provenance only",I.files.exploration.pin.git_blob,"28abf7872304f6e0ee3646b4c106e3da52ae998b");
const T=reviewTable("source","audit","result","FourEarlierFirstIFocusedPredecessors",
 [1,2,3,4,6,7,8,13,15,17],256,483);
const R=T.result, X=JSON.parse(raw("input")), key=w=>w.join(",");
const old=new Set(X.savedRows.map(r=>key(r.target)));
const declaredClosed=new Set(X.closedWords.map(key));
const sharedDone=new Set(X.shared.targets.map(key)),sharedFront=new Set(X.shared.frontier.map(key));
const newKeys=new Set(T.rows.map(r=>key(r[0])));
same("complete previous saved target boundary",X.savedRows.length,233);
same("previous saved target uniqueness",old.size,233);
same("declared known-ranked boundary count",X.closedWords.length,386);
same("shared target boundary count",X.shared.targets.length,4096);
same("shared frontier boundary count",X.shared.frontier.length,1204);
same("new fixed source definition inventory",Array.from(raw("source").matchAll(/^def (\w+)/gm),m=>m[1]),
 ["frontierRows","frontierTargets","frontierPairs"]);
same("new fixed source private inventory",Array.from(raw("source").matchAll(/^private theorem (\w+)/gm),m=>m[1]),["checked_parent_outer"]);
same("selected source options",Array.from(raw("source").matchAll(/^set_option (.+)$/gm),m=>m[1]),
 ["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 16000000"]);
same("source scoped opens",Array.from(raw("source").matchAll(/^open (.+)$/gm),m=>m[1]),["SevenColumn"]);
same("source namespace close",Array.from(raw("source").matchAll(/^end (.+)$/gm),m=>m[1]),
 ["Direct196Nongrowth.FourEarlierFirstIFocusedPredecessors"]);
same("audit scoped opens",Array.from(raw("audit").matchAll(/^open (.+)$/gm),m=>m[1]),
 ["SevenColumn","Direct196Nongrowth.FourEarlierFirstIFocusedPredecessors"]);
same("audit options",Array.from(raw("audit").matchAll(/^set_option (.+)$/gm),m=>m[1]),
 ["autoImplicit false","Elab.async false"]);
same("source and audit complete new arities",I.expected.arities,[0,4,4]);
same("provider sole import",Array.from(raw("inverse").matchAll(/^import (.+)$/gm),m=>m[1]),["Std"]);
same("provider namespace",Array.from(raw("inverse").matchAll(/^namespace (.+)$/gm),m=>m[1]),["SevenColumn"]);
textSame("provider prefixPredecessors complete public type",sig("inverse","prefixPredecessors","def").source_type,
 "(p : List Nat) : List (List Nat)");
textSame("provider prefixPredecessors definition retained",body("inverse","prefixPredecessors","def"),
 "(noOverflowPred p 0 0).filter (fun s => 0 < s.headD 0) ++ overflowPred p");
check("provider states finite-prefix overapproximation",
 raw("inverse").includes("overapproximation")&&raw("inverse").includes("No assertion of full-word realizability"),
 {scope:"source declaration read only; provider proof and computation not replayed"});
let nonGrowing=0,growing=0,empties=0;
const partitions=[],actualHeads=new Set();
for(let i=0;i<R.rows.length;i++){
 const row=R.rows[i],all=row.nonOverflow.concat(row.overflow),target=key(row.target);
 nonGrowing+=row.nonOverflow.length;growing+=row.overflow.length;if(row.predecessors.length===0)empties++;
 same("row "+i+" saved nonoverflow/overflow partition",all.map(key).sort(),row.predecessors.map(key).sort());
 same("row "+i+" distinct complete predecessors",new Set(row.predecessors.map(key)).size,row.predecessors.length);
 same("row "+i+" saved prefix parameter",row.r,4);
 check("row "+i+" new target only",!old.has(target)&&!declaredClosed.has(target)&&!sharedDone.has(target)&&!sharedFront.has(target),
  {target:row.target,old_saved:false,declared_closed:false,shared_target:false,shared_frontier:false});
 check("row "+i+" saved finite distance",Number.isInteger(row.distanceFromSavedFrontier)&&row.distanceFromSavedFrontier>=0,
  {distance:row.distanceFromSavedFrontier});
 for(const w of row.predecessors)actualHeads.add(w[0]);
 partitions.push({row:i,target:row.target,non_growing:row.nonOverflow.length,growing:row.overflow.length,
  total:row.predecessors.length,empty:row.predecessors.length===0});
}
same("exact non-growing saved entries",nonGrowing,299);
same("exact growing saved entries",growing,184);
same("saved partition totals",nonGrowing+growing,483);
same("saved non-growing metadata",R.counts.nonOverflowEntries,nonGrowing);
same("saved growing metadata",R.counts.overflowEntries,growing);
same("exact empty saved rows",empties,15);
same("exact attained parent-head set",Array.from(actualHeads).sort((a,b)=>a-b),I.expected.allowed_heads);
same("source root context",X.root,[13,7,8,2,9]);
same("result root context",R.root,X.root);
same("saved initial frontier count",X.frontier.length,15);
same("saved target budget",X.maxNewTargets,256);
same("result budget",R.budget,X.maxNewTargets);
same("saved visited sequence",R.visited,R.rows.map(r=>key(r.target)));
same("pending count",R.pending.length,209);
same("pending uniqueness",new Set(R.pending.map(x=>key(x.word))).size,209);
check("pending rows remain outside completed/closed boundary",
 R.pending.every(x=>!newKeys.has(key(x.word))&&!declaredClosed.has(key(x.word))&&x.word.length===5&&x.word.every(n=>Number.isInteger(n)&&n>=0&&n<=18)&&Number.isInteger(x.depth)&&x.depth>=0),
 {pending_count:R.pending.length,closure_claim:false});
same("capped exploration remains incomplete",R.completeQueue,false);
same("saved batch executions",R.batchExecutions,1);
same("saved new target computation count",R.newTargetComputations,256);
same("saved old target computation count",R.oldTargetComputations,0);
same("saved native count",R.nativeInvocations,0);
same("saved blocked-shared count",R.blockedShared.length,0);
same("saved queue size",R.queueEntries,498);
same("saved consumed queue size",R.consumedQueueEntries,269);
same("saved inverse metadata nooverflow count",R.counts.noOverflowCalls,1672);
same("saved inverse metadata overflow-tail count",R.counts.overflowTailCalls,1749);
same("frozen previous1155 binding",I.files.previous1155.pin.git_blob,"bcadc5053991dbbe6cc7b030d6e99dc7ba837c21");
same("frozen previous2076 binding",I.files.previous2076.pin.git_blob,"d4bd139a036aecc04fa5185b5748c1081bf2d8e8");
same("prior1155 closed scope",JSON.parse(raw("previous1155")).status,"PASS_SOURCE_DATA_API_ONLY_UNCOMPILED");
same("prior2076 closed scope",JSON.parse(raw("previous2076")).status,"CLOSED_SOURCE_DATA_API_ONLY_UNCOMPILED");
same("source corrections",I.scope.source_changes,0);
same("audit corrections",I.scope.audit_changes,0);
same("review computational restrictions",
 [I.scope.native,I.scope.host,I.scope.inverse_executions,I.scope.explorer_executions,I.scope.builder_executions,I.scope.old_review_replays],
 [0,0,0,0,0,0]);
same("saved-edge analysis excluded from fixed comparison",I.scope.cycle_analysis_in_this_comparison,false);
finding("Exact selected artifacts","The source, imported audit, saved result, frozen exploration input and explorer provenance are bound by complete byte, SHA256 and Git-blob identities. The selected source and audit are unchanged.");
finding("All new saved rows retained","Every one of the 256 literal target rows and all 483 ordered predecessor entries match the exact saved result. No inverse transducer, explorer or source builder was invoked.");
finding("Complete branch partition","The saved partitions contain 299 nongrowing and 184 growing predecessor entries; the source preserves both partitions' complete union. Fifteen target rows have empty saved lists.");
finding("Finite outer alternatives","The finite parent-head set is exactly [1,2,3,4,6,7,8,13,15,17]. Every parent is a five-coefficient word over 0..18, and every listed outer alternative occurs.");
finding("No inherited computation replay","All 256 targets are distinct from the 233 saved targets, declared known-ranked words and shared target/frontier boundaries. Earlier1155 and2076 receipts are reused without repeating their source or mathematical comparisons.");
finding("Complete public contracts","The three public endpoints have arities 0/4/4. Membership and outer-head conclusions retain both target membership and exact predecessor membership hypotheses.");
finding("Exact proof transport","The membership proof is literal reuse of the already-reviewed SixtySeven table schema. Its List.all, map, flatMap and decide conversions preserve the selected row and full predecessor. The outer proof applies that full4 result before its finite list check.");
finding("Complete imported audit","All three imported examples have exactly the source types and full applications, with three fully qualified #print axioms queries. These are source-level audit checks; no Lean compilation or axiom-output claim is made.");
finding("Exact import API","The only import is the held PrefixInverse module, whose prefixPredecessors type and body are read exactly. Its finite-prefix relation is explicitly an overapproximation, without a full-word realization assertion.");
finding("Open frontier remains explicit","The saved exploration hit its 256-target cap and retains 209 pending words; completeQueue is false. Neither ancestry closure nor an age exclusion is inferred.");
finding("Separate future graph scope","No saved-edge cycle or rank analysis is included in this comparison. Such an analysis must use a separate frozen input and report and may not create an actual-orbit realization claim.");
finding("Source-only selected status","This is one new independent source/data/API comparison. Source and audit changes, native calls, host probes, inverse executions, explorer executions, builder executions and old-review replays are all zero.");
return {
 schema:"verification387-first-I256-table-independent-report-v1",
 status:"PASS_SOURCE_DATA_API_ONLY_UNCOMPILED",reviewer:387,author:370,claim:I.task,
 summary:{checks:checks.length,findings:findings.length,source_rows:256,parent_entries:483,non_growing_entries:299,growing_entries:184,empty_rows:15,
 pending_frontier:209,complete_queue:false,public_arities:[0,4,4],reviewed_calls:calls.length,explicit_call_operands:calls.reduce((n,c)=>n+c.explicit_arity,0),
 selected_comparisons:1,failed_comparisons:0,native:0,inverse_recomputation:0,explorer_execution:0,builder_execution:0,old_review_replay:0,source_changes:0,audit_changes:0},
 selected:I.selected,checks,findings,calls,partitions,
 qualifications:{compilation:"SOURCE_ONLY_UNCOMPILED",relation:"finite prefix overapproximation",pending_frontier:209,complete_queue:false,
 actual_orbit_realization:false,ancestry_closure:false,cycle_analysis_performed:false,
 no_transfer_of_old_native_credit:true},
 reused:{prior1155:I.files.previous1155.pin,prior2076:I.files.previous2076.pin,membership_schema:I.files.oldSixtySeven.pin,prefix_inverse_api:I.files.inverse.pin},
 authorship_disclosure:I.authorship_disclosure
};
}
