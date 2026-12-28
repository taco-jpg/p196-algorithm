function review(I,H,U) {
"use strict";
const checks=[],findings=[],calls=[],edges=[],selectedRows=[];
const norm=s=>s.replace(/\s+/g,"");
const canon=x=>x===null||typeof x!=="object"?JSON.stringify(x):Array.isArray(x)?"["+x.map(canon).join(",")+"]":"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+canon(x[k])).join(",")+"}";
const eq=(a,b)=>canon(a)===canon(b);
function check(label,ok,evidence){const v={number:checks.length+1,label,status:ok?"PASS":"FAIL",evidence};checks.push(v);if(!ok){const e=new Error(label);e.reviewReport={schema:"verification387-six-descendant-low-tail-independent-report-v1",status:"FAIL_REVIEW_INCOMPLETE",checks,findings,calls,selectedRows,edges};throw e;}return true;}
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
  check(module+" row "+i+" finite target",w.length===6&&w.every(n=>Number.isInteger(n)&&n>=0&&n<=18),{word:w});
  for(let j=0;j<ps.length;j++){
   check(module+" row "+i+" predecessor "+j+" finite",ps[j].length===6&&ps[j].every(n=>Number.isInteger(n)&&n>=0&&n<=18),{word:ps[j]});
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

function sameDigest(label,a,b){return check(label,eq(a,b),{actual_digest:H.textPin(canon(a)),expected_digest:H.textPin(canon(b)),digest_only:true});}
for(const[id,f]of Object.entries(I.files)){const pin=H.textPin(f.raw);for(const k of ["bytes","sha256","git_blob"])same(id+" "+k,pin[k],f.pin[k]);}
const X=JSON.parse(raw("descendantInput")),R=JSON.parse(raw("descendantResult")),GI=JSON.parse(raw("graphInput")),GR=JSON.parse(raw("graphResult")),D=JSON.parse(raw("certificateInput"));
const initial=JSON.parse(raw("initialResult")),five0=JSON.parse(raw("fiveInput")),five1=JSON.parse(raw("fiveResult"));
const initialPeer=JSON.parse(raw("initialPeer")),fivePeer=JSON.parse(raw("fivePeer")),bridgePeer=JSON.parse(raw("bridgePeer"));
same("selected descendant source",I.files.tableSource.pin.git_blob,"2dd8c93a101a12c9a79113ec3f389495ee2466a3");
same("selected descendant audit",I.files.tableAudit.pin.git_blob,"465bb80c4203dcd9c27e99a95be9432bc60b3a0b");
same("selected certificate source",I.files.certificateSource.pin.git_blob,"2526f8c3e23b46330c4785868578325a442e1986");
same("selected certificate audit",I.files.certificateAudit.pin.git_blob,"e7cddb42e536816c1737247f68edbf2a6e9da48a");
same("initial535 status",initialPeer.status,"PASS_SOURCE_DATA_API_EXTENSION_ONLY_UNCOMPILED");
same("initial535 exact source",initialPeer.selected.source.git_blob,I.files.initialSource.pin.git_blob);
same("initial535 exact audit",initialPeer.selected.audit.git_blob,I.files.initialAudit.pin.git_blob);
same("initial535 count",initialPeer.summary.checks,535);
same("five3137 status",fivePeer.status,"PASS_SOURCE_DATA_API_ONLY_UNCOMPILED");
same("five3137 count",fivePeer.summary.checks,3137);
same("bridge277 source/API status",bridgePeer.status,"INDEPENDENT_SOURCE_API_PASS_NATIVE_UNBOUND");
same("bridge277 exact source",bridgePeer.selected.source.git_blob,I.files.bridge.pin.git_blob);
same("bridge277 exact audit",bridgePeer.selected.audit.git_blob,I.files.bridgeAudit.pin.git_blob);
same("bridge277 count",bridgePeer.summary.checks,277);
sameDigest("retained initial ten rows",X.savedSixRows,initial.rows);
same("retained initial result pin",X.initialSixResult,I.files.initialResult.pin.git_blob);
sameDigest("complete exact489 five cache",X.savedFiveRows,five0.savedRows.concat(five1.rows));
same("complete five-cache source pins",X.fiveCacheSources,[I.files.fiveInput.pin.git_blob,I.files.fiveResult.pin.git_blob]);
same("five cache rows",X.savedFiveRows.length,489);
same("saved six row count",X.savedSixRows.length,10);
const key=w=>w.join(","),five=new Map(X.savedFiveRows.map(r=>[key(r.target),r])),initialKeys=new Set(initial.rows.map(r=>key(r.target)));
same("five cache unique targets",five.size,489);
same("initial roots retained",X.roots,initial.rows.map(r=>r.target));
same("descendant root context",R.roots,X.roots);
same("descendant source options",Array.from(raw("tableSource").matchAll(/^set_option (.+)$/gm),m=>m[1]),
 ["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 16000000"]);
const table=reviewTable("tableSource","tableAudit","descendantResult","FirstJSixColumnDescendantPredecessors",
 [1,2,3,4,6,7,8,13,16,17],256,413);
textSame("exact inverse nongrowing transition",body("inverse","noOverflowPred","def"),
 "| [], _, _ => [[]] | v :: p, x, y => (List.range 19).flatMap fun a => (List.range 2).flatMap fun z => if carry a z = y ∧ v = lowDigit a x + lowDigit a z then (noOverflowPred p (carry a x) z).map (a :: ·) else []");
textSame("exact inverse growing transition and terminal",body("inverse","overflowTailPred","def"),
 "| [], a, _, y => if (List.range 2).any (fun z => carry a z == y) then [[]] else [] | v :: p, prev, x, y => (List.range 19).flatMap fun a => (List.range 2).flatMap fun z => if carry prev z = y ∧ v = lowDigit a x + lowDigit prev z then (overflowTailPred p a (carry a x) z).map (a :: ·) else []");
textSame("exact inverse outer combination",body("inverse","prefixPredecessors","def"),
 "(noOverflowPred p 0 0).filter (fun s => 0 < s.headD 0) ++ overflowPred p");
textSame("exact carry quotient",body("inverse","carry","def"),"(a+x)/10");
textSame("exact low digit modulus",body("inverse","lowDigit","def"),"(a+x)%10");
const carry=(a,z)=>Math.floor((a+z)/10),digit=(a,z)=>(a+z)%10;
const recovered=new Map(),patterns=new Map(),portPaths=[];
let parentCount=0,fixedTransitions=0,binaryChoices=0;
same("saved port base count",R.recoveredPorts.length,95);
for(let b=0;b<R.recoveredPorts.length;b++){
 const group=R.recoveredPorts[b],bk=key(group.target),base=five.get(bk);
 check("port base "+b+" exists in exact cache",!!base,{target:group.target});
 check("port base "+b+" unique",!recovered.has(bk),{target:group.target});
 const expectedPorts=base.nonOverflow.map(parent=>({mode:"nongrowing",parent})).concat(base.overflow.map(parent=>({mode:"growing",parent})));
 same("port base "+b+" ordered parents and modes",group.ports.map(p=>({mode:p.mode,parent:p.parent})),expectedPorts);
 same("port base "+b+" source complete mode union",base.predecessors,base.nonOverflow.concat(base.overflow));
 const rows=[];
 for(let n=0;n<group.ports.length;n++){
  const p=group.ports[n],g=p.mode==="growing";
  check("fixed saved parent "+b+"/"+n+" finite positive",p.parent.length===5&&p.parent.every(a=>Number.isInteger(a)&&a>=0&&a<=18)&&p.parent[0]>0,{parent:p.parent});
  let x=0,y=0,start=0;
  if(g){check("growing entry "+b+"/"+n,base.target[0]>0&&base.target[0]<=10,{target:base.target});
   same("growing first coefficient "+b+"/"+n,p.parent[0],base.target[0]<=9?base.target[0]+9:9);
   x=carry(p.parent[0],0);y=1;start=1;}
  const steps=[];
  for(let i=start;i<5;i++){
   const a=p.parent[i],prev=g?p.parent[i-1]:a,tests=[0,1].map(z=>({z,carry:carry(prev,z),emission:digit(a,x)+digit(prev,z)}));
   binaryChoices+=2;const possible=tests.filter(t=>t.carry===y&&t.emission===base.target[i]);
   same("fixed carry uniqueness "+b+"/"+n+"/"+i,possible.length,1);
   const z=possible[0].z,nextX=carry(a,x);
   steps.push({i,a,previous:prev,lower:x,reflected:y,target:base.target[i],tests,selected_z:z,next_lower:nextX});
   x=nextX;y=z;fixedTransitions++;
  }
  same("saved terminal ports "+b+"/"+n,{x,y},{x:p.x,y:p.y});
  const oldTerminal=g?[0,1].filter(z=>carry(p.parent[4],z)===y):null;
  if(g)check("saved growing terminal remains possible "+b+"/"+n,oldTerminal.length>0,{terminal:oldTerminal});
  const pattern=g?{mode:p.mode,x,y,previous:p.parent[4]}:{mode:p.mode,x,y};
  const pk=canon(pattern);if(!patterns.has(pk))patterns.set(pk,{pattern,byTail:Array.from({length:19},()=>[]),cases:[]});
  rows.push({...p,pattern_key:pk});
  portPaths.push({base:group.target,parent:p.parent,mode:p.mode,steps,terminal:{x,y,old_terminal_witnesses:oldTerminal},pattern_key:pk});
  parentCount++;
 }
 recovered.set(bk,rows);
}
same("all recovered saved parents",parentCount,187);
same("all distinct local port patterns",patterns.size,19);
const localCaseGroups=[];let localAssignments=0;
for(const[pk,P]of patterns){
 const p=P.pattern;
 for(let a=0;a<19;a++)for(let z=0;z<2;z++){
  const g=p.mode==="growing",prev=g?p.previous:a;
  const emission=digit(a,p.x)+digit(prev,z),reflected=carry(prev,z)===p.y;
  const terminal=g?[0,1].filter(u=>carry(a,u)===z):null;
  const accepted=reflected&&(!g||terminal.length>0);
  check("local emission finite "+pk+"/"+a+"/"+z,emission>=0&&emission<=18,{emission});
  const c={a,z,emission,reflected_ok:reflected,terminal_witnesses:terminal,accepted};
  P.cases.push(c);if(accepted)P.byTail[emission].push({a,z,terminal_witnesses:terminal});
  localAssignments++;
 }
 localCaseGroups.push({pattern:p,cases:P.cases,solutions_by_tail:P.byTail});
}
same("new local pair assignment count",localAssignments,722);
const usedBases=new Set(),extensionRows=[];let ngCount=0,gCount=0,emptyCount=0,extensionMetadataCount=0;
for(let i=0;i<R.rows.length;i++){
 const r=R.rows[i],bk=key(r.target.slice(0,5)),ports=recovered.get(bk);
 check("new6 row "+i+" base is in exact95 ports",!!ports,{target:r.target,base:bk});
 same("new6 row "+i+" construction",r.construction,"incremental_saved_five_row");
 same("new6 row "+i+" exact base",r.baseTarget,r.target.slice(0,5));
 check("new6 row "+i+" disjoint from initial10",!initialKeys.has(key(r.target)),{word:r.target});
 const ng=[],g=[],witnesses=[];
 for(const port of ports){
  const solutions=patterns.get(port.pattern_key).byTail[r.target[5]];
  for(const solution of solutions){
   const parent=port.parent.concat(solution.a);
   (port.mode==="nongrowing"?ng:g).push(parent);
   witnesses.push({parent,mode:port.mode,pattern:port.pattern_key,sixth_reflected:solution.z,terminal_witnesses:solution.terminal_witnesses});
  }
 }
 same("new6 row "+i+" complete nongrowing extension",r.nonOverflow,ng);
 same("new6 row "+i+" complete growing extension",r.overflow,g);
 same("new6 row "+i+" exact ordered complete extension",r.predecessors,ng.concat(g));
 same("new6 row "+i+" exact literal extension",table.rows[i],[r.target,ng.concat(g)]);
 ngCount+=ng.length;gCount+=g.length;if(!ng.length&&!g.length)emptyCount++;
 extensionMetadataCount+=ports.length*38;usedBases.add(bk);
 extensionRows.push({row:i,target:r.target,base:r.baseTarget,witnesses});
}
same("all recovered bases used",usedBases.size,95);
same("all saved bases correspond to used set",Array.from(recovered.keys()).sort(),Array.from(usedBases).sort());
same("new nongrowing entries",ngCount,302);same("new growing entries",gCount,111);same("new empty rows",emptyCount,44);
same("saved incremental statistics",
 [R.counts.targets,R.counts.parentEntries,R.counts.nonOverflowEntries,R.counts.overflowEntries,R.counts.emptyRows,R.counts.incrementalSixTargets,R.counts.fullSixTargets,R.counts.savedFivePortRecoveries,R.counts.savedFiveParentsRecovered],
 [256,413,302,111,44,256,0,95,187]);
same("saved constructor extension count only",R.counts.extensionTests,extensionMetadataCount);
same("saved constructor count",R.constructionExecutions,1);
same("saved inverse counters remain zero",[R.oldFiveInverseCalls,R.oldSixInverseCalls,R.counts.fullSixTargets,R.counts.noOverflowCalls,R.counts.overflowTailCalls,R.nativeInvocations],[0,0,0,0,0,0]);
same("descendant pending count",R.pending.length,140);
same("descendant queue remains incomplete",R.completeQueue,false);
same("other owner blocked count",R.blockedOtherOwner.length,0);
same("exact descendant attained outer set",Array.from(new Set(table.rows.flatMap(r=>r[1].map(w=>w[0])))).sort((a,b)=>a-b),[1,2,3,4,6,7,8,13,16,17]);
finding("Exact new descendant data","All256 six-column rows and413 ordered parents match the saved result and source;302 entries are nongrowing,111 growing,44 rows empty. The initial ten rows are only reused.");
finding("Exact five-column cache reused","The489 retained five-column rows are the literal held233+256 rows. All95 selected base targets exist there; no old five-column inverse is evaluated.");
finding("Fixed-word carry-port completeness","The187 supplied parents are checked only along their fixed five coefficients. At each transition both binary reflected possibilities are tested, yielding the saved unique ports; growing terminal compatibility is retained.");
finding("New coefficient extension only","The recovered ports reduce to19 distinct local patterns. Their722 coefficient/bit assignments are classified once, preserving every allowed terminal witness. These local equations reproduce every new ordered row without executing the descendant constructor or any full six-column producer.");
finding("Open descendant boundary preserved","The saved exploration still has140 pending words and an incomplete queue. No whole descendant closure is inferred from the256-row table.");

sameDigest("graph input exact266 rows",GI.rows,initial.rows.concat(R.rows));
same("graph input exact result pins",GI.rowResults,[I.files.initialResult.pin.git_blob,I.files.descendantResult.pin.git_blob]);
same("graph roots literal context",GI.roots,initial.rows.map(r=>r.target));
same("saved graph finite roots only0..6",GR.roots,initial.rows.map((r,i)=>({word:r.target,rank:i<=6?4:null})));
same("saved graph producer count provenance",GR.analyses,1);
same("saved graph no inverse/rank/native replay",[GR.inverseCalls,GR.oldRankProofReplays,GR.nativeInvocations],[0,0,0]);
same("certificate graph identity",D.graphResult,I.files.graphResult.pin.git_blob);
same("certificate adapter identity",D.genericAdapter,I.files.bridge.pin.git_blob);
same("certificate root declaration name",D.rootName,"excludedJ");
const S=raw("certificateSource"),A=raw("certificateAudit");
same("certificate imports",Array.from(S.matchAll(/^import (.+)$/gm),m=>m[1]),
 ["P196.Direct196Nongrowth.Actual196VariableWidthRank","P196.Direct196Nongrowth.FirstJSixColumnPredecessors","P196.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors"]);
same("certificate namespace",Array.from(S.matchAll(/^namespace (.+)$/gm),m=>m[1]),["Direct196Nongrowth.FirstJSixColumnLowTailCertificate"]);
same("certificate public inventory",Array.from(S.matchAll(/^theorem (\w+)/gm),m=>m[1]),["checked_rows","checked_initials","numeric196_after55_no_low_first_J"]);
same("certificate definition inventory",Array.from(S.matchAll(/^def (\w+)/gm),m=>m[1]),["excludedJ","rankTree"]);
same("certificate private inventory",Array.from(S.matchAll(/^private theorem (\w+)/gm),m=>m[1]),["exact_table_row",...Array.from({length:78},(_,i)=>"row_"+i)]);
same("certificate options",Array.from(S.matchAll(/^set_option (.+)$/gm),m=>m[1]),
 ["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 8000000"]);
check("literal frozen prelude and suffix retained",S.startsWith(D.prelude)&&S.endsWith(D.suffix),{source:I.files.certificateSource.pin.git_blob,input:I.files.certificateInput.pin.git_blob});
check("certificate no old leaf or width-conflict substitution",
 !S.includes("existing_zero_empty")&&!S.includes("shortWidthConflict")&&!S.includes("checked_widths"),
 {old_rank_leaf:false,short_width_proof:false});
check("certificate and audit contain no holes or native commands",!/\b(?:sorry|admit|native_decide|unsafe)\b|^axiom\s/m.test(S+"\n"+A),{native:0});
const treeValue=tree(body("certificateSource","rankTree","def")),ns=inorder(treeValue);
const roots=literal(body("certificateSource","excludedJ","def")),expectedRoots=Array.from({length:7},(_,i)=>[6,13,13,10,14,i]);
same("excluded roots exactly tails0..6",roots,expectedRoots);
same("certificate input roots exactly rank4",D.roots,expectedRoots.map(word=>({word,rank:4})));
same("certificate source node count",ns.length,78);same("certificate input node count",D.nodes.length,78);
same("certificate new-only nodes",D.nodes.every(n=>n.kind==="new"),true);
same("certificate unique words",new Set(ns.map(n=>key(n.word))).size,78);
same("certificate unique keys",new Set(ns.map(n=>n.key)).size,78);
const nodeMap=new Map(ns.map((n,i)=>[key(n.word),{...n,index:i}]));
const graphRanked=new Map(GR.ranked.map(n=>[key(n.word),n]));
for(let i=0;i<ns.length;i++){
 const n=ns[i],d=D.nodes[i],g=graphRanked.get(key(n.word));
 same("rank node "+i+" word",n.word,d.word);
 same("rank node "+i+" rank",n.rank,d.rank);
 same("rank node "+i+" exact key",n.key,wordCode(n.word));
 check("rank node "+i+" six-column natural domain",n.word.length===6&&n.word.every(v=>Number.isInteger(v)&&v>=0&&v<=18)&&Number.isInteger(n.rank)&&n.rank>=0,{word:n.word,rank:n.rank});
 if(i)check("rank node "+i+" strict tree key order",ns[i-1].key<n.key,{previous:ns[i-1].key,current:n.key});
 same("rank node "+i+" exact lookup",lookup(treeValue,n.word),n.rank);
 check("rank node "+i+" belongs to saved finite graph",!!g,{word:n.word});
 same("rank node "+i+" saved graph rank",g.rank,n.rank);
 same("rank node "+i+" saved graph parents",g.predecessors,d.parents);
}
for(let i=0;i<7;i++)same("selected root "+i+" exact rank4",lookup(treeValue,roots[i]),4);
const tableDefs=[
 {module:"FirstJSixColumnPredecessors",source:"initialSource",result:"initialResult",rowsName:"frontierRows"},
 {module:"FirstJSixColumnDescendantPredecessors",source:"tableSource",result:"descendantResult",rowsName:"frontierRows"}
];
same("exact certificate supplier count",D.tables.length,2);
const tableMap=new Map();
for(const t of tableDefs){
 const inputTable=D.tables.find(x=>x.module===t.module),sourceRows=literal(body(t.source,"frontierRows","def")),saved=JSON.parse(raw(t.result));
 check("supplier input "+t.module,!!inputTable,{module:t.module});
 same("supplier correct rowsName "+t.module,inputTable.rowsName,"frontierRows");
 same("supplier exact selected source "+t.module,inputTable.source,I.files[t.source].pin.git_blob);
 sameDigest("supplier exact complete saved rows "+t.module,inputTable.rows,saved.rows);
 textSame("supplier full nullary check "+t.module,sig(t.source,"checked_rows").returnType,
 "frontierRows.all (fun row => decide (prefixPredecessors row.1 = row.2)) = true");
 same("supplier nullary arity "+t.module,sig(t.source,"checked_rows").names,[]);
 tableMap.set(t.module,{...t,inputTable,sourceRows,savedRows:saved.rows});
}
textSame("exact row extraction full5 type",sig("certificateSource","exact_table_row").source_type,
 "(rows : List (Word × List Word)) (p : Word) (qs : List Word) (checked : rows.all (fun row => decide (SevenColumn.prefixPredecessors row.1 = row.2)) = true) (hm : (p, qs) ∈ rows) : SevenColumn.prefixPredecessors p = qs");
textSame("exact row extraction proof",body("certificateSource","exact_table_row"),
 "by exact of_decide_eq_true ((List.all_eq_true.mp checked) (p, qs) hm)");
for(let i=0;i<ns.length;i++){
 const n=ns[i],d=D.nodes[i],name="row_"+i,b=body("certificateSource",name),g=sig("certificateSource",name);
 same("private row "+i+" nullary arity",g.names,[]);
 textSame("private row "+i+" exact contract",g.returnType,
 "checkRow rankTree SevenColumn.prefixPredecessors "+JSON.stringify(n.word)+" "+n.rank+" = true");
 const hit=b.match(/_root_\.Direct196Nongrowth\.(\w+)\.checked_rows/);
 check("private row "+i+" exact supplier",!!hit&&tableMap.has(hit[1]),{module:hit&&hit[1]});
 const t=tableMap.get(hit[1]),literalRows=t.sourceRows.filter(r=>eq(r[0],n.word)),
  savedRows=t.savedRows.filter(r=>eq(r.target,n.word)),inputRows=t.inputTable.rows.filter(r=>eq(r.target,n.word));
 same("private row "+i+" literal multiplicity",literalRows.length,1);
 same("private row "+i+" saved multiplicity",savedRows.length,1);
 same("private row "+i+" input multiplicity",inputRows.length,1);
 const parents=savedRows[0].predecessors;
 same("private row "+i+" source parents",literalRows[0][1],parents);
 same("private row "+i+" frozen node parents",d.parents,parents);
 same("private row "+i+" frozen table parents",inputRows[0].predecessors,parents);
 const w=JSON.stringify(n.word),ps=JSON.stringify(parents);
 textSame("private row "+i+" entire extraction proof",b,
 "by have hExact : SevenColumn.prefixPredecessors "+w+" = "+ps+" := exact_table_row _ _ _ _root_.Direct196Nongrowth."+t.module+".checked_rows (show ("+w+", "+ps+") ∈ _root_.Direct196Nongrowth."+t.module+".frontierRows by decide) simp only [checkRow, hExact] <;> decide");
 recordCall(name+"/exact_table_row",[t.module+".frontierRows",w,ps,t.module+".checked_rows","exact pair membership"],
 ["List (Word × List Word)","Word","List Word","all exact provider inverse equations","membership in the same provider list"]);
 for(const q of parents){
  const rank=lookup(treeValue,q);
  check("strict rank edge "+i+" -> "+key(q),rank!==null&&rank<n.rank,{word:n.word,rank:n.rank,predecessor:q,predecessor_rank:rank});
  edges.push({row:i,word:n.word,rank:n.rank,predecessor:q,predecessor_rank:rank});
 }
 const heights=parents.map(q=>lookup(treeValue,q));
 same("private row "+i+" exact finite height",n.rank,heights.length?1+Math.max(...heights):0);
 selectedRows.push({index:i,word:n.word,rank:n.rank,parents,provider:t.module,source:I.files[t.source].pin.git_blob,result:I.files[t.result].pin.git_blob});
}
same("exact selected certificate edges",edges.length,98);
const reachable=new Set(),work=roots.slice();
while(work.length){const w=work.pop(),k=key(w);if(reachable.has(k))continue;reachable.add(k);
 const row=selectedRows.find(n=>eq(n.word,w));if(!row)throw Error("Missing selected rank node "+k);work.push(...row.parents);}
same("all78 nodes reachable from selected roots",reachable.size,78);
textSame("reused row checker definition",body("rankProvider","checkRow","def"),"(pred p).all (checkBelow tree r)");
textSame("reused CheckedRows definition",body("rankProvider","CheckedRows","def"),"tree.All (fun p r => checkRow tree pred p r = true)");
textSame("reused RankTree.All definition",body("rankProvider","RankTree.All","def"),
 "| .empty => True | .node _ p r left right => left.All P ∧ P p r ∧ right.All P");
textSame("reused word-code definition",body("rankProvider","wordCode","def"),"w.foldl (fun a d => 19*a+d) 1");
textSame("reused initial checker definition",body("rankProvider","checkInitial","def"),
 "match lookup tree p with | none => false | some r => decide (r ≤ bound)");
textSame("public checked_rows contract",sig("certificateSource","checked_rows").returnType,
 "CheckedRows rankTree SevenColumn.prefixPredecessors");
const cb=body("certificateSource","checked_rows"),cm=cb.match(/^by\s+change\s+([\s\S]+?)\s+exact\s+([\s\S]+)$/);
check("complete changed proposition and proof structure",!!cm,{source:I.files.certificateSource.pin.git_blob});
sameDigest("complete78-node RankTree.All proposition",propAST(cm[1]),expectedProp(treeValue));
const proof=proofAST(cm[2]);let proofLeaves=0;
function inspectProof(t,x,path){
 if(!t){same("empty proof branch "+path,x,{true:true});return;}
 check("present proof node "+path,!!x&&!!x.row,{row:x&&x.row});
 same("row binding "+path,x.row,"row_"+nodeMap.get(key(t.word)).index);proofLeaves++;
 inspectProof(t.left,x.left,path+"L");inspectProof(t.right,x.right,path+"R");
}
inspectProof(treeValue,proof,"R");same("all78 proof rows covered",proofLeaves,78);
textSame("public initials contract",sig("certificateSource","checked_initials").returnType,
 "excludedJ.all (checkInitial rankTree 4) = true");
textSame("public initials proof",body("certificateSource","checked_initials"),"by decide");
textSame("checkInitial_sound exact reused type",sig("rankProvider","checkInitial_sound").source_type,
 "{tree : RankTree} {p : Word} {bound : Nat} (h : checkInitial tree bound p = true) : ∃ r, lookup tree p = some r ∧ r ≤ bound");
textSame("exact reused full12 actual bridge",sig("bridge","numeric196_time_le_rank").source_type,
 "(tree : RankTree) (k : Nat) (hk1 : 1 ≤ k) (hk24 : k ≤ 24) (hRows : CheckedRows tree SevenColumn.prefixPredecessors) (t : Nat) (ht : 50 ≤ t) (d : Nat → Nat) (L : Nat) (hd : Canonical (orbit 196 t) d L) (r : Nat) (hRank : lookup tree (wordPrefix (columnSum d L) k) = some r) : t - 50 ≤ r");
same("exact reused full12 argument order",sig("bridge","numeric196_time_le_rank").names,
 ["tree","k","hk1","hk24","hRows","t","ht","d","L","hd","r","hRank"]);
textSame("new actual full5 endpoint type",sig("certificateSource","numeric196_after55_no_low_first_J").source_type,
 "(t : Nat) (ht : 55 ≤ t) (d : Nat → Nat) (L : Nat) (hd : Canonical (orbit 196 t) d L) : wordPrefix (columnSum d L) 6 ∉ excludedJ");
textSame("new actual full5 proof complete",body("certificateSource","numeric196_after55_no_low_first_J"),
 "by intro hroot have hc := (List.all_eq_true.mp checked_initials) (wordPrefix (columnSum d L) 6) hroot obtain ⟨r, hr, hr4⟩ := checkInitial_sound hc have htime := Actual196VariableWidthRank.numeric196_time_le_rank rankTree 6 (by omega) (by omega) checked_rows t (by omega) d L hd r hr omega");
recordCall("numeric196_after55/checkInitial_sound",["hc"],["checkInitial rankTree 4 (wordPrefix (columnSum d L) 6) = true"]);
recordCall("numeric196_after55/full12 bridge",
 ["rankTree","6","by omega","by omega","checked_rows","t","by omega","d","L","hd","r","hr"],
 ["RankTree","Nat","1≤6","6≤24","CheckedRows rankTree SevenColumn.prefixPredecessors","Nat","50≤t from55≤t","Nat→Nat","Nat","Canonical (orbit196 t) d L","Nat","lookup rankTree (wordPrefix (columnSum d L) 6)=some r"]);
same("constant k positive",1<=6,true);same("constant k at most24",6<=24,true);
const affine={variables:["t","s=t−50","r"],inequalities:[
 {name:"ht55",coefficients:[1,0,0,-55]},
 {name:"htime",coefficients:[0,-1,1,0]},
 {name:"hr4",coefficients:[0,0,-1,4]}],
 equation:{name:"Nat subtraction after t≥50",coefficients:[-1,1,0,50]},
 multipliers:[1,1,1,1],qualification:"55≤t supplies50≤t, hence s=t−50 is equivalent to s−t+50=0."};
const affineSum=Array.from({length:4},(_,i)=>affine.inequalities.reduce((n,x)=>n+x.coefficients[i],0)+affine.equation.coefficients[i]);
same("all-Nat final contradiction certificate",affineSum,[0,0,0,-1]);
same("time50 antecedent is weaker by5",55-50,5);
let auditCount=0;const namedAudit=A.replace(/^example\b/gm,()=>"theorem audit_"+auditCount++);
same("certificate complete imported examples",auditCount,3);
same("certificate audit sole import",Array.from(A.matchAll(/^import (.+)$/gm),m=>m[1]),
 ["P196.Direct196Nongrowth.FirstJSixColumnLowTailCertificate"]);
const endpoints=["checked_rows","checked_initials","numeric196_after55_no_low_first_J"],arity=[0,0,5];
for(let i=0;i<3;i++){
 const n=endpoints[i],s=sig("certificateSource",n),a=U.signature(namedAudit,"audit_"+i);
 same("source public arity "+n,s.names.length,arity[i]);
 same("imported public arity "+n,a.names.length,arity[i]);
 textSame("complete imported type "+n,s.source_type,a.source_type);
 const tail=namedAudit.slice(a.end+2),cut=tail.search(/\n(?=theorem audit_|#print\b)/),rhs=(cut>=0?tail.slice(0,cut):tail).trim();
 textSame("complete imported application "+n,rhs,n+(i===2?" t ht d L hd":""));
 recordCall("imported "+n,i===2?["t","ht","d","L","hd"]:[],i===2?["Nat","55≤t","Nat→Nat","Nat","Canonical(orbit196 t)dL"]:[]);
}
same("certificate source axiom queries",Array.from(S.matchAll(/^#print axioms (.+)$/gm),m=>m[1]),endpoints);
same("certificate fully qualified imported axiom queries",Array.from(A.matchAll(/^#print axioms (.+)$/gm),m=>m[1]),
 endpoints.map(n=>"Direct196Nongrowth.FirstJSixColumnLowTailCertificate."+n));
same("no new execution beyond selected comparison",
 [I.scope.descendant_constructor_execution,I.scope.full_six_producer_execution,I.scope.old_five_inverse_execution,I.scope.graph_producer_execution,I.scope.certificate_builder_execution,I.scope.old_rank_replay,I.scope.old_review_replay,I.scope.native,I.scope.host,I.scope.initial_ten_comparison_replay,I.scope.bridge277_comparison_replay],
 [0,0,0,0,0,0,0,0,0,0,0]);
same("selected source/audit unchanged",[I.scope.source_changes,I.scope.audit_changes],[0,0]);
finding("Exact78-node finite certificate","The new tree contains78 unique six-column nodes and98 exact predecessor edges. All nodes are new certificate rows; no old rank leaf or five-column width-conflict shortcut is used.");
finding("Only seven selected roots","The excluded list is exactly first-J tails0..6. Each has rank4. The saved roots7/8/9 remain open and are absent from the exclusion theorem.");
finding("Two exact row suppliers","Every private row proof selects one complete predecessor list from the initial-ten or new256 table, always through the actual frontierRows declaration. The source, saved data and frozen input agree at every selection.");
finding("Strict rank closure","Every predecessor is present in the same tree with strictly smaller rank. The displayed ranks match the saved graph data and the exact selected finite heights; every node is reachable from a selected root.");
finding("Complete CheckedRows proof","The changed proposition is exactly RankTree.All for the selected tree. Its nested proof tuple binds all78 row_i declarations at the correct tree positions, including every empty branch.");
finding("Exact actual-time bridge","The reused277-reviewed full12 endpoint has conclusion t−50≤r. The new full5 theorem preserves the SAME canonical d,L,t, passes k6 with1≤6≤24, and derives50≤t internally from55≤t.");
finding("All-Nat threshold certificate","At t≥55, the Nat subtraction is justified by t≥50. Combining t−50≤r with r≤4 produces the explicit affine contradiction−1≥0. The threshold is55, with no substituted t≤r claim.");
finding("Full imported audit","The certificate audit retains all three complete0/0/5 types and applications and all fully qualified axiom queries. The descendant table retains full0/4/4 audits separately.");
finding("No mathematical producer replay","The descendant constructor, graph producer, source builder, full six-column inverse, old five-column inverse, orbit50 proof, rank induction and prior comparisons are not executed.");
finding("Source-only and custody qualifications","This is one independent selected source/data/API/extension comparison. Native compilation and current Long196 object compatibility remain unbound; no actual admission or full-word realization is transferred from reused receipts.");
return {
 schema:"verification387-six-descendant-low-tail-independent-report-v1",
 status:"PASS_SOURCE_DATA_API_EXTENSION_RANK_ONLY_UNCOMPILED",reviewer:387,author:370,claim:I.task,
 summary:{checks:checks.length,findings:findings.length,
 descendant_rows:256,parent_entries:413,nongrowing_entries:302,growing_entries:111,empty_rows:44,pending_rows:140,
 cached_five_rows:489,recovered_base_targets:95,saved_fixed_parents:187,fixed_word_transitions:fixedTransitions,fixed_word_binary_choices:binaryChoices,
 new_local_patterns:19,new_local_pair_assignments:localAssignments,
 certificate_nodes:78,certificate_edges:98,excluded_roots:7,root_rank:4,time_threshold:55,
 table_arities:[0,4,4],certificate_arities:[0,0,5],bridge_arity:12,
 reviewed_calls:calls.length,explicit_call_operands:calls.reduce((n,c)=>n+c.explicit_arity,0),new_affine_certificates:1,
 selected_comparisons:1,failed_comparisons:0,source_changes:0,audit_changes:0,
 descendant_constructor_execution:0,full_six_producer_execution:0,old_five_inverse_execution:0,graph_producer_execution:0,certificate_builder_execution:0,
 old_rank_replay:0,old_review_replay:0,native:0,host:0},
 selected:I.selected,checks,findings,calls,selected_rows:selectedRows,rank_edges:edges,
 fixed_port_paths:portPaths,local_extension_patterns:localCaseGroups,extension_rows:extensionRows,affine_certificate:affine,
 reused_receipts:I.reused_receipts,completeness_argument:I.completeness_argument,limitations:I.limitations,
 authorship_disclosure:I.authorship_disclosure
};
}
