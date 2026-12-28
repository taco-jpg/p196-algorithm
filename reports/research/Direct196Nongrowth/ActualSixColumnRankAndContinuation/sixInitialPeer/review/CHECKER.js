function review(I,H,U) {
"use strict";
const checks=[],findings=[],calls=[],edges=[],selectedRows=[];
const norm=s=>s.replace(/\s+/g,"");
const canon=x=>x===null||typeof x!=="object"?JSON.stringify(x):Array.isArray(x)?"["+x.map(canon).join(",")+"]":"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+canon(x[k])).join(",")+"}";
const eq=(a,b)=>canon(a)===canon(b);
function check(label,ok,evidence){const v={number:checks.length+1,label,status:ok?"PASS":"FAIL",evidence};checks.push(v);if(!ok){const e=new Error(label);e.reviewReport={schema:"verification387-initial-six-column-independent-report-v1",status:"FAIL_REVIEW_INCOMPLETE",checks,findings,calls,selectedRows,edges};throw e;}return true;}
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
 same(module+" saved status",res.status,"COMPUTATIONAL_LEAN_TABLE_PENDING");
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

for(const [id,f] of Object.entries(I.files)){
 const pin=H.textPin(f.raw);
 for(const field of ["bytes","sha256","git_blob"])same(id+" "+field,pin[field],f.pin[field]);
}
same("exact selected source",I.files.source.pin.git_blob,"6515ac965543691edc59b95180601a67e7db9c0f");
same("exact selected audit",I.files.audit.pin.git_blob,"60176333a32b0c5ecdadfc7f9dc3f182c2288e26");
same("exact saved extension result",I.files.result.pin.git_blob,"4369bf8d8e59996889b6f24fca7dc582e01f4e85");
const T=reviewTable("source","audit","result","FirstJSixColumnPredecessors",[3,15],10,50);
const R=T.result,X=JSON.parse(raw("input")),B=JSON.parse(raw("oldFourteenResult"));
same("source definitions",Array.from(raw("source").matchAll(/^def (\w+)/gm),m=>m[1]),["frontierRows","frontierTargets","frontierPairs"]);
same("source private theorem inventory",Array.from(raw("source").matchAll(/^private theorem (\w+)/gm),m=>m[1]),["checked_parent_outer"]);
same("source exact options",Array.from(raw("source").matchAll(/^set_option (.+)$/gm),m=>m[1]),["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"]);
same("source open namespace",Array.from(raw("source").matchAll(/^open (.+)$/gm),m=>m[1]),["SevenColumn"]);
same("audit open namespaces",Array.from(raw("audit").matchAll(/^open (.+)$/gm),m=>m[1]),["SevenColumn","Direct196Nongrowth.FirstJSixColumnPredecessors"]);
same("exact previous saved result pin",X.baseResult,I.files.oldFourteenResult.pin.git_blob);
same("exact previous source pin",X.baseSource,I.files.oldFourteen.pin.git_blob);
same("correct old table definition selector",X.baseRowsDefinition,"fourteenRows");
const oldLiteral=literal(body("oldFourteen","fourteenRows","def"));
const selectedOld=oldLiteral.filter(x=>eq(x[0],X.base.target)),selectedSaved=B.rows.filter(x=>eq(x.target,X.base.target));
same("one selected old source row",selectedOld.length,1);
same("one selected old saved row",selectedSaved.length,1);
same("old selected target",X.base.target,[6,13,13,10,14]);
same("old selected complete ordered parents",selectedOld[0][1],X.base.predecessors);
same("saved old row exact nongrowing parents",selectedSaved[0].nonOverflow,X.base.nonOverflow);
same("saved old row exact growing parents",selectedSaved[0].overflow,X.base.overflow);
same("saved old row exact complete ordered parents",selectedSaved[0].predecessors,X.base.predecessors);
same("old parent groups preserve order",X.base.nonOverflow.concat(X.base.overflow),X.base.predecessors);
same("all saved parent count",X.base.predecessors.length,5);
same("root input tails",X.tails,[0,1,2,3,4,5,6,7,8,9]);
same("root input status",X.status,"FROZEN_BEFORE_FIRST_EXTENSION");
same("base result identity",R.baseTarget,X.base.target);
same("prior source-data review identity",I.files.previous2076.pin.git_blob,"d4bd139a036aecc04fa5185b5748c1081bf2d8e8");
same("prior review status",JSON.parse(raw("previous2076")).status,"CLOSED_SOURCE_DATA_API_ONLY_UNCOMPILED");
textSame("provider carry definition",body("inverse","carry","def"),"(a + x) / 10");
textSame("provider lowDigit definition",body("inverse","lowDigit","def"),"(a + x) % 10");
textSame("provider nongrowing transition and range order",body("inverse","noOverflowPred","def"),
 "| [], _, _ => [[]] | v :: p, x, y => (List.range 19).flatMap fun a => (List.range 2).flatMap fun z => if carry a z = y ∧ v = lowDigit a x + lowDigit a z then (noOverflowPred p (carry a x) z).map (a :: ·) else []");
textSame("provider growing transition and terminal rule",body("inverse","overflowTailPred","def"),
 "| [], a, _, y => if (List.range 2).any (fun z => carry a z == y) then [[]] else [] | v :: p, prev, x, y => (List.range 19).flatMap fun a => (List.range 2).flatMap fun z => if carry prev z = y ∧ v = lowDigit a x + lowDigit prev z then (overflowTailPred p a (carry a x) z).map (a :: ·) else []");
textSame("provider growing first coefficient",body("inverse","overflowFirst","def"),"if v ≤ 9 then v + 9 else 9");
textSame("provider growing entry condition and order",body("inverse","overflowPred","def"),
 "| [] => [] | v :: p => if 0 < v ∧ v ≤ 10 then let a := overflowFirst v (overflowTailPred p a (carry a 0) 1).map (a :: ·) else []");
textSame("provider full prefix union and positive filter",body("inverse","prefixPredecessors","def"),
 "(noOverflowPred p 0 0).filter (fun s => 0 < s.headD 0) ++ overflowPred p");
same("provider only imports Std",Array.from(raw("inverse").matchAll(/^import (.+)$/gm),m=>m[1]),["Std"]);
same("port witness count",I.fixed_port_witnesses.length,5);
const carry=(a,z)=>Math.floor((a+z)/10),digit=(a,z)=>(a+z)%10;
const portPaths=[];
let fixedTransitions=0,binaryPortChecks=0;
for(let n=0;n<I.fixed_port_witnesses.length;n++){
 const W=I.fixed_port_witnesses[n],growing=W.mode==="growing";
 same("fixed parent "+n,W.parent,X.base.predecessors[n]);
 same("fixed parent mode "+n,W.mode,n===0?"nongrowing":"growing");
 same("fixed parent width "+n,W.parent.length,5);
 check("fixed parent positive outer "+n,W.parent[0]>0,{head:W.parent[0]});
 same("fixed port path length "+n,W.z_sequence.length,5-W.start);
 if(growing){
  same("growing outer coefficient "+n,W.parent[0],15);
  same("growing target entry "+n,X.base.target[0],6);
  same("growing initial lower "+n,W.initial_x,carry(15,0));
  same("growing initial reflected "+n,W.initial_y,1);
 }
 let x=W.initial_x,y=W.initial_y;const steps=[];
 for(let k=0;k<W.z_sequence.length;k++){
  const i=W.start+k,z=W.z_sequence[k],a=W.parent[i],previous=growing?W.parent[i-1]:a;
  const options=[0,1].filter(bit=>{binaryPortChecks++;return carry(previous,bit)===y&&digit(a,x)+digit(previous,bit)===X.base.target[i];});
  same("fixed parent "+n+" position "+i+" unique binary witness",options,[z]);
  const nextX=carry(a,x);
  steps.push({position:i,current:a,previous,lower_in:x,reflected_in:y,selected_reflected_next:z,lower_next:nextX,target:X.base.target[i]});
  x=nextX;y=z;fixedTransitions++;
 }
 same("fixed parent "+n+" terminal lower",x,W.expected_x);
 same("fixed parent "+n+" terminal reflected",y,W.expected_y);
 const terminal=growing?[0,1].filter(z=>carry(W.parent[4],z)===y):null;
 if(growing)same("fixed parent "+n+" retained growing terminal witness",terminal,[1]);
 same("saved recovered port "+n,R.ports[n],{mode:W.mode,parent:W.parent,x,y});
 portPaths.push({parent:W.parent,mode:W.mode,steps,terminal_lower:x,terminal_reflected:y,old_terminal_witnesses:terminal});
}
same("fixed-word transition count",fixedTransitions,21);
same("fixed-word binary checks",binaryPortChecks,42);
same("nongrowing retained distinct port",R.ports[0].x===1&&R.ports[0].y===1,true);
check("all growing retained ports identical",R.ports.slice(1).every(p=>p.x===0&&p.y===1&&p.parent[4]===9),{patterns:R.ports.slice(1)});
const localCases=[],nongrowingByTail=Array.from({length:10},()=>[]),growingByTail=Array.from({length:10},()=>[]);
for(const mode of ["nongrowing","growing"]){
 for(let a=0;a<=18;a++)for(let z=0;z<=1;z++){
  const ng=mode==="nongrowing",previous=ng?a:9,low=ng?1:0;
  const output=digit(a,low)+digit(previous,z);
  const reflectedOK=carry(previous,z)===1;
  const terminals=ng?null:[0,1].filter(u=>carry(a,u)===z);
  const accepted=reflectedOK&&output<=9&&(ng||terminals.length>0);
  const affineAccepted=ng?((a===9&&z===1)||(a>=10&&a<=14&&2*a+1+z-20<=9)):(z===1&&a>=9);
  same(mode+" extension a"+a+" z"+z+" exact affine branch",accepted,affineAccepted);
  if(accepted){
   const d=output,expectedA=ng?9+Math.floor((d+1)/2):(d===9?9:d+10);
   same(mode+" extension a"+a+" z"+z+" unique new coefficient",a,expectedA);
   same(mode+" extension a"+a+" z"+z+" reflected bit",z,ng?1-d%2:1);
   if(!ng)same("growing new terminal alternatives at a"+a,terminals,a===9?[1]:[0,1]);
   (ng?nongrowingByTail:growingByTail)[d].push({a,z,terminal_witnesses:terminals});
  }
  localCases.push({mode,a,z,previous,lower_in:low,required_reflected:1,output,reflectedOK,
   terminal_witnesses:terminals,accepted,affineAccepted});
 }
}
same("new local pair assignments",localCases.length,76);
const extensions=[];
for(let d=0;d<10;d++){
 same("tail "+d+" one complete nongrowing extension",nongrowingByTail[d].length,1);
 same("tail "+d+" one complete growing extension pattern",growingByTail[d].length,1);
 const ngA=nongrowingByTail[d][0].a,gA=growingByTail[d][0].a;
 const ng=X.base.nonOverflow.map(w=>w.concat(ngA)),gr=X.base.overflow.map(w=>w.concat(gA));
 same("tail "+d+" exact six target",R.rows[d].target,X.base.target.concat(d));
 same("tail "+d+" exact complete nongrowing row",R.rows[d].nonOverflow,ng);
 same("tail "+d+" exact complete growing row",R.rows[d].overflow,gr);
 same("tail "+d+" provider ordered whole row",R.rows[d].predecessors,ng.concat(gr));
 same("tail "+d+" exact source whole row",T.rows[d],[X.base.target.concat(d),ng.concat(gr)]);
 same("tail "+d+" no duplicate predecessor",new Set(R.rows[d].predecessors.map(w=>w.join(","))).size,5);
 extensions.push({tail:d,nongrowing_coefficient:ngA,nongrowing_reflected_next:nongrowingByTail[d][0].z,
  growing_coefficient:gA,growing_reflected_next:1,growing_terminal_witnesses:growingByTail[d][0].terminal_witnesses,
  nonOverflow:ng,overflow:gr});
}
same("saved nongrowing entry count",R.counts.nonOverflowEntries,10);
same("saved growing entry count",R.counts.overflowEntries,40);
same("saved recovered port count",R.counts.savedParentPortRecoveries,5);
same("saved constructor test count provenance",R.counts.newExtensionTests,1900);
same("saved construction count provenance",R.constructionExecutions,1);
same("saved no full inverse producer calls",[R.oldPrefixInverseCalls,R.newSixColumnProducerCalls,R.nativeInvocations],[0,0,0]);
same("exact new attained parent-head set",Array.from(new Set(T.rows.flatMap(r=>r[1].map(w=>w[0])))).sort((a,b)=>a-b),[3,15]);
same("constructor provenance identity",I.files.constructor.pin.git_blob,"3cce1639a89b37a24e032fe9c6ff07b898f2bb34");
same("review no producer or native execution",
 [I.scope.old_five_column_inverse_calls,I.scope.full_constructor_calls,I.scope.new_six_column_producer_calls,I.scope.builder_calls,I.scope.native,I.scope.host,I.scope.old_review_replay],
 [0,0,0,0,0,0,0]);
same("unchanged candidate source and audit",[I.scope.source_changes,I.scope.audit_changes],[0,0]);
finding("Exact selected scope","This review covers only the initial ten targets [6,13,13,10,14,d] for d=0..9. Descendant exploration and the actual supplier are outside its scope.");
finding("Saved five-column row reused","The five predecessor words, their order and mode partition exactly match the held Fourteen table and saved result. The prior2076 review is reused; the five-column inverse is not evaluated.");
finding("Unique retained carry paths","Direct equations on the five fixed supplied parent words validate 21 transitions and both binary possibilities at each transition. The nongrowing terminal port is (1,1); all four growing ports are (0,1) with previous coefficient9.");
finding("Truncation preserves completeness","Any six-column nongrowing path truncates to the saved five-column relation. For a growing path, its sixth reflected transition provides the terminal witness required by the truncated five-column relation. Unique fixed-prefix paths leave only the two new port equations.");
finding("Two new bounded extension contracts","The 38 coefficient/bit pairs for each of the two distinct port equations are classified once, for76 new local assignments. This does not execute the saved constructor, a five-column inverse, or the complete six-column producer.");
finding("Nongrowing extension formula","For each d=0..9, the unique nongrowing new coefficient is9+floor((d+1)/2), with reflected bit1-(d mod2). The d0 boundary is a9 with reflected bit1.");
finding("Growing extension and free terminal","For d0..8, the growing new coefficient is d+10; for d9 it is9. The sixth reflected bit is1. The terminal witness remains either0 or1 for coefficients10..18, while coefficient9 requires1; no free terminal bit is selected.");
finding("Exact list completeness and order","Each old parent has exactly one extension for each target tail. The inherited parent order, mode concatenation and nested range order therefore give exactly the listed fifty entries, with no duplicates.");
finding("Exact Lean table and outer set","All ten source rows and fifty entries match both the saved result and the independent extension contracts. There are10 nongrowing and40 growing entries, with exact parent-head set[3,15].");
finding("Full public and imported contracts","The selected source exposes only the three public0/4/4 endpoints. Every imported audit type and full application matches, and all three fully qualified axiom queries are present.");
finding("Source proof and import reuse","The membership proof is literal reuse of the reviewed table schema. The sole PrefixInverse import and its exact carry, digit, terminal, range-order and positive-outer definitions are read without replaying provider proofs.");
finding("Qualified computational provenance","The saved constructor records one execution and1900 extension tests; this independent review does not repeat it. The computational result and source remain uncompiled, and no full-word or actual-orbit realization is inferred.");
finding("One independent comparison","Input and checker are frozen for one selected comparison, with zero source/audit changes, inverse/constructor/builder/ancestor/native/host execution. All observed results and any failures must remain in the final reproduction.");
return {
 schema:"verification387-initial-six-column-independent-report-v1",
 status:"PASS_SOURCE_DATA_API_EXTENSION_ONLY_UNCOMPILED",reviewer:387,author:370,claim:I.task,
 summary:{checks:checks.length,findings:findings.length,target_rows:10,parent_entries:50,nongrowing_entries:10,growing_entries:40,
 public_arities:[0,4,4],reviewed_calls:calls.length,explicit_call_operands:calls.reduce((n,c)=>n+c.explicit_arity,0),
 fixed_parent_words:5,fixed_word_transitions:21,fixed_word_binary_checks:42,new_local_pair_assignments:76,
 selected_comparisons:1,failed_comparisons:0,source_changes:0,audit_changes:0,
 old_five_column_inverse_calls:0,full_constructor_calls:0,new_six_column_producer_calls:0,builder_calls:0,native:0,host:0,old_review_replay:0},
 selected:I.selected,checks,findings,calls,port_paths:portPaths,new_local_cases:localCases,extension_rows:extensions,
 completeness_argument:I.completeness_argument,qualifications:I.qualifications,
 reused:{old_table:I.files.oldFourteen.pin,old_result:I.files.oldFourteenResult.pin,prior2076:I.files.previous2076.pin,
 provider:I.files.inverse.pin,proof_schema:I.files.oldSixtySeven.pin},
 authorship_disclosure:I.authorship_disclosure
};
}
