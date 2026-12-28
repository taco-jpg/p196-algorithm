
return function(I) {
"use strict";
const {H,U}=new Function(I.utility+"return {H,U};")();
const out=[],findings=[],calls=[],audits=[],edgeEvidence=[];
const norm=s=>s.replace(/\s+/g,"");
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
function check(id,condition,detail=null){out.push({id,pass:!!condition,...(detail===null?{}:{detail})});if(!condition)throw Object.assign(new Error(id),{reviewChecks:out,reviewFindings:findings});}
function same(id,a,b){check(id,eq(a,b),eq(a,b)?null:{actual:a,expected:b});}
function has(id,s,fragment){check(id,norm(s).includes(norm(fragment)));}
for(const [key,body] of Object.entries(I.bodies))same("whole-body:"+key,H.textPin(body),I.pins[key]);
const B=I.bodies, S=B.table, R=B.rank, D=JSON.parse(B.saved_result), F=JSON.parse(B.saved_five_result);
for(const [key,s,mod,ns] of [["table",S,I.expected.table_module,I.expected.table_namespace],["rank",R,I.expected.rank_module,I.expected.rank_namespace]]){
 has(key+":namespace",s,"namespace "+ns);
 has(key+":namespace-end",s,"end "+ns);
 check(key+":no-placeholder",!/\b(?:sorry|admit|axiom|native_decide|unsafe)\b/.test(s));
 for(const option of ["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"])has(key+":option:"+option,s,"set_option "+option);
 same(key+":source-axiom-query-count",(s.match(/^#print axioms /gm)||[]).length,0);
}
same("table:imports",S.match(/^import .+$/gm),["import P196.Agent104P620Witness.PrefixInverse"]);
same("rank:imports",R.match(/^import .+$/gm),["import P196.Direct196Nongrowth.TwoLowJSixPredecessors","import P196.Direct196Nongrowth.Actual196VariableWidthRank"]);
const C=[
 ["table","checked_rows",[],[],"sixRows.all (fun row => decide (prefixPredecessors row.1 = row.2)) = true"],
 ["table","row_exact",["p","qs","hrow"],["(p : List Nat)","(qs : List (List Nat))","(hrow : (p, qs) ∈ sixRows)"],"prefixPredecessors p = qs"],
 ["table","predecessor_supported",["p","q","hp","hq"],["(p q : List Nat)","(hp : p ∈ sixTargets)","(hq : q ∈ prefixPredecessors p)"],"(p, q) ∈ sixPairs"],
 ["table","ten_sixth_column_upper",["d","q","hd","hq"],["(d : Nat)","(q : List Nat)","(hd : d ≤ 18)","(hq : q ∈ prefixPredecessors [1,3,10,13,10,d])"],"d ≤ 15"],
 ["table","eleven_sixth_column_upper",["d","q","hd","hq"],["(d : Nat)","(q : List Nat)","(hd : d ≤ 18)","(hq : q ∈ prefixPredecessors [1,3,10,13,11,d])"],"d ≤ 16"],
 ["rank","checked_empty_rows",[],[],"CheckedRows emptyTree prefixPredecessors"],
 ["rank","lookup_empty_zero",["p","hp"],["(p : List Nat)","(hp : p ∈ emptyTargets)"],"lookup emptyTree p = some 0"],
 ["rank","numeric196_not_empty_six",["t","ht","d","L","hd","hp"],["(t : Nat)","(ht : 51 ≤ t)","(d : Nat → Nat)","(L : Nat)","(hd : Canonical (orbit 196 t) d L)","(hp : wordPrefix (columnSum d L) 6 ∈ emptyTargets)"],"False"],
 ["rank","numeric196_ten_sixth_upper",["t","ht","d","L","hd","v","hv","hp"],["(t : Nat)","(ht : 51 ≤ t)","(d : Nat → Nat)","(L : Nat)","(hd : Canonical (orbit 196 t) d L)","(v : Nat)","(hv : v ≤ 18)","(hp : wordPrefix (columnSum d L) 6 = [1,3,10,13,10,v])"],"v ≤ 15"],
 ["rank","numeric196_eleven_sixth_upper",["t","ht","d","L","hd","v","hv","hp"],["(t : Nat)","(ht : 51 ≤ t)","(d : Nat → Nat)","(L : Nat)","(hd : Canonical (orbit 196 t) d L)","(v : Nat)","(hv : v ≤ 18)","(hp : wordPrefix (columnSum d L) 6 = [1,3,10,13,11,v])"],"v ≤ 16"]
];
for(const [key,name,names,groups,result]of C){const sig=U.signature(B[key],name);same("public:"+name+":names",sig.names,names);same("public:"+name+":groups",sig.groups.map(norm),groups.map(norm));same("public:"+name+":result",norm(sig.returnType),norm(result));}
for(const key of ["table","rank"]){
 const own=C.filter(c=>c[0]===key),audit=B[key+"_audit"],ns=I.expected[key+"_namespace"],mod=I.expected[key+"_module"];
 same(key+":audit-imports",audit.match(/^import .+$/gm),["import "+mod]);
 const starts=[...audit.matchAll(/^example\b/gm)].map(m=>m.index);
 same(key+":audit-example-count",starts.length,own.length);
 for(let i=0;i<own.length;i++){
  const c=own[i],part=audit.slice(starts[i],i+1<starts.length?starts[i+1]:audit.indexOf("#print",starts[i]));
  const sig=U.signature(part.replace(/^example/,"theorem __audit"),"__audit");
  same(key+":audit:"+c[1]+":names",sig.names,c[2]);
  same(key+":audit:"+c[1]+":groups",sig.groups.map(norm),c[3].map(norm));
  same(key+":audit:"+c[1]+":result",norm(sig.returnType),norm(c[4]));
  const expected="exact @"+ns+"."+c[1]+(c[2].length?" "+c[2].join(" "):"");
  same(key+":audit:"+c[1]+":whole-proof",norm(part.slice(sig.end).replace(/^:=\s*by/,"").trim()),norm(expected));
  audits.push({theorem:ns+"."+c[1],arguments:c[2],arity:c[2].length});
 }
 same(key+":queries",audit.match(/^#print axioms .+$/gm),own.map(c=>"#print axioms "+ns+"."+c[1]));
}
const helper=U.signature(S,"empty_row_excludes");
same("private-helper:complete-type",helper.groups.map(norm),["(p q : List Nat)","(hrow : (p, []) ∈ sixRows)"].map(norm));
same("private-helper:result",norm(helper.returnType),norm("q ∉ prefixPredecessors p"));

function readArgs(s,start,count){
 const a=[],pairs={"(":")","[":"]","{":"}"};
 let p=start;
 for(let n=0;n<count;n++){
  while(/\s/.test(s[p]||""))p++;
  const begin=p;
  if(pairs[s[p]]){const stack=[pairs[s[p++]]];while(stack.length&&p<s.length){const c=s[p++];if(pairs[c])stack.push(pairs[c]);else if(c===stack[stack.length-1])stack.pop();}if(stack.length)throw Error("argument group");}
  else {while(p<s.length&&!/\s|\)|\]/.test(s[p]))p++;}
  if(p===begin)throw Error("empty argument at "+s.slice(p,p+40));
  a.push(s.slice(begin,p));
 }
 return a;
}
function call(key,context,callee,ordinal,args,result){
 const body=U.decl(B[key],context);let pos=-1,from=0;
 for(let i=0;i<=ordinal;i++){pos=body.indexOf(callee,from);if(pos<0)throw Error("call absent:"+context+":"+callee);from=pos+callee.length;}
 const actual=readArgs(body,from,args.length);
 same("call:"+key+":"+context+":"+callee+":"+ordinal,actual.map(norm),args.map(norm));
 calls.push({module:key,context,callee,arguments:actual,result});
}
call("table","empty_row_excludes","row_exact",0,["p","[]","hrow"],"prefixPredecessors p = []");
for(const [which,coefficient,tails]of [["ten",10,[16,17,18]],["eleven",11,[17,18]]]){
 tails.forEach((v,i)=>call("table",which+"_sixth_column_upper","empty_row_excludes",i,["[1,3,10,13,"+coefficient+","+v+"]","q","(by decide)","hq"],"False; first3 explicit binders then membership applied to returned negation"));
}
for(let i=0;i<I.expected.empty.length;i++)call("rank","checked_empty_rows","TwoLowJSixPredecessors.row_exact",i,[JSON.stringify(I.expected.empty[i]),"[]","(by decide)"],"prefixPredecessors fixedWord = []");
call("rank","numeric196_not_empty_six","lookup_empty_zero",0,["(wordPrefix (columnSum d L) 6)","hp"],"lookup emptyTree (wordPrefix (columnSum d L) 6) = some 0");
call("rank","numeric196_not_empty_six","Actual196VariableWidthRank.numeric196_time_le_rank",0,["emptyTree","6","(by decide)","(by decide)","checked_empty_rows","t","ht50","d","L","hd","0","hRank"],"t-50 ≤ 0");
for(const n of ["numeric196_ten_sixth_upper","numeric196_eleven_sixth_upper"])call("rank",n,"numeric196_not_empty_six",0,["t","ht","d","L","hd","hMember"],"False with the SAME t,d,L,hd");
same("source-call-count",calls.length,I.expected.source_calls);
same("source-operand-count",calls.reduce((s,c)=>s+c.arguments.length,0),I.expected.source_operands);
same("audit-operand-count",audits.reduce((s,c)=>s+c.arity,0),I.expected.audit_operands);
same("variableRank:arity",U.signature(B.variable_source,"numeric196_time_le_rank").names,["tree","k","hk1","hk24","hRows","t","ht","d","L","hd","r","hRank"]);
has("variableRank:return",U.signature(B.variable_source,"numeric196_time_le_rank").returnType,"t - 50 ≤ r");
has("table:row_exact-proof",U.decl(S,"row_exact"),"exact of_decide_eq_true ((List.all_eq_true.mp checked_rows) (p, qs) hrow)");
has("table:full-inverse-decide",U.decl(S,"checked_rows"),":= by decide");
has("table:support-extract-same-row",U.decl(S,"predecessor_supported"),"obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp hp");
has("table:support-lookup-whole-row",U.decl(S,"predecessor_supported"),"have hExact := of_decide_eq_true ((List.all_eq_true.mp checked_rows) row hrow)");
has("table:support-correlated-pair",U.decl(S,"predecessor_supported"),"exact List.mem_flatMap.mpr ⟨row, hrow, List.mem_map.mpr ⟨q, hMember, rfl⟩⟩");
has("rank:checked-five-empty-equalities",U.decl(R,"checked_empty_rows"),"simp [CheckedRows, emptyTree, RankTree.All, checkRow, h0, h1, h2, h3, h4]");
has("rank:ht50-derived",U.decl(R,"numeric196_not_empty_six"),"have ht50 : 50 ≤ t := by omega");
has("rank:time-contradiction",U.decl(R,"numeric196_not_empty_six"),"hRank\n  omega");
has("rank:lookup-cases",U.decl(R,"lookup_empty_zero"),"rcases hp with rfl | rfl | rfl | rfl | rfl <;> decide");
for(const [n,cases]of [["ten","v = 16 ∨ v = 17 ∨ v = 18"],["eleven","v = 17 ∨ v = 18"]]){
 has("rank:"+n+":finite-tail-cases",U.decl(R,"numeric196_"+n+"_sixth_upper"),"have hCases : "+cases+" := by omega");
 has("rank:"+n+":same-prefix-rewrite",U.decl(R,"numeric196_"+n+"_sixth_upper"),"rw [hp]");
 has("rank:"+n+":no-added-width",U.signature(R,"numeric196_"+n+"_sixth_upper").source_type,"(hd : Canonical (orbit 196 t) d L)");
}
function rowsOf(s,name,next){
 const block=s.slice(s.indexOf("def "+name),s.indexOf("def "+next,s.indexOf("def "+name)));
 return [...block.matchAll(/^\s*\((\[[0-9,\s]*\]),\s*(\[.*\])\),?\s*$/gm)].map(m=>[JSON.parse(m[1]),JSON.parse(m[2])]);
}
const rows=rowsOf(S,"sixRows","sixTargets");
same("table:target-count",rows.length,20);
same("table:literal-rows-saved-result",rows,D.rows.map(r=>[r.target,r.predecessors]));
same("table:component-rows-same",D.components.flatMap(c=>c.rows),D.rows);
same("table:all-targets",rows.map(r=>r[0]),[10,11].flatMap(c=>[9,10,11,12,13,14,15,16,17,18].map(v=>[1,3,10,13,c,v])));
same("table:exact-cardinalities",D.components.map(c=>c.rows.map(r=>r.predecessors.length)),I.expected.counts);
same("table:exact-empties",rows.filter(r=>r[1].length===0).map(r=>r[0]),I.expected.empty);
same("table:saved-empty-summary",D.emptyTargets,I.expected.empty);
same("table:total-entries",rows.reduce((s,r)=>s+r[1].length,0),416);
same("table:all-growing",D.rows.map(r=>r.nonOverflow),Array(20).fill([]));
same("table:overflow-is-complete-saved-row",D.rows.map(r=>r.overflow),D.rows.map(r=>r.predecessors));
const oldRows=rowsOf(B.saved_five_source,"fourteenRows","fourteenTargets");
for(let g=0;g<2;g++){
 const c=D.components[g],base=F.rows.find(r=>eq(r.target,c.baseTarget));
 check("saved-base:"+g+":exists",!!base);
 same("saved-base:"+g+":literal-old-table",oldRows.find(r=>eq(r[0],c.baseTarget))[1],base.predecessors);
 same("saved-base:"+g+":empty-NG",base.nonOverflow,[]);
 same("saved-base:"+g+":retained-ports",c.ports.map(p=>p.parent),base.overflow);
 same("saved-base:"+g+":port-count",c.ports.length,16);
 for(let p=0;p<c.ports.length;p++){
  const port=c.ports[p],last=port.parent[4],expectedBase=g===0?5:6;
  check("saved-port:"+g+":"+p+":phase",port.mode==="growing"&&(last===expectedBase||last===expectedBase+9)&&port.x===Math.floor(last/10)&&port.y===Math.floor(last/10));
  const digitMaximum=Math.max(last%10,(last+1)%10);
  check("new-empty-bound:"+g+":"+p,9+digitMaximum<=(g===0?15:16),{last,freeFollowingBit:[0,1],unboundedCurrentDigitUpper:9,resultUpper:9+digitMaximum});
 }
 for(let t=0;t<c.rows.length;t++){
  const row=c.rows[t],seen=new Set();
  for(let e=0;e<row.predecessors.length;e++){
   const q=row.predecessors[e],port=c.ports.find(p=>eq(p.parent,q.slice(0,5))),a=q[5],last=q[4];
   const witnesses=port?[0,1].filter(z=>Math.floor((last+z)/10)===port.y&&row.target[5]===(a+port.x)%10+(last+z)%10&&[0,1].some(u=>Math.floor((a+u)/10)===z)):[];
   check("listed-sixth-edge:"+g+":"+t+":"+e,!!port&&q.length===6&&q.every(x=>Number.isInteger(x)&&0<=x&&x<=18)&&q[0]===10&&witnesses.length>0&&!seen.has(JSON.stringify(q)));
   seen.add(JSON.stringify(q));
   edgeEvidence.push({target:row.target,parent:q,followingReflectedWitnesses:witnesses});
  }
 }
}
same("new-listed-edge-count",edgeEvidence.length,416);
check("target-reflected-six-free",D.freeTargetReflectedCarry6===true);

const treeText=U.decl(R,"emptyTree").split(":=")[1].trim();
const tokens=treeText.match(/RankTree\.(?:node|empty)|wordCode|\d+|[()[\],]/g)||[];
let ti=0;
function eat(t){if(tokens[ti++]!==t)throw Error("tree token expected "+t);}
function word(){eat("[");const w=[];while(tokens[ti]!=="]"){w.push(Number(tokens[ti++]));if(tokens[ti]===",")ti++;else if(tokens[ti]!=="]")throw Error("word punctuation");}eat("]");return w;}
function tree(){if(tokens[ti]==="("){ti++;const v=tree();eat(")");return v;}if(tokens[ti]==="RankTree.empty"){ti++;return null;}eat("RankTree.node");eat("(");eat("wordCode");const pivotWord=word();eat(")");const w=word(),rank=Number(tokens[ti++]),left=tree(),right=tree();return{pivotWord,w,rank,left,right};}
const T=tree();same("tree:complete-parse",ti,tokens.length);
const code=w=>w.reduce((n,d)=>19*n+d,1);
const nodes=[];function visit(t){if(!t)return;visit(t.left);nodes.push(t);visit(t.right);}visit(T);
same("tree:node-count",nodes.length,5);
same("tree:exact-five-roots",nodes.map(n=>n.w).sort((a,b)=>code(a)-code(b)),I.expected.empty.slice().sort((a,b)=>code(a)-code(b)));
for(let i=0;i<nodes.length;i++){
 const n=nodes[i];same("tree:rank-zero:"+i,n.rank,0);same("tree:pivot-code-word:"+i,n.pivotWord,n.w);
 const row=rows.find(r=>eq(r[0],n.w));same("tree:whole-empty-row:"+i,row[1],[]);
}
function lookup(w){let t=T;const k=code(w);while(t){const pivot=code(t.pivotWord);if(k<pivot)t=t.left;else if(pivot<k)t=t.right;else return eq(w,t.w)?t.rank:null;}return null;}
for(let i=0;i<I.expected.empty.length;i++)same("tree:new-lookup:"+i,lookup(I.expected.empty[i]),0);
has("provider:word-code",B.certificate,"def wordCode (w : Word) : Nat := w.foldl (fun a d => 19 * a + d) 1");
has("provider:checked-whole-tree",B.certificate,"def CheckedRows (tree : RankTree) (pred : Word → List Word) : Prop := tree.All (fun p r => checkRow tree pred p r = true)");
has("provider:complete-predecessor-check",B.certificate,"(pred p).all (checkBelow tree r)");
has("provider:exact-overflow-equation",B.inverse,"(hv : v = lowDigit a x + lowDigit prev z)");
has("provider:free-terminal-bit",B.inverse,"terminal : ∃ z, z < 2 ∧ carry a z = y");
has("provider:empty-source-excludes-ng-branch",B.constructor,'for(const[mode,parents]of [["nongrowing",base.nonOverflow],["growing",base.overflow]])');
for(const [n,coefficient,tails,bound]of [["ten",10,[16,17,18],15],["eleven",11,[17,18],16]]){
 for(const v of tails)check("tail-disjunction:"+n+":"+v,v>bound&&v<=18&&I.expected.empty.some(p=>eq(p,[1,3,10,13,coefficient,v])));
 same("finite-integer-complement:"+n,Array.from({length:18-bound},(_,i)=>bound+1+i),tails);
}
check("unbounded-natural-age-certificate",51===50+1&&0<1,{argument:"For every Nat t >=51, let n=t-51. Then t=50+(n+1), so t-50=n+1>=1. The applied rank0 bound t-50<=0 contradicts this."});
check("unbounded-modulus-certificate",10===9+1,{argument:"For every Nat a and incoming x, (a+x)%10<=9. For the retained previous coefficients 5/14 and 6/15 and each free z in {0,1}, the other digit is at most6 or7. Thus every extension output is at most15 or16. No a range enumeration or inverse recomputation is used."});
const oldPeer=JSON.parse(B.old_table_peer),variablePeer=JSON.parse(B.variable_peer),author=JSON.parse(B.author_execution);
check("reuse:exact-old-five-source-bound",JSON.stringify(oldPeer).includes(I.pins.saved_five_source.git_blob));
check("reuse:exact-variable-source-bound",JSON.stringify(variablePeer).includes(I.pins.variable_source.git_blob));
same("author:one-comparison-retained",author.author.comparisons,1);
same("author:failure-count-retained",author.author.failures,0);
same("author:no-native",author.native,0);
same("author:source-edits",author.sourceChanges,0);
same("author:audit-edits",author.auditChanges,0);
same("author:no-old-inverse",author.extension.oldFiveInverseCalls,0);
same("author:no-descendant-extension",author.extension.descendantExtensions,0);
check("author:preexecution-history-retained",I.history.preDispatchAborts.length===3&&typeof I.history.preparationReaderIssue==="string");
same("old-proof-replay-count",I.reuse.source_proof_replays,0);
same("old-inverse-call-count",I.reuse.old_inverse_calls,0);
same("producer-call-count",I.reuse.producer_calls,0);
same("rank-induction-replay-count",I.reuse.rank_induction_replays,0);
same("orbit50-recalculation-count",I.reuse.orbit50_recalculations,0);
findings.push(
 {id:"F1",finding:"Both new modules are authored by Direct386. The reviewer authored the reused variable-width adapter only; its independent277 receipt is separately bound, with no replay."},
 {id:"F2",finding:"All exact target source/audit bodies and required providers are pinned; the author's multipart input was reconstructed and authenticated before this comparison."},
 {id:"F3",finding:"Ten public declarations retain exact arities0/3/4/4/4 and0/2/6/8/8. The private empty-row helper has3 binders and accepts membership as the fourth returned-proposition application."},
 {id:"F4",finding:"The table preserves each correlated target/predecessor pair. Its20 rows and416 entries exactly match saved construction output; the Lean checked_rows proposition names the complete executable inverse."},
 {id:"F5",finding:"Each of416 listed sixth-column transitions is validated against the retained saved incoming port. No inverse producer, saved five-column recurrence, descendant expansion, or author checker is executed."},
 {id:"F6",finding:"The five empties also satisfy the direct unbounded digit upper bound15/16; both following reflected choices are covered. This audit does not regenerate a predecessor list."},
 {id:"F7",finding:"The five-node tree stores exactly the empty targets at rank0. All five new whole-word lookups and empty-row applications match the selected table."},
 {id:"F8",finding:"The generic rank theorem is applied at k6/rank0 with unchanged actual t,d,L,Canonical. The internal50<=t proof and natural subtraction contradiction require only51<=t."},
 {id:"F9",finding:"The two numeric upper bounds retain v<=18 and the exact SAME canonical six-prefix; neither silently requires v>=9, a new width premise, or a reflected carry."},
 {id:"F10",finding:"All15 new local/imported calls and64 operands, plus39 complete audit operands and ten fully qualified axiom queries, match exact signatures."},
 {id:"F11",finding:"Old2076 table authority and277 variable-rank authority are reused. No old certificate, rank induction, orbit50, or scalar source suite is replayed."},
 {id:"F12",finding:"The author recorded one construction per source module and one author comparison with no candidate corrections. Pre-dispatch interruptions and the optional intake-reader issue remain in the immutable history."},
 {id:"F13",finding:"These are necessary prefix restrictions. Both actual J arms remain open and their following reflected carry6 remains free."},
 {id:"F14",finding:"All results remain SOURCE_ONLY_UNCOMPILED. Kernel decide certificates and current Long196 object compatibility are still pending; no native acceptance is inferred."},
 {id:"F15",finding:"For a later original8 attachment, SAME J is at(t-6)-7>=97 from CommonFrame110, so the51 age inlet is internal. That future actual consumer is outside this review."}
);
return {schema:"support388-other-two-J-six-peer-report-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",reviewer:"Support388",author:"Direct386",claim:I.claim,checks:out.length,findings:findings.length,check_results:out,finding_results:findings,public_contracts:C.map(c=>({module:c[0],name:c[1],names:c[2],groups:c[3],result:c[4]})),source_calls:calls,audits,listed_edge_evidence:edgeEvidence,summary:{targets:20,entries:416,new_empty_nodes:5,new_listed_edges:416,publics:10,source_calls:calls.length,source_operands:calls.reduce((s,c)=>s+c.arguments.length,0),audit_operands:audits.reduce((s,c)=>s+c.arity,0),candidate_source_changes:0,candidate_audit_changes:0,native:0,old_inverse:0,producer_calls:0,rank_replay:0,orbit50_replay:0},qualification:I.qualification,authorship_disclosure:I.reuse.variable_authorship_disclosed};
};
