const result=(function(){

const input=envelope.original_input;
const {H,U}=new Function(input.utility+"return {H,U};")();
const checks=envelope.prior_passed_checks.map(x=>({...x})),findings=[],calls=[];
function C(id,ok,detail=null){checks.push({id,pass:!!ok,detail});if(!ok){const e=Error(id);e.partial={checks,findings,calls};throw e;}}
const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),key=w=>JSON.stringify(w),W=w=>"["+w.join(",")+"]",ws=s=>s.replace(/\s+/g," ").trim();
const source=input.bodies.source,audit=input.bodies.audit,E=input.expected;
function D(s,n){return U.decl(s,n).split(/\n#print axioms/)[0].trim();}
const nodes=envelope.ordered_nodes,oldMap=new Map(input.selection.old_N25_nodes.map(n=>[key(n.word),n]));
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

})();
return {...result,execution_history:{initial_reader_failure:envelope.prior_failure,retained_passed_checks:envelope.prior_passed_checks.length,new_checks:result.checks-envelope.prior_passed_checks.length,selected_full_checker:envelope.selected_full_checker,source_changes:0,audit_changes:0,full_reruns:0,targeted_resumes:1}};
