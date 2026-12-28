function review(D){
const {H,U}=new Function(D.utilities+";return{H,U};")(),checks=[],findings=[];
function check(name,condition,evidence){checks.push({name,pass:!!condition,evidence});if(!condition)throw Object.assign(Error(name),{checks});}
const norm=s=>s.replace(/\s+/g," ").trim();
for(const[role,f]of Object.entries({...D.dependencies,...D.selected})){
 const p=H.textPin(f.raw);
 check(role+" exact identity",p.git_blob===f.pin.git_blob&&p.bytes===f.pin.bytes&&p.sha256===f.pin.sha256,p);
}
const s=D.selected.source.raw,a=D.selected.audit.raw,n=D.dependencies.neighbor.raw,e=D.dependencies.earlier.raw,g=D.dependencies.grandparent.raw,c=D.dependencies.certificate.raw;
function parseTree(raw){
 const marker="def rankTree : RankTree :=",begin=raw.indexOf(marker),end=raw.indexOf("\ndef ",begin+marker.length);
 if(begin<0||end<0)throw Error("tree boundary");
 const tokens=raw.slice(begin+marker.length,end).match(/RankTree\.node|RankTree\.empty|\d+|[()[\],]/g)||[];let at=0,count=0;
 function take(w){const t=tokens[at++];if(w!==undefined&&t!==w)throw Error("tree expected "+w+" got "+t);return t;}
 function node(){if(tokens[at]==="RankTree.empty"){take();return null;}take("(");take("RankTree.node");const pivot=Number(take());take("[");const word=[];while(tokens[at]!=="]"){word.push(Number(take()));if(tokens[at]===",")take(",");else if(tokens[at]!=="]")throw Error("word token");}take("]");const rank=Number(take()),left=node(),right=node();take(")");count++;return{pivot,word,rank,left,right};}
 const tree=node();if(at!==tokens.length)throw Error("tree trailing token");return{tree,count};
}
function lookup(tree,w){const key=w.reduce((a,b)=>19*a+b,1),path=[];let t=tree;while(t){path.push(t.pivot);if(key<t.pivot)t=t.left;else if(t.pivot<key)t=t.right;else return{rank:JSON.stringify(w)===JSON.stringify(t.word)?t.rank:null,key,path};}return{rank:null,key,path};}
const nt=parseTree(n),gt=parseTree(g);
check("exact imported lookup definition",norm(U.decl(c,"lookup","def")).startsWith("def lookup (tree : RankTree) (w : Word) : Option Nat := lookupKey tree (wordCode w) w"),"lookup uses wordCode and pivot traversal with exact word equality");
check("wordCode radix19 initial1",norm(U.decl(c,"wordCode","def")).startsWith("def wordCode (w : Word) : Nat := w.foldl (fun a d => 19 * a + d) 1"),"literal definition");
const allUnique=[...new Map([...D.originalSix,...D.nineParents].map(w=>[JSON.stringify(w),w])).values()];
const rows=allUnique.map(word=>({word,neighbor:lookup(nt.tree,word),grandparent:lookup(gt.tree,word)}));
const byWord=new Map(rows.map(r=>[JSON.stringify(r.word),r]));
for(const word of D.nineParents){const r=byWord.get(JSON.stringify(word));check("new rank2 lookup "+JSON.stringify(word),r.neighbor.rank===2,r.neighbor);}
const six=D.originalSix.map(word=>{const r=byWord.get(JSON.stringify(word));return{word,matches:["neighbor","grandparent"].filter(k=>r[k].rank!==null).map(k=>({source:k,...r[k]}))};});
check("four of original six reused",six.filter(x=>x.matches.length).length===4,six);
check("two bounded unmatched roots",JSON.stringify(six.filter(x=>!x.matches.length).map(x=>x.word))===JSON.stringify([[4,18,0,10,0],[4,18,5,0,5]]),"no unmatched root is promoted");
check("exact source imports",JSON.stringify(s.match(/^import .+$/gm))===JSON.stringify(["import P196.Direct196Nongrowth.NeighborFiveRankCertificate","import P196.Direct196Nongrowth.EarlierFiveAncestryCuts"]),"two exact provider modules");
check("no holes/axioms/native_decide",!/\b(sorry|admit|axiom|native_decide|unsafe)\b/.test(s),"complete Lean source; kernel compilation not executed");
check("autoImplicit false",s.includes("set_option autoImplicit false"),true);
check("Elab.async false",s.includes("set_option Elab.async false"),true);
const list=s.match(/def nineParents : List Word :=\s*([\s\S]*?)\n\ntheorem/)[1].replace(/\s/g,"");
check("five exact roots in source",list===JSON.stringify(D.nineParents),list);
const q=U.signature(s,"numeric_after_three_no_nine_parent");
check("full8 names",JSON.stringify(q.names)===JSON.stringify(["n","t","hn","ht","d","L","hd","hL"]),q.names);
check("full8 exact domain",norm(q.binderText)==="(n t : Nat) (hn : 0 < n) (ht : 3 ≤ t) (d : Nat → Nat) (L : Nat) (hd : Canonical (orbit n t) d L) (hL : 5 ≤ L)",q.binderText);
check("full8 exact negative result",norm(q.returnType)==="¬ (wordPrefix (columnSum d L) 5 ∈ nineParents)",q.returnType);
const lq=U.signature(s,"five_nine_parent_lookups");
check("lookup theorem has no caller premise",lq.names.length===0,lq.names);
check("lookup theorem exact result",norm(lq.returnType)==="nineParents.all (fun p => decide (lookup NeighborFiveRankCertificate.rankTree p = some 2)) = true",lq.returnType);
const donor=U.signature(e,"numeric_time_le_rank");
check("generic time transport six declaration arguments",JSON.stringify(donor.names)===JSON.stringify(["tree","hrows","hwidths","n","hn","t"]),donor.names);
check("generic time transport six result arguments",norm(donor.returnType)==="∀ (d : Nat → Nat) (L r : Nat), Canonical (orbit n t) d L → 5 ≤ L → lookup tree (wordPrefix (columnSum d L) 5) = some r → t ≤ r",donor.returnType);
check("generic transport exact rows premise",norm(donor.groups[1])==="(hrows : CheckedRows tree SevenColumn.prefixPredecessors)",donor.groups[1]);
check("generic transport exact width premise",norm(donor.groups[2])==="(hwidths : tree.All (fun w _r => w.length = 5 ∧ shortWidthConflict w = true))",donor.groups[2]);
for(const role of ["neighbor","earlier"]){
 const body=norm(U.decl(D.dependencies[role].raw,"shortWidthConflict","def")).split("\n")[0];
 check(role+" exact short-width RHS",body.includes("decide ((w[0]! ≠ w[4]! ∨ w[1]! ≠ w[3]! ∨ w[2]! % 2 ≠ 0) ∧ (w[1]! ≠ w[4]! ∨ w[2]! ≠ w[3]!))"),body.slice(0,330));
}
check("reused neighbor row theorem",norm(U.signature(n,"checked_rows").returnType)==="CheckedRows rankTree prefixPredecessors","not reexecuted");
check("reused neighbor width theorem",norm(U.signature(n,"checked_widths").returnType)==="rankTree.All (fun w _r => w.length = 5 ∧ shortWidthConflict w = true)","not reexecuted");
check("width proof only definition normalization",s.includes("simpa only [NeighborFiveRankCertificate.shortWidthConflict,\n      EarlierFiveAncestryCuts.shortWidthConflict] using\n      NeighborFiveRankCertificate.checked_widths"),"definitional RHS equivalence");
const call="NeighborFiveRankCertificate.rankTree NeighborFiveRankCertificate.checked_rows hwidths n hn t d L 2 hd hL hr";
check("all twelve time-transport operands",norm(s.slice(s.indexOf("have htime :="),s.indexOf("\n  omega",s.indexOf("have htime :="))))==="have htime := EarlierFiveAncestryCuts.numeric_time_le_rank "+call,call.split(" "));
check("lookup extraction uses exact membership",s.includes("((List.all_eq_true.mp five_nine_parent_lookups)\n        (wordPrefix (columnSum d L) 5) hbad)"),"same word throughout");
check("rank contradiction uses exact thresholds",D.expectations.rank===2&&D.expectations.ageThreshold===3&&2-3===-1,{lower:3,upper:2,sum_rhs:-1});
const examples=a.match(/^example\b[\s\S]*?(?=^example\b|^#print|\s*$)/gm);
const positions=[...a.matchAll(/^example\b/gm)].map(m=>m.index);
check("two full imported audit examples",positions.length===2,positions);
const audit0=a.slice(positions[0],positions[1]).replace(/^example\b/,"theorem auditLookup"),audit1=a.slice(positions[1],a.indexOf("#print",positions[1])).replace(/^example\b/,"theorem auditAge");
const aq0=U.signature(audit0,"auditLookup"),aq=U.signature(audit1,"auditAge");
check("lookup audit complete type",norm(aq0.returnType)===norm(lq.returnType).replace(/\bnineParents\b/g,"BoundaryNineRankReuse.nineParents"),aq0.returnType);
check("lookup audit exact application",audit0.includes("exact BoundaryNineRankReuse.five_nine_parent_lookups"),true);
check("age audit complete binders",norm(aq.binderText)===norm(q.binderText),aq.binderText);
check("age audit complete conclusion",norm(aq.returnType)===norm(q.returnType).replace(/\bnineParents\b/g,"BoundaryNineRankReuse.nineParents"),aq.returnType);
check("age audit all eight operands",audit1.includes("exact BoundaryNineRankReuse.numeric_after_three_no_nine_parent n t hn ht d L hd hL"),q.names);
for(const name of ["five_nine_parent_lookups","numeric_after_three_no_nine_parent"]){
 check("source axiom query "+name,s.includes("#print axioms "+name),true);
 check("audit full axiom query "+name,a.includes("#print axioms P196.Direct196Nongrowth.BoundaryNineRankReuse."+name),true);
}
findings.push(...D.observations);
findings.push("All five r9 parent words have exact imported rank 2; a supplied canonical occurrence at time at least 3 contradicts the reused time-rank theorem.","Four of the original six roots are covered by Neighbor/Grandparent; the other two remain outside this new theorem.","No occurrence of a root, universal seed selection, current object availability, or native acceptance is claimed.","The old checked_rows/checked_widths proofs, old inverse relations, and Root's ten-target inverse table were not reexecuted.");
return{schema:"p196-boundary-nine-rank-reuse-author-report-v1",status:"PASS",checks:checks.length,findings:findings.length,checkResults:checks,findingDetails:findings,lookupResults:rows,originalSix:six,proof_calls:[{provider:"EarlierFiveAncestryCuts.numeric_time_le_rank",arguments:call.split(" "),full_arity:12}],public_arities:[0,8],audit_arguments:8,old_certificate_replay:0,old_inverse_replay:0,new_inverse_enumeration:0,native:0,source_status:"SOURCE_ONLY_UNCOMPILED",build_invocations:1,comparison_invocations:1};
}
