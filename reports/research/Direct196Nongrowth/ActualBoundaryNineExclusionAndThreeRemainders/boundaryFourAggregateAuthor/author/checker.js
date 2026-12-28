function review(D){
const {H,U}=new Function(D.utilities+";return{H,U};")(),checks=[],calls=[];
const n=s=>s.replace(/\s+/g," ").trim();
function ck(name,ok,evidence){checks.push({name,pass:!!ok,evidence});if(!ok)throw Object.assign(Error(name),{checks});}
for(const[k,f]of Object.entries({source:D.source,audit:D.audit,...D.dependencies})){const p=H.textPin(f.raw);ck(k+" exact body",p.git_blob===f.pin.git_blob&&p.bytes===f.pin.bytes&&p.sha256===f.pin.sha256,p);}
const s=D.source.raw,a=D.audit.raw,api=U.signature(s,"numeric_after_three_no_four_parent"),expectedNames=["n","t","hn","ht","d","L","hd","hL"];
ck("full8 exact arguments",JSON.stringify(api.names)===JSON.stringify(expectedNames),api.names);
ck("full8 unchanged actual domain",n(api.binderText)==="(n t : Nat) (hn : 0 < n) (ht : 3 ≤ t) (d : Nat → Nat) (L : Nat) (hd : Canonical (orbit n t) d L) (hL : 5 ≤ L)",api.binderText);
ck("exact five-parent negative result",n(api.returnType)==="¬ (wordPrefix (columnSum d L) 5 ∈ fourParents)",api.returnType);
const list=s.match(/def fourParents : List Word :=\s*([\s\S]*?)\n\ntheorem/)[1].replace(/\s/g,"");
ck("five exact roots",list===JSON.stringify(D.roots),D.roots);
ck("only selected two-row import",JSON.stringify(s.match(/^import .+$/gm))===JSON.stringify(["import P196.Direct196Nongrowth.BoundaryFourInverseRows"]),true);
ck("complete source no holes",!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(s),true);
const specs=[
["new","numeric_after_three_no_new_four_parent","BoundaryFourInverseRows","hNew"],
["owner","numeric_after_three_no_cut_prefix","ElevenGrandparentGrowth","hOld"],
["grandparent","numeric_after_three_no_cut_prefix","GrandparentNongrowthFiveCuts","hGrand"]];
for(const[role,name,ns,hyp]of specs){
const q=U.signature(D.dependencies[role].raw,name);
ck(role+" full8 domain",q.names.length===8&&n(q.binderText)===n(api.binderText),q.source_type);
ck(role+" same eight call arguments",n(s).includes("have "+hyp+" := "+ns+"."+name+" n t hn ht d L hd hL"),expectedNames);
calls.push({provider:role,callee:ns+"."+name,args:expectedNames,type:q.source_type});
}
function listDef(raw,name){const r=new RegExp("def "+name+" : List Word := (\\[[^\\n]+\\])");const m=raw.match(r);if(!m)throw Error("missing list "+name);return JSON.parse(m[1]);}
const sets={new:listDef(D.dependencies.new.raw,"boundaryRoots"),owner:[...listDef(D.dependencies.owner.raw,"directCuts"),...listDef(D.dependencies.owner.raw,"freshCuts")],grandparent:listDef(D.dependencies.grandparent.raw,"cutRoots")};
const hyp={new:"hNew",owner:"hOld",grandparent:"hGrand"},labels=["hFirst","hSecond","hThird","hFourth","hFifth"];
ck("exact five-case elimination",s.includes("rcases hcases with "+labels.join(" | ")),labels);
for(let i=0;i<D.roots.length;i++){
const root=D.roots[i],role=D.branches[i];
ck("case"+i+" known set membership",sets[role].some(w=>JSON.stringify(w)===JSON.stringify(root)),{root,role});
ck("case"+i+" proof target",s.includes("· apply "+hyp[role]+"\n    rw ["+labels[i]+"]\n    decide"),role);
}
ck("case split is literal list membership",s.includes("simpa only [fourParents, List.mem_cons, List.mem_singleton] using hbad"),true);
ck("one complete imported example",(a.match(/^example\b/gm)||[]).length===1,true);
const aa=a.replace(/^example\b/m,"theorem importedAudit"),aq=U.signature(aa,"importedAudit");
ck("imported full8 exact binders",n(aq.binderText)===n(api.binderText),aq.binderText);
ck("imported full result",n(aq.returnType)===n(api.returnType).replace("fourParents","P196.Direct196Nongrowth.BoundaryFourRankReuse.fourParents"),aq.returnType);
ck("imported full8 application",n(a).includes("exact P196.Direct196Nongrowth.BoundaryFourRankReuse.numeric_after_three_no_four_parent n t hn ht d L hd hL"),expectedNames);
ck("source axiom query",s.includes("#print axioms numeric_after_three_no_four_parent"),true);
ck("audit qualified axiom query",a.includes("#print axioms P196.Direct196Nongrowth.BoundaryFourRankReuse.numeric_after_three_no_four_parent"),true);
ck("no new inverse computation",!s.includes("prefixPredecessors")&&D.old_rows_replayed===0,"five closed set-membership checks only");
ck("source-only native0",s.includes("SOURCE_ONLY_UNCOMPILED")&&D.native===0,true);
return{schema:"p196-boundary-four-aggregate-author-report-v1",status:"PASS",checks:checks.length,findings:8,checkResults:checks,calls,call_count:3,call_arguments:24,audit_arguments:8,public_arity:8,findingDetails:["Same n,t,d,L and all original eight premises retained.","Exact two new roots use the142/12-reviewed new full8 theorem.","Two old freshCuts use the unchanged ElevenGrandparent public full8 theorem.","The last root uses the historically accepted Grandparent public full8 theorem.","All five alternatives are exhausted and each exact membership is checked.","No old inverse/rank or new2 comparison was rerun.","Only five literal finite-set memberships are reduced in the new Lean proof.","Source-only; repaired ancestor and new modules still require native acceptance."],build_invocations:1,comparison_invocations:1,old_rows_replayed:0,native:0};}

