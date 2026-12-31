export function verifyLateReuse(I){
 const checks=[],need=(passed,label,detail=null)=>{checks.push({label,passed:!!passed,detail});if(!passed)throw Error(label);};
 const source=I.source,audit=I.audit,P=I.plan,old=I.oldProviders.providers;
 const clean=s=>s.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
 const s=clean(source),a=clean(audit),ns="Direct196Overflow.BFwdW3LateTwelveThirteenReuse";
 const names=["actual_late_twelve_thirteen_three_family_impossible","retained_palindrome_entry_membership"];
 need((s.match(/^import /gm)||[]).length===1&&s.startsWith("import P196.Direct196Overflow.ForwardPrefix\n"),"sole accepted ForwardPrefix import");
 need((s.match(/^theorem /gm)||[]).length===2,"two public theorems");
 need((s.match(/^private theorem /gm)||[]).length===1,"one private two-lookup fact");
 need(!/\b(?:sorry|admit|axiom|unsafe|native_decide)\b/.test(s),"no unchecked proof escape or native_decide");
 need(!/^\s*(?:def|abbrev|opaque|structure|inductive)\s/m.test(s),"zero new predicates or data definitions");
 need(s.includes("(hj : j < 2)")&&s.includes("(ht : 100 ≤ t)")&&s.includes("(hcan : Canonical (orbit 196 t) d L)"),"exact bit/canonical/time premises");
 need(s.includes("(hhead : wordPrefix (columnSum d L) 3 = [12,13,3+9*j]) : False"),"whole family head and False conclusion");
 need(!/\(\w+\s*:\s*\d+\s*≤\s*L\)/.test(s),"no public width premise");
 need(s.includes("(_root_.Direct196Overflow.ForwardPrefix.late_prefix_mem t L d hcan ht).2"),"same actual canonical row uses accepted late membership");
 need(s.includes("rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl"),"both bit cases handled");
 for(const [j,c]of [[0,3],[1,12]]){need(3+9*j===c,"family branch arithmetic "+j);need(s.includes("change wordPrefix (columnSum d L) 3 = [12,13,"+c+"] at hhead"),"literal branch head "+j);}
 need(s.includes("rw [hhead, twelve_thirteen_absent.1] at hm")&&s.includes("rw [hhead, twelve_thirteen_absent.2] at hm"),"both exact absent lookup rewrites");
 need((s.match(/exact Bool.false_ne_true hm/g)||[]).length===2,"both membership contradictions");
 need((s.match(/constructor <;> decide \+kernel/g)||[]).length===2,"only tiny concrete lookup reductions");
 const cleanDonor=clean(I.forwardPrefix).replace(/\s+/g," ");
 need(cleanDonor.includes("theorem late_prefix_mem (t L : Nat) (d : Nat → Nat) (hcan : Canonical (orbit 196 t) d L) (ht : 100 ≤ t) : 3 ≤ L ∧ Mem Agent124.FwdW3.fset (wordPrefix (columnSum d L) 3)"),"exact accepted donor contract");
 const actualHead=s.slice(s.indexOf("theorem actual_"),s.indexOf(":= by",s.indexOf("theorem actual_"))).replace(/\s+/g," ");
 need(actualHead==="theorem actual_late_twelve_thirteen_three_family_impossible (t L j : Nat) (d : Nat → Nat) (hj : j < 2) (hcan : Canonical (orbit 196 t) d L) (ht : 100 ≤ t) (hhead : wordPrefix (columnSum d L) 3 = [12,13,3+9*j]) : False ","complete actual public header");
 const familyAudit="#check ("+ns+"."+names[0]+" : ∀ (t L j : Nat) (d : Nat → Nat), j < 2 → Canonical (orbit 196 t) d L → 100 ≤ t → wordPrefix (columnSum d L) 3 = [12,13,3+9*j] → False)";
 need(a.replace(/\s+/g," ").includes(familyAudit),"complete quantified family audit");
 const retainedAudit="#check ("+ns+"."+names[1]+" : Agent124.Forward.Mem Agent124.FwdW3.fset [11,0,11] ∧ Agent124.Forward.Mem Agent124.FwdW3.fset [11,11,0])";
 need(a.replace(/\s+/g," ").includes(retainedAudit),"complete retained-membership audit");
 need((a.match(/^#check /gm)||[]).length===2,"exact full2 audit count");
 for(const n of names){need(s.includes("#print axioms "+n+"\n"),"source axiom endpoint "+n);need(a.includes("#print axioms "+ns+"."+n+"\n"),"audit axiom endpoint "+n);}
 for(const w of [[12,13,3],[12,13,12]])need(I.membership.requests.some(r=>JSON.stringify(r.word)===JSON.stringify(w)&&r.rank===null),"existing absent key "+w);
 for(const w of [[11,0,11],[11,11,0]])need(I.membership.entry_membership.some(r=>JSON.stringify(r.word)===JSON.stringify(w)&&r.rank===0),"existing retained key "+w);
 need(Object.keys(P.providers).length===26&&P.node_count===27,"minimal26/27 closure");
 need(P.standard_runtime_roots.join(",")==="Std","Std-only external root");
 const order=new Map(P.topological_order.map((m,i)=>[m,i]));let edges=0;
 for(const[m,r]of Object.entries(P.providers)){
  need(JSON.stringify(r)===JSON.stringify(old[m]),"literal old124 provider "+m);
  need(JSON.stringify(P.graph[m])===JSON.stringify(r.imports),"literal provider import list "+m);
  for(const d of r.imports){if(d==="Std")continue;edges++;need(order.has(d)&&order.get(d)<order.get(m),"topological import "+m+" -> "+d);}
 }
 need(edges===41&&P.project_import_edges===42,"exact41 provider and42 total project edges");
 need(JSON.stringify(P.graph[P.target.module])===JSON.stringify(["P196.Direct196Overflow.ForwardPrefix"]),"exact target graph edge");
 need(order.get(P.target.module)===26,"target last");
 need(P.pending_provider_count===0,"no pending provider");
 need(P.native_actions===0&&P.accepted_dependency_replays===0&&P.accepted_dependency_rebuilds===0,"source-only no accepted proof action");
 return{schema:"p196.late1213-author-static-checks.v1",status:"PASS_AUTHOR_STATIC_ONLY_NOT_NATIVE_OR_INDEPENDENT_PEER",checks,check_count:checks.length,failure_count:checks.filter(x=>!x.passed).length,source_authorship:"/root/lean_environment/retained169_scope_check",native_actions:0};
}
