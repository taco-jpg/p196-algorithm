return function(x,H){
 const records=[];const ck=(scope,label,pass)=>records.push({scope,label,pass:!!pass}),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const bp=JSON.parse(x.parentPlan),op=JSON.parse(x.olderPlan),sp=JSON.parse(x.seventeenPlan),oc=JSON.parse(x.olderContracts),sc=JSON.parse(x.seventeenContracts);
 const om="P196.Direct196Overflow.COneAOneG47FirstKOlder",sm="P196.Direct196Overflow.COneAOneG47FirstKSeventeen";
 for(const [scope,p,s,f,a,c,m,count,nodes,edges] of [
  ["older",op,x.olderSource,x.olderFull,x.olderImported,oc,om,1,89,152],
  ["seventeen",sp,x.seventeenSource,x.seventeenFull,x.seventeenImported,sc,sm,2,90,153]]){
  const t=p.targets[0];
  ck(scope,"single exact target",p.targets.length===1&&t.module===m);
  for(const [key,body]of [["source",s],["audit",f],["imported_audit",a]]){const pin=H.pin(body);ck(scope,"target identity "+key,["bytes","sha256","git_blob"].every(k=>pin[k]===t[key][k]));}
  ck(scope,"literal contract rows",same(c,t.contracts));
  ck(scope,"source imports",same([...s.matchAll(/^import (.+)$/gm)].map(z=>z[1]),t.imports));
  ck(scope,"85 literal qualified providers",p.provider_count===85&&same(p.providers,bp.providers));
  ck(scope,"pending count",p.pending_provider_count===(scope==="older"?3:4));
  ck(scope,"all project counts",p.node_count===nodes&&p.reachable_node_count===nodes&&p.project_import_edges===edges);
  ck(scope,"graph edge recount",Object.values(p.graph).flat().filter(i=>!["Lean","Std"].includes(i)).length===edges);
  const reachable=new Set();function visit(m){if(["Lean","Std"].includes(m)||reachable.has(m))return;reachable.add(m);for(const d of p.graph[m]||[])visit(d);}visit(m);
  ck(scope,"all nodes actually reachable",reachable.size===nodes&&p.topological_order.every(i=>reachable.has(i)));
  ck(scope,"unique topological nodes",new Set(p.topological_order).size===nodes&&p.topological_order.length===nodes);
  ck(scope,"dependency order",Object.entries(p.graph).every(([n,deps])=>deps.every(d=>["Lean","Std"].includes(d)||p.topological_order.indexOf(d)<p.topological_order.indexOf(n))));
  ck(scope,"project source rows complete",Object.keys(p.providers).length+Object.keys(p.pending_providers).length+1===nodes);
  ck(scope,"all provider graph imports literal",Object.entries({...p.providers,...p.pending_providers}).every(([n,r])=>same(p.graph[n],r.imports)));
  ck(scope,"same stage query contract",same(p.ordered_native_events,[count,0,2*count,count]));
  ck(scope,"exact public declaration number",t.full_theorem_count===count&&t.predicate_bodies===0&&t.full_literal_declarations===count);
  ck(scope,"all source public queries",same([...s.matchAll(/^#print axioms (.+)$/gm)].map(z=>z[1]),c.map(r=>r.name.split(".").pop())));
  ck(scope,"all full audit axiom queries",same([...f.matchAll(/^#print axioms (.+)$/gm)].map(z=>z[1]),c.map(r=>r.name)));
  ck(scope,"all imported check queries",same([...a.matchAll(/^#check (.+)$/gm)].map(z=>z[1]),c.map(r=>r.name)));
  ck(scope,"all imported axiom queries",same([...a.matchAll(/^#print axioms (.+)$/gm)].map(z=>z[1]),c.map(r=>r.name)));
  ck(scope,"typed audit count",(f.match(/^example /gm)||[]).length===count);
  for(const q of c){const name=q.name.split(".").pop(),i=s.indexOf("theorem "+name),e=s.indexOf(" := by",i);ck(scope,"exact type "+name,s.slice(i+("theorem "+name).length,e).trim()===q.header&&f.includes("example "+q.header+" :="));ck(scope,"exact application "+name,f.includes(q.name+" "+q.arguments));}
  ck(scope,"no sorry/admit/new axioms",!/\b(sorry|admit|axiom|native_decide|by_contra)\b/.test(s));
  ck(scope,"no fresh inverse evaluation",!s.includes("decide +kernel")&&!s.includes("native_decide"));
  ck(scope,"no native or provider calls",p.native_actions===0&&p.provider_replays===0&&p.new_inverse_values===0&&p.new_pruning_rounds===0&&p.scalar_enumerations===0);
 }
 ck("shared","older inherits prior pending rows",Object.entries(bp.pending_providers).every(([m,r])=>same(r,op.pending_providers[m])));
 const tenth=op.pending_providers["P196.Direct196Overflow.COneAOneG47FirstKTenth"],bt=bp.targets[0];
 for(const k of ["module","imports","source","audit","imported_audit","contracts","query_names","theorem_endpoints","definition_endpoints"])ck("older","literal Tenth supplier "+k,same(tenth[k],bt[k]));
 ck("seventeen","all older pending suppliers literal",Object.entries(op.pending_providers).every(([m,r])=>same(r,sp.pending_providers[m])));
 const older=sp.pending_providers[om],ot=op.targets[0];
 for(const k of ["module","imports","source","audit","imported_audit","contracts","query_names","theorem_endpoints","definition_endpoints"])ck("seventeen","literal Older supplier "+k,same(older[k],ot[k]));
 const os=x.olderSource,ss=x.seventeenSource;
 ck("older","actual high15 remains explicit caller",oc[0].header.includes("(high : 15≤columnSum d n 9)"));
 ck("older","no caller age or width",!oc[0].header.slice(0,oc[0].header.indexOf(" :\n")).includes("13≤")&&!oc[0].header.slice(0,oc[0].header.indexOf(" :\n")).includes("19≤"));
 ck("older","same two actual witnesses",oc[0].header.includes("∃ (l m : Nat → Nat) (L M : Nat)")&&oc[0].header.includes("Canonical (orbit 196 (t-1)) l L")&&oc[0].header.includes("Canonical (orbit 196 (t-2)) m M"));
 ck("older","complete physical maps and widths",["nextWidth (columnSum l L) L=n","nextWidth (columnSum m M) M=L","∀ i,i<n → nextColumns (columnSum l L) L i=columnSum d n i","∀ i,i<L → nextColumns (columnSum m M) M i=columnSum l L i","L=n ∧ M+1=L"].every(z=>oc[0].header.includes(z)));
 ck("older","raw M membership retained",oc[0].header.includes("wordPrefix (columnSum m M) 7 ∈ fastPrefixPredecessors [3,10,11,14,1,9,11]"));
 ck("older","both M7 values and their low8 values retained",oc[0].header.includes("(columnSum m M 7=5 ∧ carry (columnSum m M) 8=0)")&&oc[0].header.includes("(columnSum m M 7=14 ∧ carry (columnSum m M) 8=1)"));
 ck("older","M0/M6/modes retained",["columnSum m M 0=12","columnSum m M 6=4 ∨ columnSum m M 6=13","carry (columnSum l L) L=0 ∧ carry (columnSum m M) M=1"].every(z=>oc[0].header.includes(z)));
 ck("older","precise M8/M9/cuts",["columnSum m M 8=18 ∧ columnSum m M 9=9","carry (columnSum m M) (M-8)=1","carry (columnSum m M) (M-9)=0 ∧ carry (columnSum m M) (M-10)=0","carry (columnSum m M) 9=1 ∧ carry (columnSum m M) 10=1"].every(z=>oc[0].header.includes(z)));
 const branch="  · have a0 : columnSum a A 0=3 :=\n",ai=os.lastIndexOf(branch),bi=x.parentSource.lastIndexOf(branch);
 ck("older","whole second L branch literal",os.slice(ai,os.indexOf("\n\n#print axioms",ai)).trim()===x.parentSource.slice(bi,x.parentSource.indexOf("\n\n#print axioms",bi)).trim());
 ck("older","original four private raw/cap APIs only",same([...os.matchAll(/reuseG47FirstKTenthCap\[([^\]]+)\]/g)].map(z=>z[1]),["room_of_head","raw_first_checked","flat_one_one_zero","raw_second_shape_checked"]));
 ck("older","same M recurrences supplied",os.includes("reverse7B ordinary8B reverse8B ordinary9B reverse9B\n      emitted7B emitted8B emitted9B"));
 ck("older","M7=5 diagnostic preserved",os.includes("private theorem five_eighteen_nine_scalar_witness"));
 ck("older","old forbidden branch retained",os.includes("reuseG47FirstK[one_fifteen_five_absent] invariant"));
 ck("seventeen","only Older direct import",same(sp.targets[0].imports,[om]));
 ck("seventeen","exact four-field state",ss.includes("m (i-1)=9 ∧ carry m i=1 ∧ carry m (M-i)=0 ∧ carry l (L-i)=0"));
 ck("seventeen","target reflected constraint used",ss.includes("rw [targetFar,show L-1-i=L-(i+1) by omega] at reverseL")&&ss.includes("have upperL : l i≤9 := by omega"));
 ck("seventeen","source physical room used",ss.includes("(i : Nat) (positive : 0<i) (inside : i<M)"));
 ck("seventeen","same full M->L image",ss.includes("(image : ∀ j,j<L → nextColumns m M j=l j)"));
 ck("seventeen","new source9 and target9 from emitted equation",ss.includes("have sourceNine : m i=9 := by omega")&&ss.includes("have targetNine : l i=9 := by omega"));
 ck("seventeen","own-width next reflected recurrences",ss.includes("M-1-i=M-(i+1)")&&ss.includes("L-1-i=L-(i+1)"));
 ck("seventeen","finite induction guard",ss.includes("∀ k,10+k≤M → NineState m l M L (10+k)"));
 ck("seventeen","terminal cut exactly actual M",ss.includes("advanced (M-10) (by omega)")&&ss.includes("show 10+(M-10)=M by omega"));
 ck("seventeen","last actual coefficient and symmetry",ss.includes("have lastNine : m (M-1)=9 := finalState.1")&&ss.includes("adM.2.2.2.1 0 (by omega)"));
 ck("seventeen","initial SAME cut10",ss.includes("exact ⟨mNine,lowM10,farM10,farL10⟩"));
 ck("seventeen","first endpoint no high15 caller",!sc[0].header.includes("(high :")&&ss.includes("t n d can head zero nine (by omega)"));
 ck("seventeen","second endpoint high15 and original set",sc[1].header.includes("(high : 15≤columnSum d n 9)")&&ss.includes("actual_first_k_zero_nine_tenth_cases\n      t n d can head zero nine"));
 ck("shared","historical failed aaa7 is not qualified",op.pending_providers["P196.Direct196Overflow.COneAOneG47FirstLiveEighth"].source.git_blob==="aaa7ab06133679fb256099f5fc4a21eb1324c5bd"&&!op.providers["P196.Direct196Overflow.COneAOneG47FirstLiveEighth"]);
 return {status:records.every(v=>v.pass)?"CLOSED_SOURCE_API_REVIEW_ONLY":"FAIL",checks:records.length,failed:records.filter(v=>!v.pass).length,per_source:Object.fromEntries(["older","seventeen","shared"].map(s=>[s,{checks:records.filter(x=>x.scope===s).length,failed:records.filter(x=>x.scope===s&&!x.pass).length}])),records,author_checks_replayed:false,lean_status:"NOT_RUN",native_calls:0,provider_replays:0,admission_note:"The literal historical plans retain consumed-failed aaa7 as pending. Root must bind measured successor4d263 and its original eventual acceptance before admitting dependent modules; no source contract changes are requested."};
};