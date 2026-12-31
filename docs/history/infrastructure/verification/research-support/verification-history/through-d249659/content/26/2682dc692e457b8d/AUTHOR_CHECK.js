module.exports = function checkAuthor(I){
 const H=new Function(I.utilities.hash.body)(),D=new Function("return "+I.utilities.declaration.body)();
 const checks=[],ck=(name,pass)=>checks.push({name,pass:!!pass}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const norm=s=>s.replace(/\s+/g," ").trim(),compact=s=>s.replace(/\s/g,"");
 const same=(a,b)=>a&&b&&a.bytes===b.bytes&&a.sha256===b.sha256&&(a.git_blob??a.blob)===(b.git_blob??b.blob);
 const bodyCheck=(name,x)=>ck(name+" full body identity",same(H.pin(x.body),x.pin));
 const imports=s=>[...s.matchAll(/^import\s+(\S+)/gm)].map(x=>x[1]);
 const query=(s,ns)=>[...s.matchAll(/^#print axioms\s+(\S+)/gm)].map(x=>x[1].includes(".")?x[1]:ns+"."+x[1]);
 for(const[k,v]of Object.entries(I.utilities))bodyCheck("utility "+k,v);
 for(const[k,v]of Object.entries(I.inherited))if(v.body)bodyCheck("inherited "+k,v);
 for(const[k,v]of Object.entries(I.plans))bodyCheck("plan "+k,v);
 for(const k of ["predicate_inverse","fixture_code","fixture_result","recovery"])bodyCheck(k,I[k]);
 const old=JSON.parse(I.inherited.old_fifth_plan.body),ex=JSON.parse(I.inherited.exclusion_plan.body);
 const cp=JSON.parse(I.plans.core.body),up=JSON.parse(I.plans.combined.body);
 const originals={...old.providers,...ex.providers},oldPending={...old.pending_providers,...Object.fromEntries([...old.targets,...ex.targets].map(r=>[r.module,r]))};
 for(const [name,p,np,nq,nt,nn,ne]of [["core",cp,145,1,1,147,221],["combined",up,145,6,2,153,235]]){
  ck(name+" exact category counts",Object.keys(p.providers).length===np&&Object.keys(p.pending_providers).length===nq&&p.targets.length===nt&&p.provider_count===np&&p.pending_provider_count===nq&&p.target_count===nt);
  for(const[m,r]of Object.entries(p.providers))ck(name+" whole literal provider "+m,eq(r,originals[m])&&(!old.providers[m]||!ex.providers[m]||eq(old.providers[m],ex.providers[m])));
  for(const[m,r]of Object.entries(p.pending_providers))ck(name+" whole literal pending parent "+m,eq(r,oldPending[m])&&r.object===null&&r.status==="SOURCE_ONLY_UNCOMPILED");
  const rows={...p.providers,...p.pending_providers,...Object.fromEntries(p.targets.map(t=>[t.module,t]))};
  ck(name+" complete graph nodes",Object.keys(rows).length===nn&&Object.keys(p.graph).length===nn&&p.node_count===nn);
  ck(name+" exact import edges",Object.entries(rows).every(([m,r])=>eq(r.imports,p.graph[m])&&r.imports.every(i=>rows[i]||p.standard_roots.includes(i))));
  const order=new Map(p.topological_order.map((m,i)=>[m,i]));
  let edges=0,acyclic=true;
  for(const[m,im]of Object.entries(p.graph))for(const n of im)if(rows[n]){edges++;if(!(order.get(n)<order.get(m)))acyclic=false;}
  ck(name+" exact project edge count",edges===ne&&p.project_import_edges===ne);
  ck(name+" complete acyclic topological order",acyclic&&order.size===nn&&p.topological_order.length===nn&&Object.keys(rows).every(m=>order.has(m)));
  ck(name+" standard roots",eq(p.standard_roots,["Lean","Std"]));
  for(const t of p.targets){
   const seen=new Set();function visit(m){if(!rows[m]||seen.has(m))return;seen.add(m);p.graph[m].forEach(visit);}visit(t.module);
   const c=p.minimal_target_closures[t.module];
   ck(name+" exact minimal closure "+t.module,seen.size===c.nodes&&[...seen].filter(m=>p.providers[m]).length===c.providers&&[...seen].filter(m=>p.pending_providers[m]).length===c.pending&&[...seen].filter(m=>p.targets.some(x=>x.module===m)).length===c.targets);
  }
  ck(name+" execution remains zero",p.native_actions===0&&p.provider_replays===0&&p.object_acquisitions===0&&p.ref_actions===0);
 }
 for(const s of I.selected){
  const t=s.target,ns=t.module.replace(/^P196\./,"");
  for(const k of ["source","full","imported","contracts"])bodyCheck(t.module+" "+k,s[k]);
  ck(t.module+" source/audit target pins",same(t.source,s.source.pin)&&same(t.audit,s.full.pin)&&same(t.imported_audit,s.imported.pin));
  ck(t.module+" exact source imports",eq(t.imports,imports(s.source.body)));
  ck(t.module+" source-only target",t.status==="SOURCE_ONLY_UNCOMPILED"&&t.object===null);
  ck(t.module+" original target declaration",eq(up.targets.find(x=>x.module===t.module),t));
  const c=JSON.parse(s.contracts.body);
  ck(t.module+" complete contract target/source",c.module===t.module&&same(c.source,s.source.pin)&&eq(c.contracts,t.contracts));
  const q=[...t.theorem_endpoints,...t.definition_endpoints];
  ck(t.module+" exact normalized source queries",eq(query(s.source.body,ns),q));
  ck(t.module+" full/imported queries",eq(query(s.full.body,ns),q)&&eq(query(s.imported.body,ns),q));
  ck(t.module+" stage query counts",eq(t.stage_query_counts,[q.length,0,q.length,q.length]));
  ck(t.module+" full/imported sole import",eq(imports(s.full.body),[t.module])&&eq(imports(s.imported.body),[t.module]));
  ck(t.module+" exact public declaration counts",t.contracts.filter(x=>x.kind==="theorem").length===t.full_theorems&&t.contracts.filter(x=>x.kind==="definition").length===t.predicate_bodies);
  for(const x of t.contracts){
   const name=x.name.split(".").pop(),decl=D(s.source.body,name),j=decl.indexOf(":="),h=decl.slice(0,j).replace(new RegExp("^(theorem|def)\\s+"+name+"\\s*"),"").trim();
   ck(x.name+" complete header",norm(h)===norm(x.header));
   if(x.kind==="theorem")ck(x.name+" complete full-type example",norm(s.full.body).includes(norm("example "+x.header+" := "+x.name+" "+x.arguments)));
   else{
    const b=decl.slice(j+2).trim();
    ck(x.name+" complete definition body",b===x.body);
    ck(x.name+" expanded predicate equality",norm(s.full.body).includes(norm(x.name+" "+x.arguments+" = ( "+b+" ) := rfl")));
   }
  }
  const clean=s.source.body.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
  ck(t.module+" no placeholder/reserved binder",!/\b(?:sorry|admit|by_contra|native_decide|unsafe|axiom)\b/.test(clean)&&!/\b(?:let|have|intro)\s+prefix\b/.test(clean));
 }
 for(const a of I.apis){
  bodyCheck("API source "+a.module,a.source);
  ck("API source literal authority "+a.module,same(cp.providers[a.module]?.source,a.source.pin));
  ck("API source imports "+a.module,eq(imports(a.source.body),cp.providers[a.module].imports));
  for(const d of a.declarations)ck("complete defining API "+a.module+"."+d.name,D(a.source.body,d.name)===d.text);
 }
 for(const p of I.pending_sources){
  for(const[k,v]of Object.entries(p))if(v&&v.body)bodyCheck("pending "+p.module+" "+k,v);
  const row=up.pending_providers[p.module];
  ck("pending source/full/import identity "+p.module,!!row&&same(row.source,p.source.pin)&&same(row.audit,p.full.pin)&&same(row.imported_audit,p.imported.pin));
  ck("pending exact imports "+p.module,eq(imports(p.source.body),row.imports));
 }
 const core=I.selected[0].source.body,thin=I.selected[1].source.body,cs=norm(core),ts=norm(thin);
 const oldThin=I.pending_sources.find(x=>x.module.endsWith("BTwoSevenEightSelectedFifthCut")).source.body;
 const inverse=JSON.parse(I.predicate_inverse.body);
 const ob=D(oldThin,"TwoSevenEightSelectedFifthCutAt").split(":=").slice(1).join(":=").trim(),nb=D(thin,"TwoSevenEightSelectedBZeroEarlierAt").split(":=").slice(1).join(":=").trim();
 ck("whole predicate exact forward/inverse",ob===inverse.original_body&&nb===ob+inverse.appended_conjunct&&nb.slice(0,nb.length-inverse.appended_conjunct.length)===ob);
 ck("new conditional concerns only SAME e/K",inverse.appended_conjunct.includes("(B=8 → b=0 → r=0 →")&&inverse.appended_conjunct.includes("(t-1) K e"));
 const fullNames="e,K,b,r,s,f,canE,ad,width,next,maps,one,bbit,rbit,sbit,fbit,sourceFive,low1,low2,low3,low4,low5,far1,far2,far3,far4,far5,terminal,fourthCut,fifthCut";
 const proj=compact(D(thin,"selected_bzero_earlier_original"));
 ck("inverse projection drops only new history",proj.includes("obtain⟨"+fullNames+",_earlier⟩:=history")&&proj.includes("exact⟨"+fullNames+"⟩"));
 const ref=compact(D(thin,"refine_two_seven_eight_selected_bzero_earlier"));
 ck("refiner destructs original witness once",ref.includes("obtain⟨"+fullNames+"⟩:=history"));
 ck("refiner preserves all fields plus same history",ref.includes("exact⟨"+fullNames+",earlier⟩"));
 ck("refiner projects the SAME existing source head",ts.includes("congrArg (fun xs : List Nat => xs.take 4) sourceFive")&&ts.includes("simpa [B8,b0,r0] using firstFour"));
 ck("refiner calls new endpoint on SAME actual e",ts.includes("actual_eleven_five_three_eight_earlier (t-1) K e (by omega) canE selectedFour"));
 const oldEntry=D(oldThin,"previous_two_seven_eight_selected_fifth").split(":=")[0],newEntry=D(thin,"previous_two_seven_eight_selected_bzero_earlier").split(":=")[0];
 const beforeResult=s=>s.slice(s.indexOf("(t n B C"),s.lastIndexOf(" :"));
 ck("public entry hypotheses preserved",norm(beforeResult(oldEntry))===norm(beforeResult(newEntry)));
 ck("public caller invokes exact old endpoint",ts.includes("_root_.Direct196Overflow.BTwoSevenEightSelectedFifthCut.previous_two_seven_eight_selected_fifth t n B C d room Bpos Bbound Cpos Cbound can head"));
 ck("current width5 odd center explicitly ruled out",cs.includes("have center := adD.2.2.2.2 2 (by omega) (by omega) rw [current2] at center"));
 ck("same previous canonical witness and q alias",cs.includes("ZeroGapASecondActual.previous_columns t n d (by omega) can")&&(cs.match(/change nextWidth q K=n at next/g)||[]).length===2);
 ck("actual NG51211 uses exact ZeroQ helper",cs.includes("reuse11538ZeroQ[five_twelve_eleven_nongrowing_source] _ raw")&&cs.includes("reuse11538ZeroQ[actual_two_sixteen_five_impossible] (t-1) K e (by omega) canE sourceThree"));
 ck("ZeroQ private module and namespace",cs.includes("let supplier := `P196.Actual196FiveFamilyFinalFZeroQBits let space := `Actual196FiveFamilyFinalFZeroQBits"));
 ck("source frame exact incoming growing witness",cs.includes("growing_prefix_frame 5 [12,11,3] q K ad (by change 4≤K; omega) one image"));
 ck("first interior balance A5 B7 physical",cs.includes("growing_actual_interior_balance q K 1 5 7 1 ad (by decide) (by omega) one (by decide) (by decide) (by decide) (by simpa using q0) low1 (by rw [show K-1+1=K by omega]; exact one) out1"));
 ck("second interior balance A7 B4 physical",cs.includes("growing_actual_interior_balance q K 2 7 4 (carry q (K-1)) ad (by decide) (by omega) one (by decide) (by decide) (by omega) q1 low2 (by rw [show K-2+1=K-1 by omega]) out2"));
 ck("fourth scalar receives actual reflected equation",cs.includes("fourth_three_cell (q 3) (carry q (K-2)) (carry q (K-3)) (carry q (K-4)) (ad.2.2.1 3 (by omega)) (by omega) (by omega) (by omega) reverse emitted"));
 ck("fourth reverse uses physical K-4",cs.includes("rw [show K-1-3=K-4 by omega] at reverse"));
 ck("low4 direct actual carry",cs.includes("change (q 3+carry q 3)/10=1 rw [q3,low3one] <;> decide"));
 for(const n of ["notFive","notSix","notSeven","notEight"])ck("explicit width corner "+n,core.includes("have "+n+" : K≠"));
 ck("width5 reflection exact",cs.includes("show K-1-1=3 by omega,q1,q3"));
 ck("width6 reflection exact",cs.includes("show K-1-2=3 by omega,third,q3"));
 ck("width7 center exact",cs.includes("have center := ad.2.2.2.2 3 (by omega) (by omega) rw [q3] at center"));
 ck("width8 coincident physical carry exact",cs.includes("far4' : carry q 4=0 := by simpa [show K-4=4 by omega] using far4"));
 ck("new14713 actual cap SAME row",cs.includes("_root_.Direct196Overflow.BFourteenSevenThirteenExclusion.actual_fourteen_seven_thirteen_impossible (t-1) K e (by omega) canE excluded"));
 ck("complete selected growing constructor",compact(core).includes("exact⟨e,K,canE,sourceRoom,width,ad,next,maps,one,sourceFour,low1,low2one,low3one,low4,far1,far2,far3,far4⟩"));
 const ngDecl=norm(D(core,"actual_eleven_five_three_eight_earlier"));
 ck("head11 NG existing mode API",ngDecl.includes("forward_head_gt_ten_nongrowing q K ad (by omega)"));
 const target=[11,5,3,8],source=[5,12,11,3],low=[0,1,1,0],far=[1,1,0,1];
 for(let i=0;i<4;i++){
  const lo=i?low[i-1]:0,hi=i?far[i-1]:0;
  ck("NG Q source coefficient"+i,ngDecl.includes("change q "+i+"="+source[i]+" at q"+i));
  ck("NG Q low"+(i+1),ngDecl.includes("change carry q "+(i+1)+"="+low[i]+" at low"+(i+1)));
  ck("NG Q far"+(i+1),ngDecl.includes("change carry q (n-"+(i+1)+")="+far[i]+" at far"+(i+1)));
  ck("NG Q ordered inverse"+i,ngDecl.includes("reuse11538Ten[ng_old_inverse] (q "+i+") "+lo+" "+hi+" "+target[i]+" (carry q "+(i+1)+") (carry q (n-"+(i+1)+")) cell"+i));
 }
 ck("NG Q attaches growing history on SAME e",ngDecl.includes("actual_five_twelve_eleven_three_growing (t-1) n e room canE sourceFour"));
 ck("NG Q complete constructor",compact(ngDecl).includes("exact⟨e,canE,ad,next,maps,zero,sourceFour,low1,low2,low3,low4,far1,far2,far3,far4,earlier⟩"));
 const fixture=JSON.parse(I.fixture_result.body);
 ck("local fixture actually passed without occurrence claim",fixture.checked===10&&fixture.failed===0&&fixture.status==="LOCAL_ADMISSIBLE_FIXTURE_ONLY_NOT_ACTUAL_OCCURRENCE");
 const rec=JSON.parse(I.recovery.body);
 ck("core exact recovery pinned",same(rec.core,I.selected[0].source.pin));
 ck("thin fresh recovery honest identity",same(rec.selected_thin,I.selected[1].source.pin)&&rec.unpublished_thin_draft_locator!==rec.selected_thin.git_blob&&rec.unpublished_thin_draft_custody.includes("No retrieval or exact inverse"));
 ck("former full/imported computed core pins recovered",I.selected[0].full.pin.git_blob==="7f109a3123880c835d6c3e4a2b455e73a4d11b7f"&&I.selected[0].imported.pin.git_blob==="5a413abb8f228a8f4f65a7d0ebb5e6ee03fcbbc3");
 ck("former full/imported computed thin pins recovered",I.selected[1].full.pin.git_blob==="20c75ad2302e1a91fb2a8f46054824f7f6fe0be1"&&I.selected[1].imported.pin.git_blob==="62669b587ad90c846946e36b1d7707c15f56bf07");
 ck("no provider/native/old inverse operations",Object.values(I.operations).every(n=>n===0));
 const failures=checks.filter(x=>!x.pass);
 return {schema:"p196-b8-bzero-earlier-actual-author-checks-v1",checked:checks.length,passed:checks.length-failures.length,failed:failures.length,failures,checks,qualification:"Author text/API/statement/dependency checks only. Not an independent peer and not Lean/native verification."};
};
