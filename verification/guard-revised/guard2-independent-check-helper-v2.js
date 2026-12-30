return function(H,Sraw,B,E,C,previousRaw,failed,actual){
const checks=[],need=(v,c)=>{checks.push({condition:c,pass:!!v});if(!v)throw Error(c);};
const order=v=>Array.isArray(v)?v.map(order):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,order(v[k])])):v;
const eq=(a,b)=>JSON.stringify(order(a))===JSON.stringify(order(b)),clone=x=>JSON.parse(JSON.stringify(x));
const S=JSON.parse(Sraw),P=JSON.parse(previousRaw),PB=Object.fromEntries(P.records.filter(r=>typeof r.complete_utf8==="string").map(r=>[r.role,r.complete_utf8]));
PB["hosted/source-handoff.json"]=E["history/previous-source-handoff.json"];
const roles=["hosted/source-handoff.json","hosted/plan.json","hosted/outercatalog_driver.py","hosted/policy.json","hosted/hosted_outercatalog.py","hosted/test_hosted_outercatalog.py","hosted/inputs.json","hosted/grant.template.json","hosted/root-source-approval.template.json","hosted/selection.template.json","author/render.js","workflow/verify-outercatalog-hosted-diagnostic.yml.in"];
need(C.pairs.length===12&&eq(C.pairs.map(p=>p.after_role).sort(),roles.slice().sort()),"exact twelve changed roles");
let spans=0;
for(const p of C.pairs){
 need(p.before_role===p.after_role&&p.before_complete_utf8===PB[p.before_role],"whole predecessor "+p.before_role);
 need(p.after_complete_utf8===(B[p.after_role]??E[p.after_role]),"whole successor "+p.after_role);
 need(eq(H.pin(p.before_complete_utf8),p.before)&&eq(H.pin(p.after_complete_utf8),p.after),"whole pair pins "+p.after_role);
 let priorEnd=0,after="",inverse="",newCursor=0;
 for(const s of p.spans){
  need(s.offset_utf16>=priorEnd&&H.utf8(p.before_complete_utf8.slice(0,s.offset_utf16)).length===s.offset_utf8,"ordered exact coordinates "+p.after_role+" "+spans);
  need(p.before_complete_utf8.slice(s.offset_utf16,s.offset_utf16+s.before.length)===s.before,"exact before span "+p.after_role+" "+spans);
  const literal=p.before_complete_utf8.slice(priorEnd,s.offset_utf16);
  after+=literal+s.after;inverse+=p.after_complete_utf8.slice(newCursor,newCursor+literal.length)+s.before;
  need(p.after_complete_utf8.slice(newCursor,newCursor+literal.length)===literal&&p.after_complete_utf8.slice(newCursor+literal.length,newCursor+literal.length+s.after.length)===s.after,"literal exterior and exact after span "+p.after_role+" "+spans);
  newCursor+=literal.length+s.after.length;priorEnd=s.offset_utf16+s.before.length;spans++;
 }
 after+=p.before_complete_utf8.slice(priorEnd);inverse+=p.after_complete_utf8.slice(newCursor);
 need(after===p.after_complete_utf8&&inverse===p.before_complete_utf8,"full forward and inverse "+p.after_role);
}
need(spans===16,"exact sixteen spans");
const oldPolicy=JSON.parse(PB["hosted/policy.json"]),policy=JSON.parse(B["hosted/policy.json"]),normalized=clone(policy);
for(const k of ["handoff","local_plan","driver","canonical_P196_tree","prepared_source_delta"])normalized[k]=oldPolicy[k];
need(eq(normalized,oldPolicy),"all execution limits commands flags runtime and permissions literal");
const nd=clone(policy.prepared_source_delta);
for(const k of ["before","after","proof_edit","independent_source_review","computed_P196_tree","selected_source_bytes"])nd[k]=oldPolicy.prepared_source_delta[k];
need(eq(nd,oldPolicy.prepared_source_delta),"all proof-selection acceptance boundaries literal");
const oldPlan=JSON.parse(PB["hosted/plan.json"]),plan=JSON.parse(B["hosted/plan.json"]),np=clone(plan),target="P196.Periodic.PeriodFour.Foundations.Guard";
need(plan.modules.length===25&&oldPlan.modules.length===25,"twenty-five modules");
let selected=0;
for(let i=0;i<25;i++){if(plan.modules[i].module===target){selected++;np.modules[i].identity=oldPlan.modules[i].identity;}else need(eq(plan.modules[i],oldPlan.modules[i]),"unchanged plan row "+i);}
np.handoff=oldPlan.handoff;need(selected===1&&eq(np,oldPlan),"only selected Guard identity and handoff alter plan");
const oldH=JSON.parse(E["history/previous-source-handoff.json"]),newH=JSON.parse(E["hosted/source-handoff.json"]),nh=clone(newH);
const replacements=["canonical_commit","canonical_tree","P196_tree","whole_canonical_source_records","source_preparation","historical_source_preparations","failed_diagnostic_source_chain"];
for(const k of replacements){if(Object.hasOwn(oldH,k))nh[k]=oldH[k];else delete nh[k];}
need(newH.original_full_source_equality[13].module===target&&newH.original_full_source_equality[13].canonical_sha256==="c49cb32af663bc3bd6cabfc9674e3a473c21e70ab27f80983407962a6ca4591c"&&newH.original_full_source_equality[13].same===false,"updated Guard comparison remains unequal to original full source");
nh.original_full_source_equality[13].canonical_sha256=oldH.original_full_source_equality[13].canonical_sha256;
need(newH.scope==="Fresh diagnosis of the same 25-module closure with the second reviewed Guard proof-body replacement. The earlier failed source bodies, original FULL failure and both Guard diagnostic failures remain distinct historical records; no compilation, kernel replay, axiom or object acceptance transfers.","exact new source-scope qualification");
nh.scope=oldH.scope;
need(eq(nh,oldH),"all retained handoff mathematics protocol and original failures literal");
need(eq(newH.historical_source_preparations,[...(oldH.historical_source_preparations||[]),oldH.source_preparation]),"previous preparation retained whole");
const oldRows=Object.fromEntries(oldH.whole_canonical_source_records.map(r=>[r.module,r])),rows=newH.whole_canonical_source_records,byModule=Object.fromEntries(rows.map(r=>[r.module,r]));
need(rows.length===25&&Object.keys(byModule).length===25,"source domain unique");
for(const row of rows){
 need(row.mode==="100644"&&eq(H.pin(row.complete_utf8),row.identity),"whole source identity "+row.module);
 if(row.module!==target)need(eq(row,oldRows[row.module]),"literal source row "+row.module);
 else{const q=clone(row);q.identity=oldRows[target].identity;q.complete_utf8=oldRows[target].complete_utf8;need(eq(q,oldRows[target]),"Guard path imports mode and module literal");need(row.identity.git_blob==="7eb14f38f33e3012d5e14b9778b60c5f63625cee","actual Guard2 leaf");}
}
need(rows.reduce((s,r)=>s+r.identity.bytes,0)===486577,"exact source byte total");
const edges=rows.flatMap(r=>r.imports.filter(i=>i.startsWith("P196.")).map(i=>[r.module,i]));
need(edges.length===30&&edges.every(e=>byModule[e[1]]),"complete project import closure");
const visiting=new Set(),visited=new Set();function visit(m){need(!visiting.has(m),"acyclic "+m);if(visited.has(m))return;visiting.add(m);for(const i of byModule[m].imports)if(i.startsWith("P196."))visit(i);visiting.delete(m);visited.add(m);}for(const r of rows)visit(r.module);
need(visited.size===25,"whole closure traversed");
for(const role of ["hosted/bootstrap.py","hosted/fetch_runtime.py","hosted/restore_runtime.py","preserved/test_outercatalog_driver.py","workflow/seal-failure-receipt.py"])need(B[role]===PB[role],"literal runtime and supervision source "+role);
const testPair=C.pairs.find(p=>p.after_role==="hosted/test_hosted_outercatalog.py");
need(testPair.spans.length===3&&testPair.spans.every(s=>s.before.startsWith("self.assertEqual(")&&s.after.startsWith("self.assertEqual(")),"exactly three current data assertions updated");
const methods=raw=>[...raw.matchAll(/^    def (test\w*)\(/gm)].map(m=>({name:m[1],start:m.index}));
const mt=methods(testPair.before_complete_utf8),nt=methods(testPair.after_complete_utf8);need(mt.length===20&&eq(mt.map(m=>m.name),nt.map(m=>m.name)),"same twenty owned test methods");
for(let i=0;i<19;i++)need(testPair.before_complete_utf8.slice(mt[i].start,mt[i+1].start)===testPair.after_complete_utf8.slice(nt[i].start,nt[i+1].start),"literal previous owned test "+mt[i].name);
need(policy.flags.includes("-DwarningAsError=true")&&policy.proof_commands.compiles===25&&policy.proof_commands.official_same_object_replays===25&&policy.proof_commands.total===51,"strict compile same-object replay and audit domain");
need(newH.P196_tree==="8592313dbc985ae531111503b424ecaad1130cc8"&&actual.commit==="50cd11b7df6d690097a00b2f2e7b4c7a238c77cd"&&actual.tree==="97e79f2b5246e711e9833d0b902ec0ec61a14fd8"&&actual.P196===newH.P196_tree,"independent actual source candidate binding");
const render=new Function(B["author/render.js"])()(H,B["hosted/inputs.json"],B["hosted/bootstrap.py"],B["hosted/selection.template.json"]);
need(render.workflow===B["workflow/verify-outercatalog-hosted-diagnostic.yml.in"]&&render.bound===false,"exact inert workflow reproduction");
need(failed.whole_validation.inventory_exact_matches===132&&failed.whole_validation.member_validation.member_count===134&&failed.whole_validation.original_owned_tests.tests===20&&failed.whole_validation.original_owned_tests.status==="PASS","current complete failed-run custody separately closed");
return {schema:"p196.guard2.root-independent-source-check.v1",status:"PASS_SOURCE_ONLY",source:H.pin(Sraw),checks:checks.length,conditions:checks,pairs:12,spans:16,modules:25,imports:30,source_bytes:486577,owned_methods:20,prior_methods_literal:19,current_native:null,current_controller:null,source_author:"/root/portable_final_gate_context",reviewer:"/root",qualification:"Independent complete-pair inversion, exact policy/plan/source/protocol comparisons and import closure; author replay is separate. Historical failed native execution remains failed. Actual bound controller requires its own exact review."};
};