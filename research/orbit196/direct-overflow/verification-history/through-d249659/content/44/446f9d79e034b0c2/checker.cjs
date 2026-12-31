module.exports = function verify(I) {
  const H=new Function(I.utilities.hash.body)(), D=new Function("return "+I.utilities.declaration.body)();
  const checks=[];
  const ck=(name,pass,detail=null)=>checks.push({name,pass:!!pass,...(detail===null?{}:{detail})});
  const norm=x=>x.replace(/\s+/g," ").trim(), eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const samePin=(a,b)=>["bytes","sha256","git_blob"].every(k=>a[k]===b[k]);
  const clean=s=>s.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
  const imports=s=>[...s.matchAll(/^import\s+(\S+)/gm)].map(m=>m[1]);
  const queries=s=>[...s.matchAll(/^#print axioms\s+(\S+)/gm)].map(m=>m[1]);
  const checkedBody=(label,v)=>ck(label+" complete bytes",samePin(H.pin(v.body),v.pin));
  for(const [key,v] of Object.entries(I.utilities))checkedBody("utility "+key,v);
  for(const [key,v] of Object.entries(I.origin))checkedBody("origin "+key,v);
  for(const [key,v] of Object.entries(I.author))checkedBody("author "+key,v);
  const oldBase=JSON.parse(I.origin.base125.body), oldParent=JSON.parse(I.origin.parent129.body);
  const corePlan=JSON.parse(I.selected.core.plan.body), thinPlan=JSON.parse(I.selected.thin.plan.body);
  const plans=[["core",corePlan,oldBase,125,1,127,196],["thin",thinPlan,oldParent,129,8,138,216]];
  for(const [which,p,original,np,nn,nt,ne] of plans){
    const selected=I.selected[which];
    for(const [part,v] of Object.entries(selected))checkedBody(which+" "+part,v);
    ck(which+" original whole provider count",Object.keys(p.providers).length===np);
    for(const [m,row] of Object.entries(p.providers))ck(which+" whole literal provider "+m,eq(row,original.providers[m]));
    const pending=Object.values(p.pending_providers), target=p.targets[0];
    ck(which+" pending and target counts",pending.length===nn&&p.targets.length===1&&p.target_count===1&&p.pending_provider_count===nn);
    ck(which+" target source/audits",samePin(target.source,selected.source.pin)&&samePin(target.audit,selected.full.pin)&&samePin(target.imported_audit,selected.imported.pin));
    ck(which+" target imports",eq(imports(selected.source.body),target.imports));
    ck(which+" literal audited source-only status",target.status==="SOURCE_ONLY_UNCOMPILED"&&target.object===null);
    const rows=[...Object.values(p.providers),...pending,...p.targets], byModule=Object.fromEntries(rows.map(r=>[r.module,r]));
    const graphNames=Object.keys(p.graph);
    ck(which+" graph nodes",rows.length===nt&&graphNames.length===nt&&p.node_count===nt&&new Set(rows.map(r=>r.module)).size===nt);
    ck(which+" exact row imports and no missing project nodes",rows.every(r=>eq(p.graph[r.module],r.imports)&&r.imports.every(m=>byModule[m]||p.standard_roots.includes(m))));
    ck(which+" literal standard roots",eq(p.standard_roots,["Lean","Std"]));
    let edges=0,orderGood=true;
    const order=new Map(p.topological_order.map((m,i)=>[m,i]));
    for(const m of graphNames)for(const n of p.graph[m])if(byModule[n]){edges++;if(!(order.get(n)<order.get(m)))orderGood=false;}
    ck(which+" exact project edge count",edges===ne&&p.project_import_edges===ne);
    ck(which+" topological order and acyclicity",p.topological_order.length===nt&&order.size===nt&&graphNames.every(m=>order.has(m))&&orderGood);
    const seen=new Set(), visit=m=>{if(seen.has(m)||!byModule[m])return;seen.add(m);for(const n of p.graph[m])visit(n);};
    visit(target.module);
    ck(which+" complete target closure",seen.size===nt);
    const qs=queries(selected.source.body), fullqs=queries(selected.full.body), impqs=queries(selected.imported.body);
    ck(which+" full ordered query identity",eq(qs,target.query_names)&&eq(qs,fullqs)&&eq(qs,impqs));
    ck(which+" query stage contract",eq(target.source_stage_query_contract,[qs.length,0,qs.length,qs.length]));
    ck(which+" full/imported sole target import",eq(imports(selected.full.body),[target.module])&&eq(imports(selected.imported.body),[target.module]));
    const contracts=target.contracts;
    ck(which+" full theorem and predicate counts",contracts.filter(c=>c.kind==="theorem").length===target.full_theorem_count&&contracts.filter(c=>c.kind==="definition").length===target.predicate_bodies);
    for(const c of contracts){
      const name=c.name.split(".").pop(), decl=D(selected.source.body,name);
      const before=decl.slice(0,decl.indexOf(":=")).replace(new RegExp("^(?:private\\s+)?(?:theorem|def)\\s+"+name+"\\s*"),"").trim();
      ck(which+" source literal header "+name,norm(before)===norm(c.header));
      if(c.kind==="theorem"){
        ck(which+" full literal example "+name,norm(selected.full.body).includes(norm("example "+c.header+" := "+c.name+" "+c.arguments)));
      } else {
        const body=decl.slice(decl.indexOf(":=")+2).trim();
        ck(which+" complete definition body "+name,body===c.body);
        ck(which+" fully expanded predicate audit "+name,norm(selected.full.body).includes(norm(c.name+" "+c.arguments+" = ( "+c.body+" ) := rfl")));
      }
    }
    ck(which+" no proof placeholder or reserved bare binder",!/\b(?:sorry|admit|by_contra)\b/.test(clean(selected.source.body))&&!/\b(?:let|have|intro)\s+prefix\b/.test(clean(selected.source.body)));
    ck(which+" no unapproved execution primitive",!/\b(?:native_decide|run_tac|unsafe|axiom)\b/.test(clean(selected.source.body)));
    ck(which+" zero native/provider replay metadata",p.native_actions===0&&p.provider_replays===0);
  }


  for(const [m,row] of Object.entries(corePlan.providers))ck("shared whole provider "+m,eq(row,thinPlan.providers[m]));
  for(const [m,row] of Object.entries(oldParent.pending_providers))ck("whole inherited pending row "+m,eq(row,thinPlan.pending_providers[m]));
  ck("whole fifth-port parent target becomes pending",eq(thinPlan.pending_providers[oldParent.targets[0].module],oldParent.targets[0]));
  ck("whole sixth core becomes pending",eq(thinPlan.pending_providers[corePlan.targets[0].module],corePlan.targets[0]));
  const pendingPlan=JSON.parse(I.pending_API.plan.body),pendingTarget=pendingPlan.targets[0];
  for(const part of ["source","full","imported","plan","closed_peer"])checkedBody("pending helper "+part,I.pending_API[part]);
  ck("exact pending helper row",eq(corePlan.pending_providers[I.pending_API.module],pendingTarget));
  ck("pending helper source/audits unchanged",samePin(pendingTarget.source,I.pending_API.source.pin)&&samePin(pendingTarget.audit,I.pending_API.full.pin)&&samePin(pendingTarget.imported_audit,I.pending_API.imported.pin));
  ck("pending helper has no acceptance promotion",I.pending_API.status==="SOURCE_ONLY_UNCOMPILED"&&pendingTarget.status==="SOURCE_ONLY_UNCOMPILED"&&pendingTarget.object===null);
  for(const d of I.pending_API.declarations)ck("complete pending API "+d.name,D(I.pending_API.source.body,d.name)===d.text);
  const parentName="ThreeNineTwelveTenNineElevenFifthPortAt",newName="ThreeNineTwelveTenNineElevenSixthPortAt";
  const parentBody=D(I.origin.parent_source.body,parentName).split(":=").slice(1).join(":=").trim();
  const thinBody=D(I.selected.thin.source.body,newName).split(":=").slice(1).join(":=").trim();
  ck("whole SAME fifth-port predicate plus only v<=r",thinBody===parentBody+" ∧ v≤r");
  const ts=norm(I.selected.thin.source.body),cs=norm(I.selected.core.source.body),compact=s=>s.replace(/\s/g,"");
  const witness="e,K,canE,roomK,width,ad,next,maps,one,p,r,s,u,v,w,pbit,rbit,sbit,ubit,vbit,wbit,sourceHead,low1,low2,low3,low4,low5,low6,far1,far2,far3,far4,far5,far6,pzero,active,fifthBound";
  ck("exact complete original destructor",compact(ts).includes("obtain⟨"+witness+"⟩:="));
  ck("exact complete original constructor plus sixth bound",compact(ts).includes("exact⟨"+witness+",sixthBound⟩"));
  ck("one SAME parent call",(ts.match(/actual_three_nine_twelve_ten_nine_eleven_fifth_port t n d room can head/g)||[]).length===1);
  ck("same canonical source exclusion application",ts.includes("actual_twelve_six_six_thirteen_five_fifteen_impossible (t-1) K e roomK canE sourceSix"));
  ck("violating arm selects only existing bit constraints",ts.includes("by_cases h : v≤r")&&["have rzero : r=0 := by omega","have vone : v=1 := by omega","have sone : s=1 := by omega","have uzero : u=0 := by omega"].every(x=>ts.includes(x)));
  ck("six-prefix normalization preserves same sourceHead",ts.includes("simpa [pzero,rzero,sone,uzero,vone] using sourceHead"));
  const oldTheorem=D(I.origin.parent_source.body,"actual_three_nine_twelve_ten_nine_eleven_fifth_port").split(":=")[0];
  const newTheorem=D(I.selected.thin.source.body,"actual_three_nine_twelve_ten_nine_eleven_sixth_port").split(":=")[0];
  const callerHeader=s=>s.slice(s.indexOf("(t n : Nat)"),s.lastIndexOf(" :"));
  ck("complete public caller premises unchanged",norm(callerHeader(oldTheorem))===norm(callerHeader(newTheorem)));
  for(const sup of I.suppliers){
    checkedBody("supplier "+sup.module,sup.source);
    const row=corePlan.providers[sup.module];
    ck("supplier original source identity "+sup.module,!!row&&samePin(row.source,sup.source.pin));
    ck("supplier full source imports "+sup.module,eq(imports(sup.source.body),row.imports));
    for(const d of sup.declarations)ck("whole defining API "+sup.module+"."+d.name,D(sup.source.body,d.name)===d.text);
  }
  const get=(suffix,name)=>I.suppliers.find(x=>x.module.endsWith(suffix)).declarations.find(x=>x.name===name).text;
  for(const [tag,mod] of [["Base","BFiveNineTenFifteenFourSixth"],["Ten","BTenEighteenZeroNineReturn"],["P0","BTwelveSixSixFourExclusion"]]){
    ck(tag+" exact private alias",cs.includes("macro "+JSON.stringify("reuse1266135"+tag+"[")+" n:ident "+JSON.stringify("]")+" : term => do let supplier := "+String.fromCharCode(96)+"P196.Direct196Overflow."+mod+" let space := "+String.fromCharCode(96)+"Direct196Overflow."+mod));
  }
  ck("second-ten exact private domain",I.pending_API.declarations.find(d=>d.name==="second_ten_cell").text.includes("(reverse : b=(x+z)/10)")&&I.pending_API.declarations.find(d=>d.name==="second_ten_cell").text.includes("(emission : 10=(x+1)%10+b) : x=18 ∧ b=1"));
  ck("all four actual public room-six premises",corePlan.targets[0].contracts.every(c=>c.header.includes("(room : 6≤n)")&&!c.header.includes("7≤n")));
  ck("width-six symmetry helper exact scope",norm(D(I.selected.core.source.body,"six_room")).includes("(ad : Admissible n q) (room : 6≤n) (different : q 0≠q 5) : 7≤n"));
  ck("width-six collision exact reflection",cs.includes("have idx : n-1-0=5 := by omega have sym := ad.2.2.2.1 0 (by omega) rw [idx] at sym exact False.elim (different sym)"));
  ck("actual unequal ends derive room-seven before predecessor",cs.includes("have wide : 7≤n := six_room (columnSum d n) n (canonical_admissible _ _ _ can) room (by omega)")&&cs.indexOf("have wide : 7≤n")<cs.indexOf("actual_head_one_growing_predecessor t n d"));
  ck("actual head-one growing API exact arguments",cs.includes("actual_head_one_growing_predecessor t n d (by omega) (by omega) can current0"));
  ck("growing local q mode normalized",cs.includes("change carry q K=1 at one"));
  ck("growing width equality exact",cs.includes("have width : K+1=n := by simpa [nextWidth,one] using next"));
  ck("interior sixth justified from derived width",7-1===6&&5<6&&norm(D(I.selected.core.source.body,"actual_one_ten_fifteen_five_seventeen_eighteen_impossible")).includes("reuse1266135Ten[growing_emission] q K 5 ad (by decide) (by omega) one"));
  ck("four current actual clocks",(cs.match(/have clock := actual_width_five_three t n d \(by omega\) can/g)||[]).length===4);
  ck("three ordinary predecessor calls",(cs.match(/ZeroGapASecondActual.previous_columns t n d \(by omega\) can/g)||[]).length===3);
  ck("four exact local-q width normalizations",(cs.match(/change nextWidth q K=n at next/g)||[]).length===4);
  ck("two low-second mode API calls",(cs.match(/reuse1266135P0\[low_second_nongrowing\]/g)||[]).length===2);
  ck("head3/second1 API argument alignment",cs.includes("q K 3 1 ad (by omega) (by decide) (by decide) (by decide) out0 out1"));
  ck("head6/second3 API argument alignment",cs.includes("q K 6 3 ad (by omega) (by decide) (by decide) (by decide) out0 out1"));
  ck("head12 nongrowing API exact",cs.includes("forward_head_gt_ten_nongrowing q K ad (by omega)"));
  ck("three NG same-width substitutions",(cs.match(/have width : K=n := by simpa \[nextWidth,zero\] using next subst K/g)||[]).length===3);
  const cases=[
    {name:"actual_three_one_eleven_twelve_fifteen_eighteen_impossible",out:[3,1,11,12,15,18],src:[1,10,15,5,17,18],low:[0,1,1,0,1,1],far:[1,1,0,1,1,1],inverses:5},
    {name:"actual_six_three_three_six_twelve_seventeen_impossible",out:[6,3,3,6,12,17],src:[3,1,11,12,15,18],low:[0,0,1,1,1,1],far:[0,1,1,1,1,0],inverses:6},
    {name:"actual_twelve_six_six_thirteen_five_fifteen_impossible",out:[12,6,6,13,5,15],src:[6,3,3,6,12,17],low:[0,0,0,0,1,1],far:[0,0,0,1,1,0],inverses:6}
  ];
  let cellCount=0,inverseCount=0;
  for(const row of cases){
    const d=norm(D(I.selected.core.source.body,row.name));
    for(let i=0;i<6;i++){
      const lo=i===0?0:row.low[i-1],hi=i===0?0:row.far[i-1],y=row.out[i];
      ck(row.name+" actual output "+i,d.includes("have out"+i+" : nextColumns q K "+i+"="+y+" := (maps "+i+" (by omega)).trans (congrArg (fun xs : List Nat => xs.getD "+i+" 0) head)"));
      ck(row.name+" exact physical cell "+i,d.includes("have cell"+i+" := reuse1266135Ten[ng_cell] q n "+i+" "+lo+" "+hi+" "+y+" ad (by omega) zero "+(i===0?"rfl zero":"low"+i+" far"+i)+" out"+i));
      ck(row.name+" original low equation "+i,row.low[i]===Math.floor((row.src[i]+lo)/10));
      ck(row.name+" original reverse equation "+i,hi===Math.floor((row.src[i]+row.far[i])/10));
      ck(row.name+" original emission equation "+i,y+10*(row.low[i]+hi)===2*row.src[i]+lo+row.far[i]);
      cellCount++;
      if(i<row.inverses){
        ck(row.name+" inverse exact arguments "+i,d.includes("(q "+i+") "+lo+" "+hi+" "+y+" (carry q "+(i+1)+") (carry q (n-"+(i+1)+")) cell"+i+" (by decide) (by decide) (by decide) (by decide)"));
        ck(row.name+" coefficient normalization "+i,d.includes("change q "+i+"="+row.src[i]+" at q"+i));
        ck(row.name+" low normalization "+i,d.includes("change carry q "+(i+1)+"="+row.low[i]+" at low"+(i+1)));
        ck(row.name+" reflected normalization "+i,d.includes("change carry q (n-"+(i+1)+")="+row.far[i]+" at far"+(i+1)));
        ck(row.name+" inverse allowed output "+i,1<=y&&y<=17&&y!==9);
        inverseCount++;
      }
    }
  }
  ck("exact17 inverse applications",inverseCount===17&&(cs.match(/:= reuse1266135Ten\[ng_old_inverse\]/g)||[]).length===17);
  ck("exact18 physical NG cells",cellCount===18&&(cs.match(/:= reuse1266135Ten\[ng_cell\]/g)||[]).length===18);
  ck("output18 handled directly within its actual cell",cs.includes("have cell5 := reuse1266135Ten[ng_cell] q n 5 1 1 18 ad (by omega) zero low5 far5 out5 have q5 : q 5=18 := by obtain ⟨bound,abit,bbit,low,high,emission⟩ := cell5 omega"));
  ck("NG18 low0 impossible arithmetic bound",18+10>2*8+1+1);
  ck("NG18 low1 maximal source identity",18+20===2*18+1+1&&18+20>2*17+1+1);
  for(const [callee,src] of [["actual_one_ten_fifteen_five_seventeen_eighteen_impossible",[1,10,15,5,17,18]],["actual_three_one_eleven_twelve_fifteen_eighteen_impossible",[3,1,11,12,15,18]],["actual_six_three_three_six_twelve_seventeen_impossible",[6,3,3,6,12,17]]]){
    ck("exact SAME recursive application "+callee,cs.includes("exact "+callee+" (t-1) n e room canE sourceSix"));
    ck("exact SAME six-prefix "+callee,cs.includes("have sourceSix : wordPrefix q 6=["+src.join(",")+"]"));
  }
  const gt=norm(D(I.selected.core.source.body,"actual_one_ten_fifteen_five_seventeen_eighteen_impossible"));
  ck("first growing frame exact arguments",gt.includes("reuse1266135Base[growing_first] q K 1 ad (by omega) (by decide) (by decide) one out0"));
  for(let i=1;i<=5;i++)ck("growing reflected carry bit bound "+i,gt.includes("have bit"+i+" := carry_bounded q K ad.2.2.1 (K-"+i+") (by omega)"));
  for(const i of [1,3,4]){
    ck("growing actual reverse recurrence "+i,gt.includes("(folded_carry_transition q K "+i+" (by omega) ad.2.2.2.1).2"));
    ck("growing actual reflected index "+i,gt.includes("show K-1-"+i+"=K-"+(i+1)+" by omega"));
  }
  for(const i of [1,3,4,5])ck("exact growing emission arguments "+i,gt.includes("reuse1266135Ten[growing_emission] q K "+i+" ad (by decide) (by omega) one"));
  ck("second-ten carries and coefficient exact",gt.includes("reuse1266135P0[second_ten_cell] (q 1) (carry q (K-1)) (carry q (K-2)) (ad.2.2.1 1 (by omega)) (by omega) (by omega) reverse1 equation1"));
  ck("second-ten equation normalized from output10",gt.includes("have equation1 : 10=(q 1+1)%10+carry q (K-1) := by omega"));
  ck("third15 interior balance exact17 arguments",gt.includes("growing_actual_interior_balance q K 2 9 6 1 ad (by decide) (by omega) one (by decide) (by decide) (by decide) q1 low2 (by rw [show K-2+1=K-1 by omega]; exact far1) out2"));
  ck("new fifth-cell helper binds correct reversed ports",gt.includes("five_after_six_cell (q 3) (carry q (K-2)) (carry q (K-3)) (carry q (K-4)) (ad.2.2.1 3 (by omega)) (by omega) (by omega) (by omega) reverse3 emitted3"));
  ck("same low3 follows both exact equalities",gt.includes("have low3one : carry q 3=1 := low3.trans far2one"));
  ck("fourth source emission uses actual far4zero",gt.includes("rw [out4,q3,low4,far4zero] at emitted4"));
  ck("fourth reverse uses same source q4 and far5",gt.includes("rw [show K-1-4=K-5 by omega,far4zero] at reverse4"));
  ck("source fifth7 and outgoing low5zero",gt.includes("have q4 : q 4=7 := by omega")&&gt.includes("change (q 4+carry q 4)/10=0 rw [q4,low4]"));
  ck("sixth18 exact final bound API",gt.includes("growing_output_bounds 7 0 18 (q 5) (carry q (K-5)) (by decide) (by omega) reverse4.symm emitted5"));
  ck("new scalar helper full input and output contract",norm(D(I.selected.core.source.body,"five_after_six_cell")).includes("(reverse : z=(x+w)/10) (emission : 5=(x+b)%10+(6+9*b+z)%10) : b=1 ∧ x=9 ∧ z=0 ∧ w=0 ∧ (x+b)/10=1"));
  ck("new scalar explicit b alternatives",cs.includes("rcases (show b=0 ∨ b=1 by omega) with rfl | rfl"));
  ck("b0 emission minimum contradicts5",6>5);
  ck("b1 zero residue gives bounded x9",9+1===10&&19>18&&0+1!==0);
  ck("x9 reversezero forces wzero",Math.floor((9+0)/10)===0&&Math.floor((9+1)/10)===1);
  ck("same critical growing fourth emission",5===(9+1)%10+(6+9+0)%10);
  ck("q4 selected7 produces fifth17 and low5zero",17===(7+1)%10+(9+0)%10&&Math.floor((7+1)/10)===0);
  ck("sixth bound contradicts required18",18>7+10);
  const cells=JSON.parse(I.author.cell_results.body),author=JSON.parse(I.author.results.body);
  ck("original author source checks retained",author.checked===52&&author.failed===0);
  ck("original local evidence preserved with qualification",cells.checked===6&&cells.failed===0&&cells.qualification.includes("uncompiled"));
  for(let j=0;j<3;j++){
    const row=cases[2-j],s=cells.rows[j][0];
    ck("saved original NG row matches exact independent equations "+j,cells.rows[j].length===1&&eq(s.q,row.src)&&eq(s.low,row.low)&&eq(s.far,row.far)&&eq(cells.chain[j],row.out));
  }
  const cell=cells.cells[0];
  ck("saved critical cell original equations",cells.cells.length===1&&cell.b===1&&cell.x===9&&cell.z===0&&cell.w===0&&cell.low===1&&cell.z===Math.floor((cell.x+cell.w)/10)&&5===(cell.x+cell.b)%10+(6+9*cell.b+cell.z)%10);
  ck("saved output18 local empty list retained",eq(cells.impossible,[]));
  ck("saved neighboring17 surviving row retained without occurrence claim",cells.surviving.length===1&&eq(cells.surviving[0].q,[10,18,15,9,7,9])&&cells.surviving[0].low===0&&cells.surviving[0].hi===1);
  ck("violating thin arm exact full six-prefix",eq([12,6+9*0,6+9*0,4+9*1,5+9*0,6+9*1],[12,6,6,13,5,15]));
  ck("no unexecuted activity promoted",I.scope.native_actions===0&&I.scope.provider_replays===0&&I.scope.object_acquisitions===0&&I.scope.source_edits===0&&I.scope.old_inverse_graph_reruns===0);
  const failed=checks.filter(x=>!x.pass);
  return {schema:"p196-3912-p0-sixth-independent-whole-peer-result-v1",checked:checks.length,passed:checks.length-failed.length,failed:failed.length,failures:failed,checks,scope:"Executed source/metadata/statement/ordered-witness and fixed original coefficient checks only. No Lean/kernel execution, accepted-proof replay or inverse enumeration."};
};
