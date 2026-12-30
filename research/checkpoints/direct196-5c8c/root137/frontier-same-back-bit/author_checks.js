function run(I,O,S,H,G) {
 const checks=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const check=(label,ok,detail)=>{const r={label,ok:!!ok};if(detail!==undefined)r.detail=detail;checks.push(r);};
 const pin=(s,p)=>typeof s==="string"&&H.utf8(s).length===p.bytes&&H.sha256(s)===p.sha256&&G(s)===p.git_blob;
 const imports=s=>[...s.matchAll(/^import\s+([^\n]+)/gm)].flatMap(x=>x[1].trim().split(/\s+/));
 const P=JSON.parse(I.plan_text),srcs=S.provider_sources,both=I.core_source+"\n"+I.thin_source;
 check("source-only selection",P.status==="SOURCE_ONLY_UNCOMPILED");
 for(let i=0;i<2;i++){
  const k=i?"thin":"core",s=I[k+"_source"],a=I[k+"_audit"],t=P.targets[i];
  check(k+" exact source identity",pin(s,t.source));check(k+" exact full audit identity",pin(a,t.audit));
  check(k+" exact imports",eq(imports(s),t.imports));
  check(k+" no admissions or custom axioms",!(/\b(sorry|admit)\b|^\s*axiom\s/m.test(s+a)));
  check(k+" no unavailable by_contra",!(/\bby_contra\b/.test(s)));
  check(k+" no reserved prefix binder",!(/(?:have|let)\s+prefix\s*[:=]|\(prefix\s*:/.test(s)));
  check(k+" uncompiled status",s.includes("SOURCE_ONLY_UNCOMPILED"));
  for(const n of [...t.theorem_endpoints,...t.definition_endpoints]){
   check(k+" source axiom print "+n,s.includes("#print axioms "+n));
   check(k+" audit axiom print "+n,a.includes("#print axioms "+n));
  }
 }
 check("two public theorems",[...both.matchAll(/^theorem\s+/gm)].length===2);
 check("one expanded predicate",[...both.matchAll(/^def\s+/gm)].length===1);
 check("three new private proof helpers",[...both.matchAll(/^private theorem\s+/gm)].length===3);
 const expected=[
  ["actual_ten_four_thirteen_eighteen_far_four_zero","4=[10,4,13,18]","carry (columnSum d n) (n-4)=0"],
  ["previous_five_one_fifteen_fourteen_back_bit","4=[5,1,15,14]","FiveOneFifteenFourteenBackBitAt t n d"]
 ];
 check("two complete public contracts",I.contracts.length===2);
 for(let i=0;i<2;i++){
  const c=I.contracts[i],[n,head,result]=expected[i],s=I[c.target+"_source"],a=I[c.target+"_audit"];
  check("complete public header "+n,c.name===n&&s.includes(c.header+" := by"));
  check("complete full typed audit "+n,a.includes(c.audit));
  check("only canonical/head entrance "+n,c.header.includes("(t n : Nat) (d : Nat → Nat)")&&c.header.includes("(can : Canonical (orbit 196 t) d n)")&&c.header.includes("(head : wordPrefix (columnSum d n) "+head+")")&&!(/\((?:room|clock|age|wide|positive)\s*:/.test(c.header)));
  check("exact conclusion "+n,c.header.replace(/\s+/g," ").endsWith(": "+result));
 }
 const D=I.inverse,marker="∃ (u v w : Nat → Nat) (W a b c f : Nat),\n    ";
 check("whole parent declaration",I.parent_bodies[D.parent_module].source.includes(D.parent_declaration));
 check("whole selected predicate source",I.thin_source.includes("def FiveOneFifteenFourteenBackBitAt (t n : Nat) (d : Nat → Nat) : Prop :=\n  "+D.selected_body));
 check("expanded predicate audit literal",I.thin_audit.includes("=\n  ("+D.selected_body+") := rfl"));
 check("predicate type audit",I.thin_audit.includes("FiveOneFifteenFourteenBackBitAt :\n  Nat → Nat → (Nat → Nat) → Prop)"));
 check("whole parent body extraction",D.parent_body===D.parent_declaration.split(": Prop :=\n  ")[1].trim());
 check("exact old inner extraction",D.parent_body.split(marker).length===2&&D.parent_body.split(marker)[1]===D.parent_inner);
 check("full forward construction",D.selected_body===D.parent_body.split(marker)[0]+marker+"("+D.parent_inner+") ∧ b+f≤1");
 check("complete inverse without dropped old conjunct",D.selected_body.replace("("+D.parent_inner+") ∧ b+f≤1",D.parent_inner)===D.parent_body);
 check("66 old fields",I.parent_fields.length===66);
 for(let i=0;i<I.parent_fields.length;i++)check("literal retained old field "+(i+1),D.parent_inner.includes(I.parent_fields[i][0]));
 const destruct=I.thin_source.match(/rcases retained with ⟨([\s\S]*?)⟩\n  by_cases/);
 check("66 retained proof projections",!!destruct&&destruct[1].split(",").map(x=>x.trim()).length===66);
 check("same existential witness and whole original proof",I.thin_source.includes("⟨can,head,room,clock,u,v,w,W,a,b,c,f,original,?_⟩"));
 check("one LowBit supplier invocation",(I.thin_source.match(/BFiveOneFifteenFourteenLowBit\.previous_five_one_fifteen_fourteen_low_bit/g)||[]).length===1);
 check("no fresh predecessor selection in thin",!I.thin_source.includes("previous_columns"));
 check("same canonical w in port call",I.thin_source.includes("(t-3) W w canWFixed exactHead"));
 check("all old selected bit constraints retained",D.parent_inner.includes("a+b≤1")&&D.parent_inner.includes("a≤c"));
 check("new constraint only b plus f",D.appended==="b+f≤1"&&D.selected_body.endsWith("∧ b+f≤1"));
 check("138 accepted rows",Object.keys(P.providers).length===138&&P.accepted_provider_count===138);
 check("six pending rows",Object.keys(P.pending_providers).length===6&&P.pending_provider_count===6);
 check("two targets",P.targets.length===2&&P.target_count===2);
 check("146 total nodes",P.node_count===146);
 check("old138 whole rows literal",eq(P.providers,O.providers));
 for(const [m,row] of Object.entries(P.providers)){
  check("accepted whole origin row "+m,eq(row,O.providers[m]));
  check("accepted source identity "+m,pin(srcs[m],row.source));
  check("accepted actual imports "+m,eq(imports(srcs[m]),row.imports));
 }
 const oldPending={...O.pending_providers,...Object.fromEntries(O.targets.map(x=>[x.module,x]))};
 for(const [m,row]of Object.entries(P.pending_providers)){
  const b=I.parent_bodies[m];
  check("pending whole inherited row "+m,eq(row,oldPending[m]));
  check("pending source body "+m,!!b&&pin(b.source,row.source));
  check("pending full audit body "+m,!!b&&pin(b.audit,row.audit));
  check("pending imports "+m,!!b&&eq(imports(b.source),row.imports));
  check("pending status retained "+m,row.status==="SOURCE_ONLY_UNCOMPILED");
 }
 const all={...P.providers,...P.pending_providers,...Object.fromEntries(P.targets.map(x=>[x.module,x]))};
 const graph={},order=[],active=new Set,done=new Set,roots=new Set;
 function visit(m){
  if(done.has(m))return;
  if(active.has(m)||!all[m])throw Error("invalid dependency "+m);
  active.add(m);graph[m]=all[m].imports.filter(x=>x.startsWith("P196."));
  for(const x of all[m].imports){if(x.startsWith("P196."))visit(x);else roots.add(x);}
  active.delete(m);done.add(m);order.push(m);
 }
 for(const t of P.targets)visit(t.module);
 check("whole graph exact",eq(graph,P.graph));
 check("whole dependency-first order exact",eq(order,P.topological_order));
 check("all rows reachable",done.size===146&&done.size===Object.keys(all).length);
 check("223 exact project edges",Object.values(graph).reduce((n,a)=>n+a.length,0)===223&&P.project_import_edges===223);
 check("Lean and Std roots only",eq([...roots].sort(),["Lean","Std"])&&eq(P.standard_runtime_roots,["Lean","Std"]));
 function reach(m,set=new Set){if(set.has(m))return set;set.add(m);for(const x of graph[m])reach(x,set);return set;}
 for(const r of P.minimal_targets){
  const z=reach(r.module);
  check("minimal actual project nodes "+r.module,z.size===r.project_nodes);
  check("minimal actual accepted count "+r.module,[...z].filter(x=>P.providers[x]).length===r.accepted_providers);
  check("minimal actual pending count "+r.module,[...z].filter(x=>P.pending_providers[x]).length===r.pending_providers);
 }
 check("core standalone accepted-only139",P.minimal_targets[0].project_nodes===139&&P.minimal_targets[0].pending_providers===0);
 check("17 complete API bodies",I.apis.length===17);
 for(const a of I.apis){
  check("whole accepted API body "+a.module+"."+a.name,typeof a.declaration==="string"&&srcs[a.module].includes(a.declaration));
  check("API defining source identity "+a.module+"."+a.name,pin(srcs[a.module],a.source_pin));
  check("no literal accepted proof copied "+a.module+"."+a.name,!both.includes(a.declaration.trim()));
 }
 const tick=String.fromCharCode(96);
 check("official Ten private name",I.core_source.includes("let supplier := "+tick+"P196.Direct196Overflow.BTenEighteenZeroNineReturn")&&I.core_source.includes("let space := "+tick+"Direct196Overflow.BTenEighteenZeroNineReturn"));
 check("official Band private name",I.core_source.includes("let supplier := "+tick+"P196.Actual196BandP1EscapeRestriction")&&I.core_source.includes("let space := "+tick+"Actual196BandP1EscapeRestriction"));
 check("official private-name bridge",(I.core_source.match(/Lean\.mkPrivateNameCore/g)||[]).length===2);
 check("Ten exact four private calls",eq([...new Set([...I.core_source.matchAll(/accepted1041318Ten\[([A-Za-z][A-Za-z0-9_]*)\]/g)].map(x=>x[1]))].sort(),["actual_room_five_of_three","growing_emission","ng_cell","ng_old_inverse"].sort()));
 check("Band exact frame call",I.core_source.includes("accepted1041318Band[ten_head_growing_four_frame]"));
 check("accepted general balance called",I.core_source.includes("growing_source_balance\n    5 8 1"));
 check("accepted upper-one18 exclusion called",I.core_source.includes("exact nongrowing_eighteen_upper_one_impossible"));
 check("actual predecessor selected once",(I.core_source.match(/ZeroGapASecondActual\.previous_columns/g)||[]).length===1);
 check("derived width from actual head",I.core_source.includes("accepted1041318Ten[actual_room_five_of_three]"));
 check("canonical admissibility both rows",I.core_source.includes("have adD : Admissible n (columnSum d n)")&&I.core_source.includes("have adR : Admissible R (columnSum r R)"));
 check("full own map passed into propagation",I.core_source.includes("R adR adD roomR grow maps"));
 check("legal growing low1zero retained",I.core_source.includes("have low1 : carry q 1=0"));
 check("complete induction invariant",I.core_source.includes("q (4+j-1)=9 ∧ carry q (4+j)=0 ∧\n      carry q (R-(4+j))=1 ∧ carry p (R+1-(4+j))=1"));
 check("original two-row reverse equations",I.core_source.includes("folded_carry_transition q R (4+j)")&&I.core_source.includes("folded_carry_transition p (R+1) (4+j)"));
 check("full finite terminal retained",I.core_source.includes("propagation (R-4)")&&I.core_source.includes("change 0=1 at terminal"));
 const F=new Function(I.scalar_program)(),modes={nongrowing:F.ng([10,4,13,18]),growing:F.growing([10,4,13,18]),first_three:F.ng([10,4,13])};
 check("complete local modes reproducible",eq(modes,I.scalar_modes));
 check("nongrowing fourth impossible",modes.nongrowing.length===0);
 check("NG first-three exact physical cells",eq(modes.first_three,[{source:[5,2,6],low:[0,0,0],far:[0,0,1]}]));
 check("growing complete physical profile",eq(modes.growing,[{source:[9,14,8,9],low:[0,1,0,0],far:[1,0,1,1]}]));
 const step=[];for(let x=0;x<=18;x++)for(let g=0;g<2;g++)for(let h=0;h<2;h++){const y=x%10;if(Math.floor((x+g)/10)===1&&Math.floor((y+h)/10)===1)step.push({x,g,h,y,lowNext:Math.floor(x/10)});}
 check("one-step equation evidence exact",eq(step,I.carry_step_rows));
 check("only repeat state9 low0 both far1",eq(step,[{x:9,g:1,h:1,y:9,lowNext:0}]));
 for(let R=4;R<=12;R++){let good=4+(R-4)===R;for(let j=0;4+j<R;j++)good=good&&(R-1-(4+j)===R-(4+j+1))&&(R+1-1-(4+j)===R+1-(4+j+1));check("small reflected-index arithmetic diagnostic R"+R,good);}
 const original=[],selected=[],low=[],back=[];
 for(let a=0;a<2;a++)for(let b=0;b<2;b++)for(let c=0;c<2;c++)for(let f=0;f<2;f++){
  if(c===0&&(b!==0||f!==0))continue;const x={a,b,c,f};original.push(x);
  if(a+b>1)continue;selected.push(x);if(a>c)continue;low.push(x);if(b+f<=1)back.push(x);
 }
 check("old10 then8 then7 profiles",original.length===10&&selected.length===8&&low.length===7);
 check("new exact6 bit profiles",eq(back.map(x=>""+x.a+x.b+x.c+x.f),["0000","0010","0011","0110","1010","1011"]));
 check("only0111 removed",eq(low.filter(x=>x.b+x.f>1).map(x=>""+x.a+x.b+x.c+x.f),["0111"]));
 function image(q){const carry=[0];for(const x of q)carry.push(Math.floor((x+carry[carry.length-1])/10));const digits=q.map((x,i)=>(x+carry[i])%10);if(carry[q.length])digits.push(carry[q.length]);return{carry,q:digits.map((x,i)=>x+digits[digits.length-1-i])};}
 function admissible(q){return q.length>0&&q[0]>0&&q.every((x,i)=>x>=0&&x<=18&&x===q[q.length-1-i]&&(i!==q.length-1-i||x%2===0));}
 const examples=[];
 for(const ex of I.local_examples){let q=ex.oldest;const chain=[q],carries=[];for(let i=0;i<ex.steps;i++){const r=image(q);carries.push(r.carry);q=r.q;chain.push(q);}check("whole surviving local example "+ex.name,chain.every(admissible)&&eq(chain.map(q=>q.slice(0,4)),ex.heads)&&eq(chain.map(q=>q.length),ex.widths));const w=chain[ex.w_index],cw=carries[ex.w_index],W=w.length;check("retained physical port pattern in local example "+ex.name,eq({a:cw[W-1],b:cw[W-2],c:cw[W-3],f:cw[W-4]},ex.bits)&&cw[W-4]===0);examples.push({name:ex.name,chain,carries,qualification:ex.qualification});}
 check("repository argument English",!(/[\u3400-\u9fff]/.test(I.argument)));
 check("no unrestricted exclusion claimed",I.argument.includes("No total51514")&&I.argument.includes("six bit profiles"));
 check("zero native/object/replay",I.native_actions===0&&I.accepted_proof_replays===0&&I.object_acquisitions===0&&I.restoration_actions===0);
 const failures=checks.filter(x=>!x.ok);
 return{schema:"p196-51514-back-bit-author-checks-v1",status:failures.length?"AUTHOR_STATIC_CHECK_FAILURE":"AUTHOR_STATIC_CHECKS_PASS_NATIVE_PENDING",counts:{checks:checks.length,passed:checks.length-failures.length,failed:failures.length},checks,failures,scalar_profiles:modes,carry_step:step,bit_profiles:{original,selected,low,back},local_examples:examples,limitations:["Author checks only; no independent review or Lean compilation.","No native, accepted proof replay, binary acquisition or restoration.","The bounded arithmetic and admissible examples do not establish actual orbit occurrence."]};
}
