function independentReview(I,pin) {
 const checks=[];
 const check=(name,pass,detail={})=>checks.push({name,pass:!!pass,detail});
 const equal=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const compact=s=>s.replace(/\s+/g,"");
 const normalizePin=p=>({bytes:p.bytes,sha256:p.sha256,blob:p.git_blob??p.blob});
 const samePin=(body,p)=>equal(pin(body),normalizePin(p));
 const source=I.source,audit=I.audit,P=JSON.parse(I.plan.body),T=P.target;
 const namespace="Direct196Overflow.BSevenFifteenTwelveZeroRefinement";
 const module="P196."+namespace;
 const theorem="actual_seven_fifteen_twelve_zero_history",predicate="SevenFifteenTwelveZeroEarlierAt";
 const imports=s=>[...s.matchAll(/^import ([A-Za-z0-9_.]+)\s*$/gm)].map(x=>x[1]);
 const header=(body,name)=>{const m=body.match(new RegExp("^theorem "+name+"([\\s\\S]*?)\\s*:= by","m"));return m?m[1].trim():null;};
 const definition=(body,name)=>{const at=body.indexOf("def "+name),to=body.indexOf("\ntheorem ",at),raw=body.slice(at,to).trim();return {raw,body:raw.slice(raw.indexOf(":=")+2).trim()};};
 check("exact selected source",pin(source).blob==="df75bb12664e683da14e8dbff6c9188dcdea7060"&&samePin(source,T.source));
 check("exact selected audit",pin(audit).blob==="603e658bb5297154ec75bf4cecf9fc303403d72c"&&samePin(audit,T.audit));
 check("exact selected plan",pin(I.plan.body).blob==="b672bfb0916aee323470bf237c4b0ed60540ac3d"&&I.plan.sha===pin(I.plan.body).blob);
 check("target pending, object absent",T.module===module&&T.status==="SOURCE_ONLY_UNCOMPILED"&&T.object===null);
 const expectedImports=["P196.Direct196Overflow.BSevenFifteenTwelveGrowing","P196.Direct196Overflow.BSixteenEightThirteenFourthBound","P196.Direct196Overflow.BSixteenSeventeenThirteenFourthBound"];
 check("exact three project imports",equal(imports(source),expectedImports)&&equal(T.imports,expectedImports));
 check("audit imports candidate only",equal(imports(audit),[module]));
 check("absolute sibling namespaces",expectedImports.every(n=>source.includes("open _root_."+n.slice(5)+"\n")));
 check("absolute CP153 predicate namespace",source.includes("open _root_.Actual196TwoFourteenPZeroAOne (SixteenAOneNextPorts)")&&audit.includes("open _root_.Actual196TwoFourteenPZeroAOne (SixteenAOneNextPorts)"));
 check("one definition and one theorem",equal([...source.matchAll(/^def (\w+)/gm)].map(x=>x[1]),[predicate])&&equal([...source.matchAll(/^theorem (\w+)/gm)].map(x=>x[1]),[theorem]));
 check("namespace and end match",equal([...source.matchAll(/^namespace (.+)$/gm)].map(x=>x[1]),[namespace])&&equal([...source.matchAll(/^end (.+)$/gm)].map(x=>x[1]),[namespace]));
 const expectedType="(t n : Nat) (d : Nat → Nat) (can : Canonical (orbit 196 t) d n) (head : wordPrefix (columnSum d n) 4=[7,15,12,4]) : SevenFifteenTwelveZeroEarlierAt t n d";
 check("complete public entrance has only canonical and head hypotheses",compact(header(source,theorem))===compact(expectedType));
 check("audit checks whole public type and application",compact(audit).includes(compact("example "+expectedType+" := "+theorem+" t n d can head")));
 check("audit checks exact predicate signature",compact(audit).includes(compact("#check ("+predicate+" : Nat → Nat → (Nat → Nat) → Prop)")));
 const D=definition(source,predicate);
 const eqMarker=predicate+" t n d = (",eqAt=audit.indexOf(eqMarker),eqEnd=audit.indexOf(") := rfl",eqAt);
 check("complete expanded predicate equality is literal modulo whitespace",eqAt>=0&&eqEnd>eqAt&&compact(audit.slice(eqAt+eqMarker.length,eqEnd))===compact(D.body));
 check("complete audit has two examples and one signature check",(audit.match(/^example\b/gm)||[]).length===2&&(audit.match(/^#check\b/gm)||[]).length===1);
 const endpoints=[namespace+"."+theorem,namespace+"."+predicate];
 for(const [label,b]of [["source",source],["audit",audit]]){
  const eps=[...b.matchAll(/^#print axioms ([\w.]+)$/gm)].map(x=>x[1].includes(".")?x[1]:namespace+"."+x[1]);
  check(label+" exact theorem and predicate axiom endpoints",equal(eps,endpoints));
 }
 check("plan full1 predicate1 endpoints",T.full_theorem_assertions===1&&T.predicate_definitions===1&&T.predicate_body_assertions===1&&equal(T.axiom_endpoints,endpoints));
 const clean=source.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
 check("no holes/custom axiom/native decision/unsafe implementation",!/\b(?:sorry|admit|axiom|native_decide|implemented_by|unsafe)\b/.test(clean));
 check("expected elaborator options",source.includes("set_option autoImplicit false")&&source.includes("set_option Elab.async false")&&source.includes("set_option maxHeartbeats 1000000"));
 check("one parent witness selection",(source.match(/have earlier := actual_seven_fifteen_twelve_growing_history/g)||[]).length===1);
 check("no existential re-selection",!/\b(?:Classical\.choose|Exists\.choose|choose|some)\b/.test(clean));
 check("parent called at original time with fixed b0",compact(source).includes(compact("actual_seven_fifteen_twelve_growing_history t n 0 d (by decide) can (by simpa using head)")));
 check("both bit bounds are called on SAME r/R at t-1",compact(source).includes(compact("(t-1) R a l 0 m r abit lbit (by decide) mbit canR source"))&&compact(source).includes(compact("(t-1) R (9*m) r canR chosen")));
 const G="P196.Direct196Overflow.BSevenFifteenTwelveGrowing";
 const A="P196.Direct196Overflow.BSixteenEightThirteenFourthBound";
 const B="P196.Direct196Overflow.BSixteenSeventeenThirteenFourthBound";
 const parent=I.pendingSources[G],parentD=definition(parent,"SevenFifteenTwelveGrowingHistory");
 const parentType="(t n b : Nat) (d : Nat → Nat) (bbit : b<2) (can : Canonical (orbit 196 t) d n) (head : wordPrefix (columnSum d n) 4=[7,15,12,4+5*b]) : SevenFifteenTwelveGrowingHistory t n b d";
 check("parent full public type supplies the selected branch",compact(header(parent,"actual_seven_fifteen_twelve_growing_history"))===compact(parentType));
 const aType="(t n a l b m : Nat) (d : Nat → Nat) (abit : a<2) (lbit : l<2) (bbit : b<2) (mbit : m<2) (can : Canonical (orbit 196 t) d n) (head : wordPrefix (columnSum d n) 4=[16,8+9*a,4+9*l,5*b+9*m]) : l≤a";
 const bType="(t n v : Nat) (d : Nat → Nat) (can : Canonical (orbit 196 t) d n) (head : wordPrefix (columnSum d n) 4=[16,17,13,v]) : 5≤v";
 check("16813 bound API has no extra entrance guard",compact(header(I.pendingSources[A],"actual_sixteen_eight_four_family_bit_order"))===compact(aType));
 check("161713 lower bound API has no extra entrance guard",compact(header(I.pendingSources[B],"actual_sixteen_seventeen_thirteen_fourth_ge_five"))===compact(bType));
 const cp=I.cp153.body,cpStart=cp.indexOf("def SixteenAOneNextPorts"),cpEnd=cp.indexOf("\ntheorem ",cpStart),cpDecl=cp.slice(cpStart,cpEnd);
 check("exact CP153 provider identity",I.cp153.sha==="be7ba9ae966bc6b3965fca6a2fe1e2b576902564"&&pin(cp).blob===I.cp153.sha&&samePin(cp,P.providers["P196.Actual196TwoFourteenPZeroAOneNext"].source));
 check("first four ports fields justify four bit projections",compact(cpDecl).includes(compact("a < 2 ∧ l < 2 ∧ m < 2 ∧ n < 2 ∧ w < 19")));
 check("whole CP153 ports retained by name and exact substituted arguments",compact(D.body).includes(compact("SixteenAOneNextPorts (columnSum r R) R 1 1 1 0 a a a z 4 (9*a)")));
 check("ports low fourth remains distinct until ma",source.includes("have exactLow4 : carry (columnSum r R) 4=a := low4.trans ma"));
 const sharedFields=[
 "Canonical (orbit 196 t) d n","8≤n","4≤t",
 "Canonical (orbit 196 (t-1)) r R","Admissible R (columnSum r R)",
 "R+1=n","7≤R","3≤t-1","nextWidth (columnSum r R) R=n",
 "(∀ i,i<n → nextColumns (columnSum r R) R i=columnSum d n i)",
 "actualState R (columnSum r R) 1=⟨1,1,a,Int.ofNat (6+a),true⟩"];
 for(const field of sharedFields)check("same original history field: "+field,compact(D.body).includes(compact(field))&&compact(parentD.body).includes(compact(field)));
 const newCuts=[
 "actualState R (columnSum r R) 2=⟨1,a,a,Int.ofNat ((8+9*a+a)%10),true⟩",
 "actualState R (columnSum r R) 3=⟨1,a,a,Int.ofNat ((4+9*a+a)%10),true⟩",
 "actualState R (columnSum r R) 4=⟨1,a,z,Int.ofNat ((9*a+z)%10),true⟩"];
 for(const cut of newCuts)check("complete substituted physical cut: "+cut,compact(D.body).includes(compact(cut)));
 check("exact R7 and R8 implications retained",compact(D.body).includes(compact("(R=7 → a=0 ∧ z=0) ∧ (R=8 → z=a)")));
 check("R7 uses old corner, not a fresh predecessor",source.includes("have corner := corner7 hR"));
 check("R8 exact equality transports m=a",source.includes("exact (corner8 hR).trans ma"));
 check("all witnesses fed to final constructor",compact(source).includes(compact("exact ⟨can,head,wide,clock,r,R,a,z,canR,ad,width,wideR,clockR,next,maps, exactPorts,exactHead,exactLow4,abit,zbit,az,alternatives, exactCorner7,exactCorner8,cut1,exactCut2,exactCut3,exactCut4⟩")));
 check("a=l obtained by antisymmetry on same values",source.includes("Nat.le_antisymm originalOrders.1 reverseOrder"));
 check("m=a split keeps both a bits",source.includes("rcases (show a=0 ∨ a=1 by omega) with aZero | aOne"));
 const survivors=[];
 for(let a=0;a<2;a++)for(let l=0;l<2;l++)for(let m=0;m<2;m++)for(let z=0;z<2;z++){
  if(a<=l&&m<=l&&m<=z&&l<=a&&(!(a===1&&l===1)||5<=9*m))survivors.push({a,l,m,z,head:[16,8+9*a,4+9*l,9*m]});
 }
 check("all sixteen bit assignments examined; exactly three survivors",equal(survivors.map(x=>[x.a,x.l,x.m,x.z]),[[0,0,0,0],[0,0,0,1],[1,1,1,1]]),{survivors});
 for(const v of survivors){
  check("same bit equalities "+JSON.stringify(v),v.a===v.l&&v.l===v.m&&v.a<=v.z);
  check("complete physical cuts invariant under substitution "+JSON.stringify(v),
   equal([1,v.a,v.l,(8+9*v.a+v.l)%10],[1,v.a,v.a,(8+9*v.a+v.a)%10])&&
   equal([1,v.l,v.m,(4+9*v.l+v.m)%10],[1,v.a,v.a,(4+9*v.a+v.a)%10])&&
   equal([1,v.m,v.z,(9*v.m+v.z)%10],[1,v.a,v.z,(9*v.a+v.z)%10]));
  check("old b0 selection inequalities recoverable "+JSON.stringify(v),v.a<=v.l&&v.m<=v.l&&v.m<=v.z);
  check("old R7 corner equivalent "+JSON.stringify(v),(v.m===0&&v.z===v.l)===(v.a===0&&v.z===0));
  check("old R8 corner equivalent "+JSON.stringify(v),(v.z===v.m)===(v.z===v.a));
 }
 check("low head keeps both z alternatives",survivors.filter(v=>v.a===0).length===2);
 check("high head implies z1",survivors.filter(v=>v.a===1).every(v=>v.z===1));
 const originals={};
 for(const entry of I.originalPlans){
  check("exact original plan "+entry.sha,pin(entry.body).blob===entry.sha);
  originals[entry.sha]=JSON.parse(entry.body);
 }
 const union={};
 for(const [sha,original]of Object.entries(originals))for(const [name,row]of Object.entries(original.providers)){
  if(union[name])check("shared complete inherited row "+name+" in "+sha,equal(union[name],row));
  else union[name]=row;
 }
 check("153 exact accepted records, no invented provider",Object.keys(union).length===153&&equal(Object.keys(P.providers).sort(),Object.keys(union).sort()));
 for(const [name,row]of Object.entries(P.providers)){
  check("entire accepted record literal "+name,equal(row,union[name]));
  const actualOrigins=Object.entries(originals).filter(([s,p])=>p.providers[name]).map(([s])=>s);
  check("complete origin declaration "+name,equal(P.provider_origin_plans[name],actualOrigins));
  check("accepted tuple retains source/object identities "+name,!!row.source&&!!row.object&&typeof (row.object.git_blob??row.object.blob)==="string");
 }
 check("three exact pending suppliers",equal(Object.keys(P.pending_providers),expectedImports));
 for(const [name,row]of Object.entries(P.pending_providers)){
  const original=originals[row.source_plan.blob];
  check("pending source pin "+name,samePin(I.pendingSources[name],row.source));
  check("whole frozen target row preserved "+name,equal(row.original_target_record,original.target)&&equal(row.source,original.target.source)&&equal(row.audit,original.target.audit));
  check("no pending acceptance invented "+name,row.status==="SOURCE_ONLY_UNCOMPILED"&&row.object===null);
  check("actual pending source import list "+name,equal(imports(I.pendingSources[name]),row.imports));
 }
 const all={...P.providers,...P.pending_providers,[module]:T},keys=Object.keys(all);
 check("all graph keys exactly 157",keys.length===157&&equal(Object.keys(P.graph).sort(),keys.sort()));
 const order=P.topological_order,pos=Object.fromEntries(order.map((x,i)=>[x,i]));
 check("topological list has every node once",order.length===157&&new Set(order).size===157&&equal([...order].sort(),Object.keys(all).sort()));
 let edges=0;const roots=new Set();
 for(const [name,row]of Object.entries(all)){
  check("complete graph import row "+name,equal(P.graph[name],row.imports));
  for(const d of row.imports){
   if(d.startsWith("P196.")){edges++;check("topological project edge "+d+" -> "+name,!!all[d]&&pos[d]<pos[name]);}
   else roots.add(d);
  }
 }
 check("245 project edges and Lean/Std runtime roots",edges===245&&P.project_import_edges===245&&equal([...roots].sort(),["Lean","Std"])&&equal([...P.standard_runtime_roots].sort(),["Lean","Std"]));
 const reached=new Set();function visit(n){if(reached.has(n))return;reached.add(n);for(const d of P.graph[n])if(d.startsWith("P196."))visit(d);}visit(module);
 check("minimal complete reachable graph",reached.size===157);
 check("frozen provider and node counts",P.accepted_provider_count===153&&P.pending_provider_count===3&&P.node_count===157);
 check("no proof or object actions in source plan",P.native_actions===0&&P.accepted_provider_rebuilds===0&&P.accepted_provider_replays===0&&P.object_acquisitions===0);
 return {schema:"p196.b71512zero.independent-static-review.v1",status:checks.every(x=>x.pass)?"PASS_SOURCE_API_NATIVE_PENDING":"CONCRETE_FINDINGS",checks,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass),survivors,subject:{module,source:pin(source),audit:pin(audit),plan:pin(I.plan.body)},scope:{native_actions:0,accepted_provider_replays:0,independent_review_of_own_16813_component:false,component_use:"16813 full public type and exact pin bound only; Root distinct component peer reused."}};
}