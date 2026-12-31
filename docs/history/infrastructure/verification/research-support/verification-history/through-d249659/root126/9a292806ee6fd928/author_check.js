"use strict";
function runAuthor(I,pin){
 const checks=[],need=(pass,id,detail={})=>checks.push({id,pass:!!pass,...detail}),J=k=>JSON.parse(I[k]),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const tuple=p=>p&&({bytes:p.bytes,sha256:p.sha256,blob:p.blob||p.git_blob}),ws=s=>s.replace(/\s+/g,""),imports=s=>[...s.matchAll(/^import\s+([A-Za-z0-9_.]+)/gm)].map(x=>x[1]);
 const S=I.source,A=I.audit,P=J("plan"),B=J("old124"),T=J("reviewed71512"),C=J("cp162_config"),O=J("cp162_plan"),X=J("accepted_index");
 need(pin(S).blob==="33ed4b4bbaebb76eece2bc7cead32eafe57cd57f","whole-source");
 need(pin(A).blob==="95eccb254e83f15a9876bfd5bb1647581690acd3","whole-audit");
 need(eq(pin(S),tuple(P.target.source))&&eq(pin(A),tuple(P.target.audit)),"plan-selected-pins");
 need(eq(imports(S),P.target.imports),"direct-imports");
 const clean=S.replace(/\/\*[\s\S]*?\*\//g,"").replace(/--[^\n]*/g,"");
 need(!/\b(sorry|admit|native_decide|unsafe|by_contra)\b/.test(clean),"no-holes-or-unavailable-tactic");
 need(!/^\s*(axiom|constant)\s/m.test(clean),"no-custom-axioms");
 const names=["actual_sixteen_eight_thirteen_fourth_ge_sixteen","actual_sixteen_eight_four_family_bit_order"];
 const headers=[
 "theorem actual_sixteen_eight_thirteen_fourth_ge_sixteen (t n v : Nat) (d : Nat → Nat) (can : Canonical (orbit 196 t) d n) (head : wordPrefix (columnSum d n) 4=[16,8,13,v]) : 16≤v := by",
 "theorem actual_sixteen_eight_four_family_bit_order (t n a l b m : Nat) (d : Nat → Nat) (abit : a<2) (lbit : l<2) (bbit : b<2) (mbit : m<2) (can : Canonical (orbit 196 t) d n) (head : wordPrefix (columnSum d n) 4=[16,8+9*a,4+9*l,5*b+9*m]) : l≤a := by"];
 const types=[
 "∀ (t n v : Nat) (d : Nat → Nat), Canonical (orbit 196 t) d n → wordPrefix (columnSum d n) 4=[16,8,13,v] → 16≤v",
 "∀ (t n a l b m : Nat) (d : Nat → Nat), a<2 → l<2 → b<2 → m<2 → Canonical (orbit 196 t) d n → wordPrefix (columnSum d n) 4=[16,8+9*a,4+9*l,5*b+9*m] → l≤a"];
 need(eq([...S.matchAll(/^theorem\s+(\w+)/gm)].map(x=>x[1]),names),"complete-public-list");
 names.forEach((n,i)=>{
  const k=S.indexOf("theorem "+n),h=S.slice(k,S.indexOf(":= by",k)+5);
  need(ws(h)===ws(headers[i]),"complete-header:"+n);
  need(ws(A).includes(ws("#check (@Direct196Overflow.BSixteenEightThirteenFourthBound."+n+" : "+types[i]+")")),"complete-type-audit:"+n);
  need(A.includes("#print axioms Direct196Overflow.BSixteenEightThirteenFourthBound."+n),"audit-endpoint:"+n);
 });
 need((S.match(/^#print axioms /gm)||[]).length===2&&(A.match(/^#print axioms /gm)||[]).length===2,"exact-two-print-endpoints");
 need((A.match(/^#check /gm)||[]).length===2&&!/^def\s/m.test(S),"full2-zero-predicates");
 need((S.match(/nongrowing_inverse_unique \d/g)||[]).length===12,"twelve-reused-inverse-calls");
 need((S.match(/actual_nongrowing_four_relation t n/g)||[]).length===4,"four-same-actual-predecessors");
 need((S.match(/\(t-1\) R /g)||[]).length===4,"same-clock-four-times");
 need((S.match(/by cases tail3; rfl/g)||[]).length===4,"four-complete-source-lists");
 need(S.includes("t n 16 8 13 d can head3 (by decide) (by decide)"),"width-derived-from-same-row");
 const ng=(y,x,lo,hi,z)=>Math.floor((x+z)/10)===hi&&y===(x+lo)%10+(x+z)%10;
 const triples=[
 {o:[16,8,13],p:[8,4,6],lo:[0,0,0],hi:[0,0,0],z:[0,0,1]},
 {o:[8,4,6],p:[4,2,3],lo:[0,0,0],hi:[0,0,0],z:[0,0,0]},
 {o:[4,2,3],p:[2,1,1],lo:[0,0,0],hi:[0,0,0],z:[0,0,1]},
 {o:[2,1,1],p:[1,0,10],lo:[0,0,0],hi:[0,0,1],z:[0,1,1]}];
 for(const [j,q]of triples.entries())for(let i=0;i<3;i++){
  const rows=[];for(let x=0;x<19;x++)for(let z=0;z<2;z++)if(ng(q.o[i],x,q.lo[i],q.hi[i],z))rows.push({x,z,lo:Math.floor((x+q.lo[i])/10)});
  need(eq(rows,[{x:q.p[i],z:q.z[i],lo:q.hi[i]}]),"prefix-cell:"+j+":"+i,{rows});
 }
 const ranges=[
 {name:"v-le15",a:0,b:15,lo:0,hi:1,min:9,max:17},
 {name:"D-nine-seventeen",a:9,b:17,lo:0,hi:0,min:4,max:8},
 {name:"E-four-eight",a:4,b:8,lo:0,hi:1,min:12,max:14},
 {name:"F-at-least-twelve",a:12,b:18,lo:1,hi:1,min:15,max:18}],scalar_tables={};
 for(const q of ranges){const rows=[];
  for(let y=q.a;y<=q.b;y++)for(let x=0;x<19;x++)for(let z=0;z<2;z++)if(ng(y,x,q.lo,q.hi,z)){
   rows.push({output:y,source:x,far:z,low:Math.floor((x+q.lo)/10)});
   need(q.min<=x&&x<=q.max,"last-bound:"+q.name+":"+y+":"+x+":"+z);
  }
  need(rows.length>0,"nonempty-range:"+q.name);scalar_tables[q.name]=rows;
 }
 need(eq(scalar_tables["v-le15"].filter(r=>r.output===9).map(r=>r.source),[9,14]),"both-neutral-nine-predecessors-retained");
 for(const v of [16,17])need(ng(v,18,0,1,v%2)&&ng(18,9,0,0,0)&&ng(9,9,0,1,1),"outside-bound-local-neutral-arm:"+v,{qualification:"Local scalar sequence only; no actual occurrence or global survival asserted."});
 for(let a=0;a<2;a++)for(let l=0;l<2;l++)for(let b=0;b<2;b++)for(let m=0;m<2;m++){
  need(5*b+9*m<=14,"family-fourth:"+a+l+b+m);
  need(l<=a||(a===0&&l===1&&5*b+9*m<16),"family-bit-order-complement:"+a+l+b+m);
 }
 need(P.provider_count===151&&P.p196_graph_nodes===152&&P.pending_provider_count===0,"minimal151-152-count");
 need(P.target.object===null&&P.target.status==="SOURCE_ONLY_UNCOMPILED","uncompiled-target");
 const seen=new Set(),active=new Set(),topo=[],edges=[];
 function visit(m){
  if(["Lean","Std"].includes(m))return;
  need(!!P.providers[m]||m===P.target.module,"node-exists:"+m);
  if(seen.has(m))return;if(active.has(m))throw Error("cycle "+m);active.add(m);
  const ds=m===P.target.module?P.target.imports:P.providers[m].imports;
  for(const d of ds){if(!["Lean","Std"].includes(d))edges.push([m,d]);visit(d);}
  active.delete(m);seen.add(m);topo.push(m);
 }
 visit(P.target.module);
 need(seen.size===152&&eq(topo,P.topological_order),"whole-topological-order");
 need(edges.length===235&&P.project_import_edges===235,"235-project-edges");
 need(Object.keys(P.providers).every(m=>seen.has(m)),"no-unreachable-padding");
 for(const[m,r]of Object.entries(P.providers)){
  for(const kind of ["source","object"]){const p=tuple(r[kind]);need(p?.bytes>0&&/^[0-9a-f]{40}$/.test(p.blob)&&/^[0-9a-f]{64}$/.test(p.sha256),"raw-pin:"+m+":"+kind);}
  if(B.providers[m])need(eq(r,B.providers[m]),"literal-old124:"+m);
  else if(T.providers[m])need(eq(r,T.providers[m]),"literal71512:"+m);
  else{
   const orig=C.parents.find(x=>x.module===m)||X.find(x=>x.module===m);
   need(eq(r,orig),"literalCP162:"+m);
   const s=I["provider:"+m];need(typeof s==="string","whole-added-source:"+m);
   if(typeof s==="string"){need(eq(pin(s),tuple(r.source)),"added-source-pin:"+m);need(eq(imports(s),r.imports),"added-direct-imports:"+m);}
   need(!!(r.locators?.object||r.opaque),"physical-locator-recorded:"+m);
  }
  for(const ext of ["lean","olean"]){
   const cp=Object.entries(O.input_files).find(([p])=>p.endsWith("/"+m.replaceAll(".","/")+"."+ext))?.[1];
   if(cp)need(eq(tuple(cp),tuple(ext==="lean"?r.source:r.object)),"original-tuple-join:"+m+":"+ext);
  }
 }
 const keys=Object.keys(I).filter(k=>k.startsWith("outcome:"));need(keys.length===8,"eight-original-outcomes");
 for(const k of keys){
  const r=JSON.parse(I[k]),m=r.target.module,p=P.providers[m];
  need(r.status==="PASSED"&&r.same_object_unchanged===true&&r.input_files_unchanged===true,"original-passed-same-object:"+m);
  need(eq(tuple(r.target.source),tuple(p.source))&&eq(tuple(r.object),tuple(p.object)),"outcome-tuples:"+m);
  need(eq(r.stages.map(x=>x.name),["strict-build","official-replay","imported-audit"]),"original-three-gates:"+m);
  for(const x of r.stages){
   need(x.status==="passed"&&x.exit_code===0&&!x.wall_timeout,"stage-passed:"+m+":"+x.name);
   need(x.limits.cpu_seconds===1200&&x.limits.wall_seconds===1210&&x.limits.address_space_bytes===8589934592&&x.limits.threads===1,"old-limits:"+m+":"+x.name);
  }
 }
 const H=I.high_obstruction,HB=I.high_balances;
 for(const[name,body]of [["five_family_low_second_growing_impossible",H],["five_family_head_sixteen_mode",H],["actual_room_five_of_three",I.ten]])
  need(body.includes("private theorem "+name),"private-alias-exact:"+name);
 need(H.includes("theorem actual_five_family_one_zero_ten_high_impossible")&&H.includes("(hL : 5 ≤ L) (hv : 11 ≤ v)"),"terminal-full-width-and-fourth-guards");
 need(HB.includes("theorem five_family_two_one_small_growing_impossible")&&HB.includes("(h : OverflowTail [1,v,w] s 11 1 1)"),"two-one-small-growing-reuse");
 need(I.inverse.includes("theorem nongrowing_inverse_unique")&&I.inverse.includes("(hne : v ≠ 9)"),"inverse-excludes-nine-only-at-specified-cells");
 need(I.structure.includes("theorem actual_nongrowing_four_relation"),"same-actual-adapter");
 need(I.slice01.includes("NoOverflow p r (SevenColumn.carry a x) z"),"correct-forward-reverse-port-order");
 need(Object.values(P.provider_bindings).filter(r=>r.current_receipt_scope?.startsWith("Accepted parent reuse")).length===13,"13-inherited-receipts-not-freshly-imputed");
 need(P.native_actions===0&&P.accepted_provider_rebuilds===0&&P.accepted_provider_replays===0&&P.object_acquisitions===0,"zero-native-proof-replay-or-object-acquisition");
 const failures=checks.filter(x=>!x.pass);
 return{schema:"p196.root125.16813.author-check-result.v1",status:failures.length?"FAILED":"AUTHOR_STATIC_AND_FINITE_SCALAR_PASS_NATIVE_NOT_RUN",checks_passed:checks.length-failures.length,failures_count:failures.length,checks,failures,scalar_tables,native_actions:0,accepted_proof_replays:0,qualifications:["Author checks, not an independent peer or Lean acceptance.","Original three-gate outcomes are read and never re-executed.","Outside-bound local scalar arms do not assert actual orbit occurrence."]};
}
