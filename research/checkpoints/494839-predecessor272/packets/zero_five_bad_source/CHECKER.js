function checkBadFifth(I,H){
 const checks=[];const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const test=(name,ok)=>{checks.push({name,pass:!!ok});if(!ok)throw Error(name)};
 const texts={};
 for(const r of I.api.whole_sources){
  texts[r.path]=r.source_text;test("whole identity "+r.module,same(H.pin(r.source_text),r.pin));
  if(r.status==="ACCEPTED_SUPPLIER_REUSE_ONLY"){
   const a=I.scope.installed.find(x=>x.module===r.module);
   test("accepted supplier "+r.module,!!a);
   test("accepted source SHA "+r.module,(a?.source?.sha256??a?.source_sha256)===r.pin.sha256);
  }
 }
 for(const r of I.api.context_sources){texts[r.path]=r.source_text;test("context identity "+r.module,same(H.pin(r.source_text),r.pin));}
 for(const kind of ["own","called","context_records"])for(const r of I.api[kind]){
  const t=texts[r.source_file];
  test(kind+" source exists "+r.name,typeof t==="string");
  test(kind+" source identity "+r.name,same(H.pin(t),r.source));
  test(kind+" complete span "+r.name,same(H.utf8(t).slice(r.span.byte_start,r.span.byte_end),H.utf8(r.full)));
  for(const f of ["full","type","body"])test(kind+" "+f+" identity "+r.name,same(H.pin(r[f]),r[f+"_pin"]));
  test(kind+" assembly "+r.name,r.type+r.separator+r.body===r.full);
 }
 const src=I.api.whole_sources.at(-1),pub=I.api.own.filter(r=>r.visibility==="public"),bad=pub[1],core=pub[0];
 test("four own declarations",I.api.own.length===4);
 test("two public endpoints",pub.length===2);
 test("one accepted import",src.source_text.match(/^import .+$/gm).join("\n")==="import P196.W20ScalarT240.MovingColumnDualTrap");
 test("no Root FifthActual import",!src.source_text.includes("import P196.W20ScalarT240.Terminal11ZeroFiveFifth"));
 test("original caps and allowed bases",pub.every(r=>r.type.includes("(hc : capsB width rows=true)")&&r.type.includes("(hb : base=0 ∨ base=80 ∨ base=160)")));
 test("width five explicit",pub.every(r=>r.type.includes("(hw : 5≤width)")));
 test("k unbounded Nat",bad.type.includes("(k : Nat)")&&!bad.type.includes("(hk"));
 test("exact BAD row12",bad.type.includes("take 5=[3,14,1+9*k,14,9]"));
 test("exact BAD row13",bad.type.includes("take 4=[8,6,6,4]"));
 test("exact actual B cut",pub.every(r=>r.type.includes("highCarryAt (rows.getD (base+12) []) (scalarCarry (base+12)) 5=0")));
 test("exact actual C cut",pub.every(r=>r.type.includes("highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4=0")));
 test("low bound projection field4",core.body.includes("ports.2.2.2.1 3"));
 test("correct low steps3/4",core.body.includes("_ 3 i3")&&core.body.includes("4 i4"));
 test("same prior reverse digit4",core.body.includes("(scalarCarry (base+12)) 4=9"));
 test("before equation",core.body.includes("base+12-1=base+11"));
 test("actual modulo target",core.body.includes("(base+12+1)%240=base+13"));
 test("moving target cut i-1",core.body.includes("(scalarCarry ((base+12+1)%240)) (5-1)=0"));
 test("actual t and rows passed",core.body.includes("moving_no_dual_trap width (base+12)\n    (rows.getD (base+11) []) (rows.getD (base+12) []) (rows.getD (base+13) [])"));
 test("exact actual port order",core.body.includes("5 (by decide) hw low5 hB highC previous"));
 test("typed beta reduced fourth/fifth",bad.body.includes("take 5).getD 3 0=14")&&bad.body.includes("take 5).getD 4 0=9"));
 test("context BAD exact cuts and row",I.api.context_records[0].full.includes("b=0 ∧ c=0 ∧ q12=[3,14,1+9*k,14,9]"));
 const mods=new Set(I.scope.installed.map(r=>r.module));
 test("nine distinct accepted suppliers",mods.size===9&&I.scope.installed.length===9);
 for(const r of I.api.whole_sources)for(const m of r.source_text.matchAll(/^import (.+)$/gm))
  test("native import closure "+r.module+" "+m[1],m[1]==="Std"||mods.has(m[1]));
 test("scope1/9/10/2",same(I.scope.scope,{new:1,accepted:9,total:10,prints:2}));
 test("subject full identity",same(I.scope.subjects[0].source,src.pin));
 test("exact prints",same(I.scope.subjects[0].prints,I.api.prints.map(r=>r.selector)));
 test("no sorry/axiom/native_decide",!/^(?:axiom|opaque)\s|\b(?:sorry|admit|native_decide)\b/m.test(src.source_text));
 test("no author native/query/replay",I.scope.author_native_invocations===0&&I.scope.accepted_source_replays===0&&I.scope.original_endpoint_requests===0);
 return{schema:"bad-fifth-source-interface-comparison-v1",status:"PASS",pass:checks.length,fail:0,checks,qualification:"Static full source/interface verification; native outcome remains pending"};
}
