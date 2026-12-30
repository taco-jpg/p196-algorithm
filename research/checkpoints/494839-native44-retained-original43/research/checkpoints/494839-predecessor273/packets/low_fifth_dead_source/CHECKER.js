function checkLow15Dead(I,H){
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
 for(const kind of ["own","called"])for(const r of I.api[kind]){
  const t=texts[r.source_file];
  test(kind+" source exists "+r.name,typeof t==="string");
  test(kind+" source identity "+r.name,same(H.pin(t),r.source));
  test(kind+" complete span "+r.name,same(H.utf8(t).slice(r.span.byte_start,r.span.byte_end),H.utf8(r.full)));
  for(const f of ["full","type","body"])test(kind+" "+f+" identity "+r.name,same(H.pin(r[f]),r[f+"_pin"]));
  test(kind+" assembly "+r.name,r.type+r.separator+r.body===r.full);
 }
 const src=I.api.whole_sources.at(-1),pub=I.api.own.filter(r=>r.visibility==="public"),endpoint=pub[1],core=pub[0];
 test("four own declarations",I.api.own.length===4);
 test("two public endpoints",pub.length===2);
 test("one accepted import",src.source_text.match(/^import .+$/gm).join("\n")==="import P196.W20ScalarT240.MovingColumnDeadEnds");
 test("original caps and allowed bases",pub.every(r=>r.type.includes("(hc : capsB width rows=true)")&&r.type.includes("(hb : base=0 ∨ base=80 ∨ base=160)")));
 test("width five explicit",pub.every(r=>r.type.includes("(hw : 5≤width)")));
 test("exact row15",endpoint.type.includes("take 5=[8,11,6,11,14]"));
 test("exact row16",endpoint.type.includes("take 5=[17,2,14,3,9]"));
 test("exact actual A cut",pub.every(r=>r.type.includes("highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 5=0")));
 test("exact actual B cut",pub.every(r=>r.type.includes("highCarryAt (rows.getD (base+16) []) (scalarCarry (base+16)) 5=0")));
 test("exact actual C cut",pub.every(r=>r.type.includes("highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 4=0")));
 test("A low bound projection field4",core.body.includes("portsA.2.2.2.1 4"));
 test("B low bound projection field4",core.body.includes("portsB.2.2.2.1 3"));
 test("A fifth14 reset",core.body.includes("_ 4 ai4")&&core.body.includes("5=1 := by omega"));
 test("B fourth3 reset",core.body.includes("_ 3 bi3")&&core.body.includes("4=0 := by omega"));
 test("B fifth9 low carry",core.body.includes("rw [hBfifth,lowB4] at h"));
 test("same prior reverse digit4",core.body.includes("(scalarCarry (base+16)) 4=9"));
 test("before equation",core.body.includes("base+16-1=base+15"));
 test("actual modulo target",core.body.includes("(base+16+1)%240=base+17"));
 test("moving target cut i-1",core.body.includes("(scalarCarry ((base+16+1)%240)) (5-1)=0"));
 test("same A low carry translation",core.body.includes("(leftLow (base+16-1) (cut (base+16-1))) 5=1"));
 test("same A high carry translation",core.body.includes("(scalarCarry (base+16-1)) 5=0"));
 test("actual t and rows passed",core.body.includes("moving_no_low_dead_end width (base+16)\n    (rows.getD (base+15) []) (rows.getD (base+16) []) (rows.getD (base+17) [])"));
 test("exact actual port order",core.body.includes("5 (by decide) hw lowA highA lowB5 hB highC previous"));
 test("typed beta reduced A fifth",endpoint.body.includes("take 5).getD 4 0=14"));
 test("typed beta reduced B fourth/fifth",endpoint.body.includes("take 5).getD 3 0=3")&&endpoint.body.includes("take 5).getD 4 0=9"));
 test("exact weaker endpoint composition",endpoint.body.includes("width rows hc base hb hw afifth bfourth bfifth hA hB hC"));
 const dead=I.api.called.find(r=>r.name==="moving_no_low_dead_end");
 test("width terminal allowed by supplier",dead.type.includes("(hiw : i≤width)"));
 test("same A exit used at terminal",dead.body.includes("endA.trans exitA.symm"));
 const mods=new Set(I.scope.installed.map(r=>r.module));
 test("ten distinct accepted suppliers",mods.size===10&&I.scope.installed.length===10);
 for(const r of I.api.whole_sources)for(const m of r.source_text.matchAll(/^import (.+)$/gm))
  test("native import closure "+r.module+" "+m[1],m[1]==="Std"||mods.has(m[1]));
 test("scope1/10/11/2",same(I.scope.scope,{new:1,accepted:10,total:11,prints:2}));
 test("subject full identity",same(I.scope.subjects[0].source,src.pin));
 test("exact prints",same(I.scope.subjects[0].prints,I.api.prints.map(r=>r.selector)));
 test("source print order",same([...src.source_text.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),pub.map(r=>r.name)));
 test("no sorry/axiom/native_decide",!/^(?:axiom|opaque)\s|\b(?:sorry|admit|native_decide)\b/m.test(src.source_text));
 test("no author native/query/replay",I.scope.author_native_invocations===0&&I.scope.accepted_source_replays===0&&I.scope.original_endpoint_requests===0);
 test("exact local overlap no prior match",I.overlap.local_search.exit_code===1&&I.overlap.local_search.output==="");
 test("issue overlap no prior exact subject",I.overlap.inspection.matching_prior_subjects.length===0);
 return{schema:"phase15-low-fifth-dead-source-interface-comparison-v1",status:"PASS",pass:checks.length,fail:0,checks,qualification:"Static full source/interface verification; native outcome remains pending"};
}
