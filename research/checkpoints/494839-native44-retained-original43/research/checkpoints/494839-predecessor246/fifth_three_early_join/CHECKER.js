function checkLateThreeEarly(input,H){
 const records=[];const check=(id,ok)=>records.push({id,pass:!!ok});
 const A=input.api,W=new Map(A.whole_sources.map(s=>[s.path,s]));
 for(const s of A.whole_sources){const p=H.pin(s.source_text);
  check(s.path+":git",p.git_blob===s.pin.git_blob);check(s.path+":bytes",p.bytes===s.pin.bytes);check(s.path+":sha",p.sha256===s.pin.sha256);
  check(s.path+":physical",s.path.endsWith(s.module.replaceAll(".","/")+".lean.txt"));}
 for(const [group,rs] of [["own",A.own],["called",A.called]])for(const r of rs){
  const id=group+":"+r.module+":"+r.qualified_name,s=W.get(r.source_file);
  check(id+":source",!!s&&s.pin.git_blob===r.source.git_blob);check(id+":parts",r.type+r.separator+r.body===r.full);
  for(const part of ["full","type","body"]){const p=H.pin(r[part]),e=r[part+"_pin"];check(id+":"+part,p.git_blob===e.git_blob&&p.bytes===e.bytes&&p.sha256===e.sha256);}
  const b=r.span,bs=b.byte_start??b.start_byte,be=b.byte_end??b.end_byte;
  check(id+":span",!!s&&s.source_text.slice(b.char_start,b.char_end)===r.full);
  check(id+":byteStart",!!s&&H.utf8(s.source_text.slice(0,b.char_start)).length===bs);
  check(id+":byteEnd",!!s&&H.utf8(s.source_text.slice(0,b.char_end)).length===be);
 }
 for(const s of input.source_index.sources){const w=W.get(s.path);
  check(s.module+":index",!!w&&w.pin.git_blob===s.pin.git_blob);
  check(s.module+":imports",JSON.stringify(Array.from(w.source_text.matchAll(/^import (.+)$/gm)).map(m=>m[1]))===JSON.stringify(s.imports));
  check(s.module+":clean",!/\bsorry\b|\badmit\b|^axiom\s|native_decide|\bby_contra\b|\brwa\b/m.test(w.source_text));
  for(const p of s.prints)check("print:"+p,w.source_text.includes("#print axioms "+p.split(".").at(-1)+"\n"));
 }
 const split=input.split;let f=split.old_full_source,r=split.current_full_source;
 for(const op of split.operations.slice().reverse()){check("split:old:"+op.old_start,f.slice(op.old_start,op.old_end)===op.old);f=f.slice(0,op.old_start)+op.current+f.slice(op.old_end);}
 for(const op of split.operations.slice().reverse()){check("split:current:"+op.current_start,r.slice(op.current_start,op.current_end)===op.current);r=r.slice(0,op.current_start)+op.old+r.slice(op.current_end);}
 check("split:forward",f===split.current_full_source);check("split:reverse",r===split.old_full_source);
 check("split:oldPin",H.pin(split.old_full_source).git_blob===split.old.git_blob);check("split:currentPin",H.pin(split.current_full_source).git_blob===split.current.git_blob);
 for(const old of input.old_own.filter(d=>d.visibility==="public")){const cur=A.own.find(d=>d.qualified_name===old.qualified_name);check("publicType:"+old.name,!!cur&&cur.type+cur.separator===old.type+old.separator);}
 const no8=W.get("source/P196/W20ScalarT240/Terminal76FifthThreeNoEight.lean.txt").source_text;
 check("no8:withoutEarly",!no8.includes("Terminal0SixTenFifth"));
 check("no8:actualLate",no8.includes("caps_phase76_12043_seventh_profile"));
 const actual=W.get("source/P196/W20ScalarT240/Terminal76FifthThreeEarlyJoinActual.lean.txt").source_text;
 for(const t of ["(hw : 7≤width)","take 7=[1,2,0,4,3,w,z]","((base+80)%240)","nextBase_allowed base hb","d=highCarryAt (rows.getD (nextBase base) [])","h=highCarryAt (rows.getD (nextBase base+1) [])","j=(rows.getD (nextBase base+1) []).getD 4 0","j=y%10+x+(y+d)/10","caps_next_base_173610_low_fifth_profile","earlyCut.symm.trans h4","z=4 ∨ z=5 ∨ z=8 ∨ z=9 ∨ z=13 ∨ z=14 ∨ z=17 ∨ z=18"])check("actual:"+t,actual.includes(t));
 check("count:own",A.own.length===16);check("count:called",A.called.length===76);check("count:whole",A.whole_sources.length===25);check("count:prints",A.prints.length===13);
 check("scope:noInvocation",input.native.scope.compiler_invocations===0&&input.native.scope.physical_or_query_invocations===0&&input.native.scope.accepted_recompiles===0);
 return {schema:"P196_LATE_THREE_EARLY_STATIC_COMPARISON_V1",status:records.every(r=>r.pass)?"PASS":"FAIL",checks:records.length,passed:records.filter(r=>r.pass).length,failed:records.filter(r=>!r.pass).length,records,qualification:"Static source/API/identity checks, not a native or numerical validation."};
}
