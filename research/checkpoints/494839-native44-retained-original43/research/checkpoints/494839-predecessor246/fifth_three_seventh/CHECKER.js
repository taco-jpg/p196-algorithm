function checkLateThreeSeventh(input,H){
 const checks=[];const add=(id,ok,detail)=>checks.push({id,pass:!!ok,detail});
 const api=input.api,whole=new Map(api.whole_sources.map(s=>[s.path,s]));
 for(const s of api.whole_sources){
  const p=H.pin(s.source_text);
  add("source:"+s.path+":git",p.git_blob===s.pin.git_blob);
  add("source:"+s.path+":bytes",p.bytes===s.pin.bytes);
  add("source:"+s.path+":sha",p.sha256===s.pin.sha256);
  add("source:"+s.path+":module",s.path.endsWith(s.module.replaceAll(".","/")+".lean.txt"));
 }
 for(const [group,rs] of [["own",api.own],["called",api.called]]){
  for(const r of rs){
   const id=group+":"+r.module+":"+r.qualified_name,s=whole.get(r.source_file);
   add(id+":source",!!s&&s.pin.git_blob===r.source.git_blob);
   add(id+":reassembly",r.type+r.separator+r.body===r.full);
   for(const k of ["full","type","body"])add(id+":"+k,H.pin(r[k]).git_blob===r[k+"_pin"].git_blob&&H.pin(r[k]).sha256===r[k+"_pin"].sha256&&H.pin(r[k]).bytes===r[k+"_pin"].bytes);
   const span=r.span;const cs=span.char_start,ce=span.char_end;
   const bs=span.byte_start??span.start_byte,be=span.byte_end??span.end_byte;
   add(id+":chars",!!s&&s.source_text.slice(cs,ce)===r.full);
   add(id+":byteStart",!!s&&H.utf8(s.source_text.slice(0,cs)).length===bs);
   add(id+":byteEnd",!!s&&H.utf8(s.source_text.slice(0,ce)).length===be);
  }
 }
 for(const s of input.source_index.sources){
  const w=whole.get(s.path);
  add("index:"+s.module+":pin",!!w&&w.pin.git_blob===s.pin.git_blob);
  const im=Array.from(w.source_text.matchAll(/^import (.+)$/gm)).map(m=>m[1]);
  add("index:"+s.module+":imports",JSON.stringify(im)===JSON.stringify(s.imports));
  for(const p of s.prints)add("print:"+p,w.source_text.includes("#print axioms "+p.split(".").at(-1)+"\n"));
  add("clean:"+s.module,!/\bsorry\b|\badmit\b|^axiom\s|native_decide|unsafe\s/m.test(w.source_text));
 }
 const a=whole.get("source/P196/W20ScalarT240/Terminal76FifthThreeSeventhActual.lean.txt").source_text;
 const p=whole.get("source/P196/W20ScalarT240/Terminal76FifthThreeSeventhAlgebra.lean.txt").source_text;
 for(const name of ["step76_last","step77_last","step78_last","step79_last"])add("pure:"+name,p.includes("theorem "+name)&&p.includes("#print axioms "+name));
 for(const term of ["(hw : 7≤width)","take 7=[1,2,0,4,3,w,z]","(scalarCarry (base+76)) 7","(scalarCarry (base+77)) 6","(scalarCarry (base+78)) 6","(scalarCarry (base+79)) 6","take 6=[3,2,4,7,t,r]","take 6=[7,4,8,15,u,s]","take 6=[8,11,12,14,v,k]","take 6=[17,3,6,10,x,y]","((base+80)%240)","caps_phase76_12043_return_profile","caps_phase76_12043_late_profile","ca : a0=(z+a)/10","cb : b0=(r+b)/10","cc : c0=(s+c)/10","ce : e0=(k+e)/10"])add("actual:"+term,a.includes(term));
 add("actual:noHeld",!a.includes("LowFourthProfile")&&!a.includes("WholeSuffix")&&!a.includes("WholeIncoming"));
 add("native:two",input.native_scope.scope.new_subjects===2);
 add("native:five",input.native_scope.scope.prints===5);
 add("native:noEvaluation",input.native_scope.scope.physical_query_invocations===0&&input.native_scope.scope.accepted_recompiles===0);
 add("root:current",input.root_correction.current.git_blob==="4165e8df1c2d7bdbd292e086b164129b826cbed9");
 add("root:old",input.root_correction.old.git_blob==="eaaad8284a704b6fd61f0fe55e0c58c6177b7875");
 add("counts:own",api.own.length===9);
 add("counts:called",api.called.length===43);
 add("counts:whole",api.whole_sources.length===17);
 add("counts:prints",api.prints.length===5);
 return {schema:"P196_LATE_THREE_SEVENTH_STATIC_COMPARISON_V1",status:checks.every(x=>x.pass)?"PASS":"FAIL",checks:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,records:checks,qualification:"Static source/API/identity checks only. No Lean, physical predicate, graph or query evaluation."};
}
