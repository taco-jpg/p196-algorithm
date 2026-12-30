function auditFifth(P,H){
 const checks=[];const check=(name,ok)=>checks.push({name,pass:!!ok});
 const a=P.api,m=new Map(a.whole_sources.map(s=>[s.module+"@"+s.pin.git_blob,s])),b=new Map();
 check("six owned declarations",a.own.length===6);
 check("321 complete called records",a.called.length===321);
 check("54 exact complete source texts",a.whole_sources.length===54);
 check("five audit selectors",a.prints.length===5);
 for(const s of a.whole_sources){const key=s.module+"@"+s.pin.git_blob;b.set(key,H.utf8(s.source_text));check("whole source "+key,JSON.stringify(H.pin(s.source_text))===JSON.stringify(s.pin));}
 for(const [i,r]of [...a.own,...a.called].entries()){
  const key=r.module+"@"+r.source.git_blob,s=m.get(key),sp=r.span;
  const lo=sp.byte_start??sp.start_byte,hi=sp.byte_end??sp.end_byte,fb=H.utf8(r.full),sb=b.get(key);
  check("source/path "+i,!!s&&r.source_file===s.path);
  check("complete byte interval "+i,hi-lo===fb.length&&fb.every((v,j)=>sb[lo+j]===v));
  check("complete type/body reconstruction "+i,r.type+r.separator+r.body===r.full);
  check("full pin "+i,JSON.stringify(H.pin(r.full))===JSON.stringify(r.full_pin));
  check("type pin "+i,JSON.stringify(H.pin(r.type))===JSON.stringify(r.type_pin));
  check("body pin "+i,JSON.stringify(H.pin(r.body))===JSON.stringify(r.body_pin));
 }
 for(const q of a.direct_actual_bindings)check("exact direct binding "+q.module+"."+q.name,a.called.some(r=>r.module===q.module&&r.name===q.name&&r.source.git_blob===q.source));
 const sources=P.files;
 for(const s of sources){
  check("frozen source "+s.module,JSON.stringify(H.pin(s.text))===JSON.stringify(s.pin));
  check("no proof bypass "+s.module,!/\b(sorry|admit|native_decide|by_contra)\b|^axiom\s/m.test(s.text));
  check("explicit input typing "+s.module,s.text.includes("set_option autoImplicit false"));
  check("synchronous elaboration "+s.module,s.text.includes("set_option Elab.async false"));
  check("retained bounded heartbeat "+s.module,s.text.includes("set_option maxHeartbeats 8000000"));
  check("retained bounded recursion "+s.module,s.text.includes("set_option maxRecDepth 10000"));
 }
 const core=sources[0].text,actual=sources[1].text;
 check("core only accepted SuffixDefs import",JSON.stringify([...core.matchAll(/^import (.+)$/gm)].map(x=>x[1]))===JSON.stringify(["P196.W20ScalarT240.Terminal73WholeSuffixDefs"]));
 check("all eight arithmetic parameters retained",core.includes("(a b c d h k v l : Nat)"));
 check("actual fifth bound supplied by incoming SAME Run",actual.includes("base width _ _ _ _ incoming hw hz hy")&&actual.includes("band.2 late"));
 check("actual late cover supplied by exact same entry",actual.includes("width rows hc base hb (by omega) hD"));
 check("phase73 cut5 explicit",actual.includes("(highCarryAt (rows.getD (base+73) []) (scalarCarry (base+73)) 5)"));
 check("phase74 cut4 explicit",actual.includes("(highCarryAt (rows.getD (base+74) []) (scalarCarry (base+74)) 4)"));
 check("phase75 cut5 explicit",actual.includes("(highCarryAt (rows.getD (base+75) []) (scalarCarry (base+75)) 5)"));
 check("actual width6 preserved",actual.includes("(hw : 6≤width)"));
 check("generic width5 preserved",core.includes("(hw : 5≤width)"));
 check("column3 source and successor explicit",core.includes("Column (s 3) (s 4)"));
 check("column4 source and successor explicit",core.includes("Column (s 4) (s 5)"));
 check("bounded arithmetic alternatives explicit",core.includes("a=14 ∨ a=15 ∨ a=16")&&core.includes("rcases lbit with l0 | l1 <;> omega"));
 check("no new author invocation",Object.values(a.invocations).every(x=>x===0));
 return {schema:"fifth-profile-static-source-api-comparison-v1",status:checks.every(x=>x.pass)?"PASS":"FAIL",total:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks,not_performed:["Physical evaluation","Old graph replay","Native invocation","Original endpoint acquisition"]};
}
