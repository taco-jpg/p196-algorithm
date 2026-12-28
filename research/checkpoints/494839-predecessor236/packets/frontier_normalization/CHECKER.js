function checkIncomingFifteenNormalization(I,H){
 const checks=[],add=(id,pass,detail)=>checks.push({id,pass:!!pass,detail}),eq=(a,b)=>a&&b&&a.git_blob===b.git_blob&&a.bytes===b.bytes&&a.sha256===b.sha256;
 const A=I.api;
 add("five-sources",I.files.length===5);
 add("38-regions",I.files.reduce((n,f)=>n+f.patches.length,0)===38);
 add("15-beta-types",I.files.reduce((n,f)=>n+f.patches.filter(p=>p.kind==="BETA_EXPECTED_TYPE").length,0)===15);
 add("23-column-types",I.files.reduce((n,f)=>n+f.patches.filter(p=>p.kind!=="BETA_EXPECTED_TYPE").length,0)===23);
 for(const f of I.files){
  const O=f.original.source_text,S=f.current.text,tag=f.module;
  add("original:"+tag,eq(H.pin(O),f.original.pin));add("current:"+tag,eq(H.pin(S),f.current.pin));
  let t=O;for(const p of [...f.patches].reverse()){
   add("old-region:"+tag+":"+p.start_char,t.slice(p.start_char,p.start_char+p.before.length)===p.before);
   add("old-byte-start:"+tag+":"+p.start_char,H.utf8(O.slice(0,p.start_char)).length===p.start_byte);
   t=t.slice(0,p.start_char)+p.after+t.slice(p.start_char+p.before.length);
  }add("whole-forward:"+tag,t===S);
  for(const p of [...f.patches].reverse()){
   add("new-region:"+tag+":"+p.current_start_char,t.slice(p.current_start_char,p.current_start_char+p.after.length)===p.after);
   add("new-byte-start:"+tag+":"+p.current_start_char,H.utf8(S.slice(0,p.current_start_char)).length===p.current_start_byte);
   t=t.slice(0,p.current_start_char)+p.before+t.slice(p.current_start_char+p.after.length);
  }add("whole-reverse:"+tag,t===O);
  for(const regex of [/^import .+$/gm,/^set_option .+$/gm,/^#print axioms .+$/gm,/^namespace .+$/gm,/^open .+$/gm])
   add("preserved-lines:"+tag+":"+regex,JSON.stringify(O.match(regex))===JSON.stringify(S.match(regex)));
  const decls=[...S.matchAll(/^(?:private\s+)?(?:def|theorem)\s+(\w+)\b/gm)].map(m=>m[1]);
  add("complete-own-inventory:"+tag,JSON.stringify(decls.slice().sort())===JSON.stringify(A.own.filter(r=>r.module===tag).map(r=>r.name).sort()));
  add("no-new-admission:"+tag,!/^\s*(?:sorry|admit|axiom|unsafe|native_decide)\b/m.test(S));
 }
 for(const r of A.own){
  const p=I.priorOwn.find(x=>x.module===r.module&&x.name===r.name),name=r.qualified_name;
  add("same-type:"+name,p&&p.type===r.type&&eq(p.type_pin,r.type_pin));
  add("same-separator:"+name,p&&p.separator===r.separator);
  add("proof-only-region:"+name,r.full.startsWith(r.type+r.separator));
  if(!r.normalization_regions)add("same-untouched-body:"+name,p&&p.full===r.full);
 }
 const wm=new Map(A.whole_sources.map(w=>[w.module,w]));
 for(const w of A.whole_sources)add("whole-basis:"+w.module,eq(H.pin(w.source_text),w.pin));
 for(const r of [...A.own,...A.called]){
  const w=wm.get(r.module),at=w?.source_text.indexOf(r.full)??-1,p=r.span,name=r.qualified_name;
  add("record-source:"+name,w&&eq(w.pin,r.source)&&r.source_file===w.path);
  add("record-span:"+name,w&&at>=0&&H.utf8(w.source_text.slice(0,at)).length===(p.byte_start??p.start_byte)&&H.utf8(w.source_text.slice(0,at+r.full.length)).length===(p.byte_end??p.end_byte));
  add("record-reconstruction:"+name,r.type+r.separator+r.body===r.full);
  add("full-pin:"+name,eq(H.pin(r.full),r.full_pin));
  add("type-pin:"+name,eq(H.pin(r.type),r.type_pin));
  add("body-pin:"+name,eq(H.pin(r.body),r.body_pin));
 }
 add("57-own",A.own.length===57);add("185-retained-called",A.called.length===185);add("33-prints",A.prints.length===33);
 const rank=new Map(I.dag.dependency_order.map((n,i)=>[n,i]));
 for(const e of I.dag.edges)if(e.internal)add("internal-order:"+e.importer+":"+e.imported,rank.get(e.imported)<rank.get(e.importer));
 return {schema:"p196-incoming-fifteen-normalization-static-comparison-v1",status:"STATIC_ONLY",checks,counts:{passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length},invocations:{native:0,physical:0,fixture:0,original_endpoint:0}};
}
