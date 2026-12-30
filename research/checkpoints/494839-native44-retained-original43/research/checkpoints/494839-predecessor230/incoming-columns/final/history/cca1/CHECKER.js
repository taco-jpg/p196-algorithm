function checkEighteenNext(old,cur,oldApi,api,inv,column,H){
 const checks=[],check=(id,p)=>checks.push({id,pass:!!p}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),pe=(a,b)=>a.git_blob===b.git_blob&&a.bytes===b.bytes&&a.sha256===b.sha256;
 check("old_identity",pe(H.pin(old.text),old.pin));check("current_identity",pe(H.pin(cur.text),cur.pin));check("column_identity",pe(H.pin(column.text),column.pin));
 let f=old.text;for(const [i,o] of inv.operations.entries()){check("forward_before"+i,f.slice(o.start_char,o.start_char+o.before.length)===o.before);check("byte_position"+i,H.utf8(f.slice(0,o.start_char)).length===o.start_byte);f=f.slice(0,o.start_char)+o.after+f.slice(o.start_char+o.before.length);}check("forward_whole",f===cur.text);
 for(let i=inv.operations.length-1;i>=0;i--){const o=inv.operations[i];check("reverse_before"+i,f.slice(o.start_char,o.start_char+o.after.length)===o.after);f=f.slice(0,o.start_char)+o.before+f.slice(o.start_char+o.after.length);}check("reverse_whole",f===old.text);
 for(let i=0;i<oldApi.own.length;i++){const p=oldApi.own[i],n=api.own[i];for(const k of ["full","type","separator","body","full_pin","type_pin","body_pin","span"])check("preserved"+i+":"+k,eq(p[k],n[k]));}
 for(const [i,r] of api.own.entries()){
  check("own"+i+":source",pe(r.source,cur.pin));check("own"+i+":span",eq(H.utf8(cur.text).slice(r.span.start_byte,r.span.end_byte),H.utf8(r.full)));
  check("own"+i+":split",r.type+r.separator+r.body===r.full);
  for(const k of ["full","type","body"])check("own"+i+":"+k,pe(H.pin(r[k]),r[k+"_pin"]));
 }
 check("called_unchanged",eq(oldApi.called,api.called));
 for(const [i,r] of api.called.entries()){
  check("called"+i+":split",r.type+r.separator+r.body===r.full);
  for(const k of ["full","type","body"])check("called"+i+":"+k,pe(H.pin(r[k]),r[k+"_pin"]));
  if(r.source.git_blob===column.pin.git_blob)check("called"+i+":column_span",eq(H.utf8(column.text).slice(r.span.start_byte,r.span.end_byte),H.utf8(r.full)));
 }
 const ps=s=>[...s.matchAll(/^#print axioms ([^\n]+)$/gm)].map(m=>m[1]);check("old_prints",eq(ps(old.text),oldApi.prints));check("current_prints",eq(ps(cur.text),api.prints));
 check("imports",eq(cur.text.match(/^import .+$/gm),old.text.match(/^import .+$/gm)));check("options",eq(cur.text.match(/^set_option .+$/gm),old.text.match(/^set_option .+$/gm)));
 check("declaration_count",[...cur.text.matchAll(/^(?:private\s+)?(?:theorem|def)\s+/gm)].length===14);
 check("no_placeholder",!/\b(sorry|admit|native_decide)\b|^\s*(axiom|opaque)\s/m.test(cur.text));
 const n=api.own.at(-1);check("width5",n.type.includes("(hw : 5 ≤ width)"));check("actual_caps",n.type.includes("(hc : capsB width rows = true)"));check("same_bases",n.type.includes("(hb : b = 0 ∨ b = 80 ∨ b = 160)"));
 check("third18",n.type.includes("getD 2 0 = 18"));check("fourth_bound9",n.type.includes("getD 3 0 ≤ 9"));
 for(const name of ["caps_large_third73_fourth_columns","actual_edge","edge_moving_inner_cell","phase_ports","edge_ports","highDigitAt_eq","lowDigitAt_lt_ten"])check("called_binding:"+name,api.own.concat(api.called).some(r=>r.name===name));
 return{schema:"p196-terminal73-eighteen-next-static-comparison-v1",checks,passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass),counts:{own:14,called:66,whole_sources:5,prints:7},operations:{physical:0,query:0,native:0}};
}