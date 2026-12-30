function reviewIncomingColumns(p,H){
 const checks=[],ck=(label,pass)=>checks.push({label,pass:!!pass}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 for(const w of p.api.whole_sources){const src=p.sources[w.module];ck("whole "+w.module,typeof src==="string"&&eq(H.pin(src),w.pin));}
 for(const [kind,rows]of [["own",p.api.own],["called",p.api.called]])for(const r of rows){
  const src=p.sources[r.module],bytes=src&&H.utf8(src);
  ck(kind+" exact full "+r.qualified_name,!!bytes&&eq(H.pin(r.full),r.full_pin)&&H.sha256Bytes(bytes.slice(r.span.start_byte,r.span.end_byte))===r.full_pin.sha256);
  ck(kind+" complete type/body "+r.qualified_name,r.type+r.separator+r.body===r.full&&eq(H.pin(r.type),r.type_pin)&&eq(H.pin(r.body),r.body_pin));
 }
 ck("source no admitted proof escape",!/\b(?:sorry|admit|axiom|unsafe|native_decide)\b/.test(p.current));
 ck("exact two insertions",p.inverse.operations.length===2&&p.inverse.operations.every(o=>o.before===""));
 let f=p.original;
 for(const op of [...p.inverse.operations].sort((a,b)=>b.original_char-a.original_char))f=f.slice(0,op.original_char)+op.after+f.slice(op.original_char);
 ck("whole additive inverse",f===p.current&&p.inverse.original_text===p.original&&p.inverse.current_text===p.current);
 ck("all11 original declarations exact",p.oldApi.own.length===11&&p.oldApi.own.every(o=>p.api.own.some(n=>o.qualified_name===n.qualified_name&&o.full===n.full&&o.type===n.type&&o.body===n.body)));
 ck("13 own66 called6 prints",p.api.own.length===13&&p.api.called.length===66&&[...p.current.matchAll(/^#print axioms /gm)].length===6);
 ck("only two new declarations",eq(p.api.own.filter(n=>!p.oldApi.own.some(o=>o.name===n.name)).map(n=>n.name),["low_zero_large_cell","caps_large_third73_fourth_columns"]));
 const main=p.api.own.find(r=>r.name==="caps_large_third73_fourth_columns").type;
 ck("actual caps/base/width premises retained",main.includes("(hc : capsB width rows = true)")&&main.includes("(hb : b = 0 ∨ b = 80 ∨ b = 160)")&&main.includes("(hw : 4 ≤ width)"));
 ck("same actual fourth-column carries",main.includes("highCarryAt A (scalarCarry (b + 71)) 4")&&main.includes("highCarryAt B (scalarCarry (b + 72)) 4"));
 ck("large18 exact alternative",main.includes("C.getD 2 0 = 18 → A.getD 3 0 = 4 ∧ h = 1 ∧ B.getD 3 0 = 9 ∧ k = 1"));
 return {schema:"p196-root-incoming-columns-source-peer-v1",status:checks.every(x=>x.pass)?"SOURCE_MATH_API_REVIEW_CLOSED_NATIVE_PENDING":"REVIEW_FAILURE",checks_total:checks.length,checks_passed:checks.filter(x=>x.pass).length,failures:checks.filter(x=>!x.pass),checks,native_invocations:0,graph_invocations:0,physical_replays:0};
}
