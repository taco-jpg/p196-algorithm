function(p,H){
 const checks=[];const ck=(name,pass,detail)=>checks.push({name,pass:!!pass,...(detail?{detail}: {})});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const pin=(s,pn)=>{const q=H.pin(s);return q.git_blob===pn.git_blob&&q.bytes===pn.bytes&&q.sha256===pn.sha256;};
 ck("subject full identity",pin(p.source,p.api.subject));
 ck("complete API own/called counts",p.api.own.length===11&&p.api.called.length===19);
 ck("five complete supplier texts",Object.keys(p.refs).length===5);
 for(const [mod,record] of Object.entries(p.api.source_map))ck("supplier full identity "+mod,pin(p.refs[mod],record));
 for(const a of [...p.api.own,...p.api.called]){
  const text=a.module===p.api.subject.module?p.source:p.refs[a.module];
  ck(a.qualified_name+" source identity",typeof text==="string"&&pin(text,a.source));
  ck(a.qualified_name+" full source slice",text.slice(a.span.char_start,a.span.char_end)===a.full);
  ck(a.qualified_name+" UTF8 offsets",H.utf8(text.slice(0,a.span.char_start)).length===a.span.byte_start&&H.utf8(text.slice(0,a.span.char_end)).length===a.span.byte_end);
  ck(a.qualified_name+" full/type/body pins",pin(a.full,a.full_pin)&&pin(a.type,a.type_pin)&&pin(a.body,a.body_pin));
  ck(a.qualified_name+" complete decomposition",a.type+a.separator+a.body===a.full);
 }
 const declared=[...p.source.matchAll(/^(?:private\s+)?(?:def|theorem)\s+([A-Za-z0-9_]+)/gm)].map(m=>m[1]);
 ck("complete own declaration list",eq(declared,p.api.own.map(x=>x.name)));
 const prints=[...p.source.matchAll(/^#print axioms ([A-Za-z0-9_]+)$/gm)].map(m=>m[1]);
 ck("seven exact public axiom selectors",eq(prints,["scalar_binary_reset","caps_inner_suffix_input_independent","caps_phase73_inlet_reset","caps_phase73_tail_values","caps_phase73_suffixes_pairwise_distinct","caps_phase73_branch_inlet","independent_source_port_choices"]));
 ck("no unchecked proof escape",!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(p.source));
 ck("unchanged single actual supplier import",eq(p.source.match(/^import .+$/gm),["import P196.W20ScalarT240.Terminal73ThreeCellActual"]));
 ck("same actual row for suffix normalization",p.source.includes("(norm ((rows.getD t []).drop k).reverse c).2 =\n      (norm ((rows.getD t []).drop k).reverse d).2"));
 ck("nonempty suffix premise retained",p.source.includes("(t k c d : Nat) (ht : t < 240) (hk : k < width)"));
 ck("actual phase73 alternatives retain all three bases",p.source.includes("(hb : b = 0 ∨ b = 80 ∨ b = 160)"));
 ck("actual full modulus not replaced by checker period",p.api.own.find(x=>x.name==="caps_inner_suffix_input_independent").type.includes("(ht : t < 240)")&&!p.source.includes("getD ((b+73)%80)"));
 ck("tail values remain 16 10 4",p.source.includes("tailDigit width (rows.getD 73 []) = 16 ∧")&&p.source.includes("tailDigit width (rows.getD 153 []) = 10 ∧")&&p.source.includes("tailDigit width (rows.getD 233 []) = 4"));
 ck("source certificate has no caps witness conclusion",p.api.own.find(x=>x.name==="independent_source_port_choices").type.includes("sourcePortRow")&&!p.api.own.find(x=>x.name==="independent_source_port_choices").type.includes("capsB"));
 return {checks,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length};
}
