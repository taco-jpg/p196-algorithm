function(p,H){
 const checks=[],ck=(name,pass)=>checks.push({name,pass:!!pass}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const pin=(s,q)=>{const z=H.pin(s);return z.git_blob===q.git_blob&&z.bytes===q.bytes&&z.sha256===q.sha256;};
 for(const r of p.api.whole_sources)ck("whole "+r.module,pin(p.refs[r.module],r));
 for(const a of [...p.api.own,...p.api.called]){const s=p.refs[a.module];ck(a.qualified_name+" source",pin(s,a.source));ck(a.qualified_name+" slice",s.slice(a.span.char_start,a.span.char_end)===a.full);ck(a.qualified_name+" UTF8 span",H.utf8(s.slice(0,a.span.char_start)).length===a.span.byte_start&&H.utf8(s.slice(0,a.span.char_end)).length===a.span.byte_end);ck(a.qualified_name+" full type/body",a.type+a.separator+a.body===a.full&&pin(a.full,a.full_pin)&&pin(a.type,a.type_pin)&&pin(a.body,a.body_pin));}
 ck("own nine declarations complete",eq([...p.source.matchAll(/^(?:private\s+)?(?:def|theorem)\s+([A-Za-z0-9_]+)/gm)].map(x=>x[1]),p.api.own.map(x=>x.name))&&p.api.own.length===9);
 ck("nineteen called declarations",p.api.called.length===19);
 ck("six exact audit selectors",eq([...p.source.matchAll(/^#print axioms ([A-Za-z0-9_]+)$/gm)].map(x=>x[1]),["finite72_no17","caps_second17_excluded","caps_pair73_eq12","caps_inlet73_eq1","caps_eight73_cover","caps_third73_bounds"]));
 ck("no unchecked escape",!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(p.source));
 ck("single current Actual import",eq(p.source.match(/^import .+$/gm),["import P196.W20ScalarT240.Terminal73ThreeCellActual"]));
 ck("full722-case finite proposition",p.source.includes("∀ x y : Fin 19, ∀ c : Fin 2,\n      partialEdgeB 72 [7,x.val,y.val] [11,17] c.val = false"));
 ck("actual three-cell source and two-cell next row",p.source.includes("partialEdgeB 72 ((rows.getD (b+72) []).take 3)\n        ((rows.getD (b+73) []).take 2)"));
 ck("actual omitted suffix carry preserved",p.source.includes("(norm ((rows.getD (b+72) []).drop 3).reverse\n          (scalarCarry (b+72))).2 = true"));
 ck("eight exact triples",p.source.includes("[[11,12,11],[11,12,12],[11,12,13],[11,12,14],\n   [11,12,15],[11,12,16],[11,12,17],[11,12,18]]"));
 return {schema:"p196-root-phase72-source-api-comparison-v1",checks,passed:checks.filter(x=>x.pass).length,failures:checks.filter(x=>!x.pass),native_invocations:0,physical_evaluations:0};
}
