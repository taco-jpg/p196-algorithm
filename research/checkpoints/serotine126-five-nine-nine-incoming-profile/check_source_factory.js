function checkSource(input, parse) {
  const s=input.source,a=input.audit,module=input.api.module,eps=input.short_endpoints;
  const ds=parse(s),ps=ds.filter(d=>!d.private),em=Array.from(a.matchAll(/^example/gm));
  const raws=ps.map((p,i)=>({source:p.header.slice(("theorem "+p.name).length),audit:a.slice(em[i].index+7,a.indexOf(":=",em[i].index))}));
  const checks=[
    ["37 declarations",ds.length===37],
    ["two ordered public endpoints",JSON.stringify(ps.map(d=>d.name))===JSON.stringify(eps)],
    ["17 exact donor bodies",input.donors.every(d=>ds.find(q=>q.name===d.name)?.raw===d.full_declaration)&&input.donors.length===17],
    ["both literal full audits",raws.every(r=>r.source===r.audit)],
    ["full9 first audit",a.includes(eps[0]+" k W d hk hcanon hW h0 h1 h2")],
    ["full13 second audit",a.includes(eps[1]+" k W a b d hk hcanon hW hab hbb h0 h1 h2")],
    ["source axioms inside namespace",eps.every(e=>s.indexOf("#print axioms "+module+"."+e)<s.lastIndexOf("end "+module))],
    ["exact accepted direct imports",JSON.stringify(s.match(/^import .+$/gm))===JSON.stringify(["import P196.Foundations.LychrelDigitSums","import P196.Actual196NongrowthAdjacency.Actual196OuterOneGlobal"])],
    ["no unsafe/incomplete proof",!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(s)],
    ["NG third-nine/fourteen corners preserved",ps[0].header.includes("[2,9+5*a,9+5*b]")&&ps[0].header.includes("a ≤ b")],
    ["selected bit is conclusion",ps[1].header.includes("a = 1 ∧ 6 ≤ W")&&!ps[1].header.includes("(ha : a = 1)")],
    ["selected full16 fields",input.selected_row_blocks.every(b=>ps[1].header.includes(b))],
    ["same-row Global actual prefix application",s.includes("(k-1) u L hu hp0")],
    ["whole source assembly",input.assembly.segments.map(p=>p.text).join("")===s]
  ].map(([name,pass])=>({name,pass}));
  return {schema:"p196-author-static-source-check-v1",checks_passed:checks.filter(c=>c.pass).length,checks_failed:checks.filter(c=>!c.pass).length,checks,lean_executed:false,scalar_census_executions:0,native_acceptance:false};
}
