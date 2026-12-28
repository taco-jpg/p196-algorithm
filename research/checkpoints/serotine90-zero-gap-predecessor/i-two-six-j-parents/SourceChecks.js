function(input) {
  const rows = Object.fromEntries(input.whole_bodies.map(x => [x.role,x]));
  const s = rows.source.body, a = rows.audit.body, p = rows.parent_source.body;
  const endpoint = "i_two_prefixes_six_j_parents", core = "i_two_prefixes_j_parents";
  function decl(body,marker) {
    const k = body.indexOf(marker), e = body.indexOf(" := by\n",k);
    if(k < 0 || e < 0) throw Error("Missing declaration");
    return body.slice(k+marker.length,e);
  }
  const sourceDecl = decl(s,"theorem "+endpoint);
  const auditDecl = decl(a,"example");
  const parentDecl = decl(p,"theorem "+core);
  const cut = parentDecl.indexOf(") :\n");
  const originalResult = parentDecl.slice(cut+4).trim();
  const first = JSON.parse(rows.first.body);
  const roots = JSON.parse(rows.finite_index.body).certificate_counts.root_rank_list.map(x=>x.word);
  const part = Object.values(input.excluded_partition).flat();
  const key = x=>JSON.stringify(x), sorted = xs=>xs.map(key).sort().join("|");
  const observations = [
    ["first exact bodies", first.source_body===s && first.audit_body===a],
    ["literal full12 audit", sourceDecl===auditDecl && a.includes("exact "+endpoint+" n t hn ht j i J K hj hi hK hWord")],
    ["whole parent conclusion", originalResult===input.parent_result && sourceDecl.includes("("+originalResult+") ∧")],
    ["same core and rank operands", s.includes("n t hn hTime.1 j i J K hj hi hK hWord") && s.includes("n (t - 1) hn hTime.2 j J hj hJ5") && input.args.includes("(ht : 6 ≤ t)")],
    ["exact finite16 partition", part.length===16 && new Set(part.map(key)).size===16 && sorted(part)===sorted(roots)],
    ["six remaining cases distinct", input.survivors.length===6 && new Set(input.survivors.map(key)).size===6 && input.survivors.every(x=>!part.some(y=>key(x)===key(y)))],
    ["small explicit import closure", s.split("\n").filter(x=>x.startsWith("import ")).join("|")==="import P196.Direct196Nongrowth.ITwoPrefixesJParents|import P196.Direct196Nongrowth.JSixteenFiniteRankCertificate" && !/\b(sorry|admit|axiom|native_decide)\b/.test(s)],
    ["retained map and free carry", s.includes("refine ⟨hWhole,?_⟩") && s.includes("⟨_,_,_,_,hFree,hCases⟩") && s.includes("Or.inl ⟨hQ3,hLow4,hBack3,hTail⟩,hFree") && s.includes("Or.inr ⟨hQ3,hLow4,hBack3,hBack4,hLow5,hTail⟩,hFree")]
  ].map(([name,pass])=>({name,pass}));
  return {schema:"p196-I-six-J-author-checks-v1",observations,passed:observations.filter(x=>x.pass).length,failed:observations.filter(x=>!x.pass),source_only:true,native_execution:0,inverse_execution:0,rank_propagation:0};
}
