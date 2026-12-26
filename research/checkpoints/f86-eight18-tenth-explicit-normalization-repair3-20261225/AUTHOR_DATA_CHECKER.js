export function verifyRepair(original,repaired,audit,delta,types,manifest,graph) {
 const out=[]; const check=(label,passed)=>out.push({label,passed:!!passed});
 check('one exact source group',delta.groups.length===1);
 const d=delta.groups[0]; check('unique original',original.split(d.before).length===2);check('unique replacement',repaired.split(d.after).length===2);
 check('whole forward',original.replace(d.before,d.after)===repaired);check('whole inverse',repaired.replace(d.after,d.before)===original);
 check('source full type',repaired.includes(types.full_type));check('literal audit full type',audit.includes(types.literal_expanded_audit_type));
 check('no proof escape',!(/\b(sorry|admit|axiom|native_decide)\b/).test(repaired));
 check('all44 authority records',manifest.imports.length===44);
 for(const row of manifest.imports)check('original graph:'+row.module,JSON.stringify(row.imports)===JSON.stringify(graph[row.module]));
 return {checks:out,passed:out.every(x=>x.passed)};
}
