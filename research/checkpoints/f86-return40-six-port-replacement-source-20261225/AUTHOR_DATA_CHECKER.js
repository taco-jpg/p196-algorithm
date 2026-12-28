function verifySixPortReplacement(F,H){
const records=[],add=(id,pass)=>records.push({id,pass:!!pass});
for(const r of JSON.parse(F["AUTHOR_DATA_INPUT_RECIPE.json"]).inputs)add("whole:"+r.path,typeof F[r.path]==="string"&&H.canon(H.fingerprint(F[r.path]))===H.canon(r.identity));
const s=F["Return40SixPortScalars.lean"],a=F["Return40SixPortScalarsAudit.lean"],T=JSON.parse(F["PUBLIC_TYPES.json"]),S=JSON.parse(F["SOURCE_SCOPE.json"]),D=JSON.parse(F["SOURCE_REPLACEMENT_DELTA.json"]);
add("source-pin",H.canon(H.fingerprint(s))===H.canon(T.source));add("audit-pin",H.canon(H.fingerprint(a))===H.canon(T.literal_audit));
add("five-public",s.match(/^theorem /gm).length===5);add("one-private",s.match(/^private theorem /gm).length===1);
add("direct-omega-import",s.split("\n").filter(x=>x.startsWith("import ")).join("\n")==="import Lean.Elab.Tactic.Omega");
add("no-forbidden-introduction",!/(?:^|\n)\s*(?:axiom|constant|opaque)\b|\bsorry\b|\badmit\b|\bunsafe\b/.test(s));
for(const e of T.interfaces){
const i=s.indexOf("theorem "+e.name),h=s.slice(i,s.indexOf(" := by",i)),j=a.indexOf("theorem literal_"+e.name),ah=a.slice(j,a.indexOf(" :=",j)).replace("theorem literal_"+e.name,"theorem "+e.name);
add("full-source:"+e.name,h===e.full_header);add("full-literal:"+e.name,ah===e.full_header);
add("argument-count:"+e.name,[...h.matchAll(/\(([^():]+)\s*:/g)].reduce((n,m)=>n+m[1].trim().split(/\s+/).length,0)===e.argument_count);
add("caller-use:"+e.name,F["reference/RecoveredSixHigh100Wrapper.lean"].split("Return40SixPortScalars."+e.name).length===2);
}
const R=JSON.parse(F["PENDING_PROOF_REUSE.json"]);for(const[i,c]of R.copies.entries()){add("copy-before:"+i,F["reference/PendingColumn50ScalarSource.lean"].includes(c.before));add("copy-after:"+i,s.includes(c.after));}
const X=JSON.parse(F["ROOT_TWELVE_APPLICATION_REVIEW.json"]);add("root-literal",X.literal_audit_header_equal);add("root-17-ports",X.argument_order.length===17&&X.caller_arguments.length===17);add("root-call",F["reference/RecoveredSixHigh100Wrapper.lean"].includes(X.exact_caller_application));
add("new-replacement",D.status==="NEW_REPLACEMENT_NOT_EXACT_RECOVERY"&&!D.complete_old_body_available&&!D.body_equivalence_to_old);
add("old-source-observation",D.old_unrecovered.source.bytes===4647&&D.old_unrecovered.source.sha256==="939a3b7a6c81b4f72378eefdf9f7d270184ee5d86f36e0f1959194d4107868b3");
add("new-identity",D.new_source.sha256!==D.old_unrecovered.source.sha256);
add("zero-execution",S.new_native_executions===0&&Object.values(D.execution).every(n=>n===0));add("zero-new-premises",S.caller_premise_changes===0&&T.new_caller_premises===0);
add("cost-retained",S.prior_failure_cost_seconds===518.2130373779873&&R.prior_cost_seconds===518.2130373779873);
add("source-only",S.status==="SOURCE_ONLY_UNCOMPILED"&&!S.global_invariant&&!S.branch_closure);
return {schema:1,status:records.every(x=>x.pass)?"PASS_SOURCE_ONLY_DATA":"FAIL",checks:records.length,failures:records.filter(x=>!x.pass).length,records};}